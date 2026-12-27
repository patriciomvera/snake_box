import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940039198) (lf 57349) (lf 57349)) (node (lf 105014032031887) (lf 11544018974) (lf 105014032031887) (lf 105014032031887)) (node (lf 15772262603) (lf 1004417075643023374) (lf 15772262603) (lf 15772262603)) (lf 62129856946257)) (node (node (lf 9740205143286557491204) (lf 918844288233209928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127554490237064) (lf 1116994973712973882) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912858284177) (lf 122609506025552) (lf 114912858284177) (lf 114912858284177)) (lf 3195139)) (node (node (lf 113810124955787) (lf 837753097467166744) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 13825458254) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 8560226075896518934540) (lf 16711950553) (lf 16711950553)) (lf 3227955)) (node (node (lf 117110136283269) (lf 86868935032860) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592305) (lf 7822284280641524072506) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 1044949473497514064) (lf 1925283) (lf 1925283)) (lf 3309933))) (node (node (node (lf 1597575) (lf 1474723) (lf 1597575) (lf 1597575)) (node (lf 864779649745617040) (lf 10604232734) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912724033677) (lf 14161281132) (lf 114912724033677) (lf 114912724033677)) (lf 2040051)) (node (node (lf 13490069641) (lf 684626310076760080) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 13691682892) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 792721504474628104) (lf 1728659) (lf 1728659)) (lf 3293453)) (node (node (lf 44533509398537) (lf 1008900884732313624) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405158271937331224) (lf 1116992775226589238) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827019) (lf 855762001774231566) (lf 1827019) (lf 1827019)) (lf 3375425)) (node (node (lf 12282175639) (lf 13422362652) (lf 12282175639) (lf 12282175639)) (node (lf 117111747322053) (lf 927847084810944576) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 855774096402137124) (lf 7449944167) (lf 7449944167)) (lf 3539321))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069256880132) (lf 9150422816960100646942) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967695) (lf 1004396186532397094) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631)) (node (node (lf 13624500363) (lf 927836090902626320) (lf 13624500363) (lf 13624500363)) (node (lf 11879686289) (lf 12214845494) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038938879508502) (lf 765686707202113544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3440925)) (node (node (lf 97317584773261) (lf 864790094702706712) (lf 97317584773261) (lf 97317584773261)) (node (lf 104466155389082) (lf 927851486481334344) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843423) (lf 90170691354660) (lf 1843423) (lf 1843423)) (lf 3391821)) (node (node (lf 84122774184073) (lf 918834384642424860) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503777927) (lf 9150539936938691559502) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642313) (lf 8781505959779352690736) (lf 66528037642313) (lf 66528037642313)) (lf 107214464483344))) (node (node (node (lf 2617434119) (lf 878307492667850806) (lf 2617434119) (lf 2617434119)) (node (lf 15503515783) (lf 13691617356) (lf 15503515783) (lf 15503515783)) (node (lf 53331750412305) (lf 1004400585250062384) (lf 53331750412305) (lf 53331750412305)) (lf 2040025)) (node (node (lf 112711552835717) (lf 900818891184865296) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 136352327729216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 10403094675) (lf 864774699795087384) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 7600923349557583544374) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 96767761547312) (lf 876647) (lf 876647)) (lf 3391835)) (node (node (lf 12550627475) (lf 105560632983580) (lf 12550627475) (lf 12550627475)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857655943338) (lf 1071961172301676606) (lf 130857655943338) (lf 130857655943338)) (lf 1335324)))) (node (node (node (node (lf 155655) (lf 819744752982736926) (lf 155655) (lf 155655)) (node (lf 8191210140627843104910) (lf 94568604221470) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8634004080183119200394) (lf 950352989795991572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856716849)) (node (node (lf 9731907719) (lf 109964250038344) (lf 9731907719) (lf 9731907719)) (node (lf 1342104577679573002) (lf 109962706419784) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 123709085556881) (lf 127558314983528) (lf 123709085556881) (lf 123709085556881)) (lf 3293443)) (node (node (lf 927820697673220230) (lf 83570400133144) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135801968418983) (lf 14228111444) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711884953) (lf 936836692953399310) (lf 16711884953) (lf 16711884953)) (lf 3359031)) (node (node (lf 7822230218758660702340) (lf 100067101294620) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115691323553) (lf 9150593969139103825978) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 1071984265401319528) (lf 7047258181) (lf 7047258181)) (lf 3375473))) (node (node (node (lf 1335443) (lf 12483584058) (lf 1335443) (lf 1335443)) (node (lf 1008911880453030032) (lf 900818892124389406) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713499443340) (lf 1004393987374891044) (lf 112713499443340) (lf 112713499443340)) (lf 16309199029)) (node (node (lf 1006739467) (lf 9663905808) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 1474672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544200349672429731860) (lf 1044923083607834632) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3490065)) (node (node (lf 10035389090457605734408) (lf 102264782405656) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228341811) (lf 927843789899939898) (lf 4228341811) (lf 4228341811)) (node (lf 1663131) (lf 8781587005880947834894) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 12282224791) (lf 15033171996) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167502018) (lf 105561572900928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1071946878650515492) (lf 6912794663) (lf 6912794663)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 7527172388865490616350) (lf 15369347237) (lf 15369347237)) (node (lf 8781650092566125297806) (lf 116009885696042) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577781943)) (node (node (lf 42333143965709) (lf 100065222246416) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 7674638242969750470664) (lf 2023641) (lf 2023641)) (lf 3408159)) (node (node (lf 114909770817673) (lf 98966248079384) (lf 114909770817673) (lf 114909770817673)) (node (lf 173727132631068) (lf 1117004869854494796) (lf 173727132631068) (lf 173727132631068)) (node (lf 12986944728738600517712) (lf 792724804620124198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457359)) (node (node (lf 972865490711134356) (lf 100063074762780) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57729259986953) (lf 116556689178708) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 936845486764720176) (lf 15638257865) (lf 15638257865)) (lf 1008913528579162128))) (node (node (node (lf 13355786375) (lf 107214598438966) (lf 13355786375) (lf 13355786375)) (node (lf 11208532105) (lf 1409136) (lf 11208532105) (lf 11208532105)) (node (lf 44535388905489) (lf 1004417077924724784) (lf 44535388905489) (lf 44535388905489)) (lf 14093884496544902529118)) (node (node (lf 918828891648401546) (lf 98965711208464) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170917) (lf 123158724870216) (lf 12148170917) (lf 12148170917)) (node (lf 5973385241) (lf 720654015100207116) (lf 5973385241) (lf 5973385241)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 954846692342661144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405495) (lf 864791192469504054) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 104464342564920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440993)) (node (node (lf 6241361933) (lf 954875276826345500) (lf 6241361933) (lf 6241361933)) (node (lf 128106595131529) (lf 1071979315988381704) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194860933196) (lf 1071971067906326608) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 107214597963804)))) (node (node (node (node (lf 1106053) (lf 918841536971112478) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 105563719991326) (lf 106113677910169) (lf 106113677910169)) (node (lf 59928551661581) (lf 122606553661476) (lf 59928551661581) (lf 59928551661581)) (lf 62129454063665)) (node (node (lf 84122371432581) (lf 112163273293900) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 116559776301140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 941365585509941392) (lf 720652915320127496) (lf 941365585509941392) (lf 941365585509941392)) (lf 3514795)) (node (node (lf 1187857) (lf 6862900447727854010392) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 16643981424) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761883) (lf 8781388847497343172622) (lf 761883) (lf 761883)) (lf 3211577)) (node (node (lf 2080579607) (lf 116559775957020) (lf 2080579607) (lf 2080579607)) (node (lf 106115624206496) (lf 900825486107148352) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 6567806592340562624548) (lf 6778560549) (lf 6778560549)) (lf 3506545))) (node (node (node (lf 872488965) (lf 12885450816) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 1116991674238566430) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465414) (lf 122606552809508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1876181)) (node (node (lf 9597722763) (lf 927820693310242832) (lf 9597722763) (lf 9597722763)) (node (lf 96768634421388) (lf 105565330604086) (lf 96768634421388) (lf 96768634421388)) (node (lf 729159) (lf 738665109437841416) (lf 729159) (lf 729159)) (lf 3375385)) (node (node (lf 114908697059469) (lf 113259898847256) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638576050203) (lf 900825490670551104) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 87970863218708) (lf 6510321693) (lf 6510321693)) (lf 3293509)) (node (node (lf 31337759301641) (lf 100067638165532) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670172895966150788) (lf 7822347338732888768584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 7674701309857208188966) (lf 15638257831) (lf 15638257831)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 16643981347) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 9150593953745941037086) (lf 1368103) (lf 1368103)) (node (lf 44535523156041) (lf 950367284923760682) (lf 44535523156041) (lf 44535523156041)) (lf 1693419988264484952)) (node (node (lf 9887797112474035109892) (lf 116557896908816) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920815357025861650) (lf 136351925076026) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 855758700152291336) (lf 1728663) (lf 1728663)) (lf 3522847)) (node (node (lf 7674638247921714299016) (lf 8264979098121896673304) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1564735) (lf 1117015864970772576) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 855777398426681386) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424597)) (node (node (lf 1269787) (lf 900822184887795740) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877828) (lf 116009215262728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 1071953475720282160) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 927847087293972544) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 837769597792239670) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192777) (lf 1071979318672736304) (lf 62128917192777) (lf 62128917192777)) (lf 115457101795695841518534718)) (node (node (lf 17043571204103) (lf 900799097828081680) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 87970325921804) (lf 8120901705) (lf 8120901705)) (lf 3309867)) (node (node (lf 46731190509573) (lf 98966649946140) (lf 46731190509573) (lf 46731190509573)) (node (lf 864796144299327646) (lf 918834387998048310) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876163) (lf 130852622024760) (lf 1876163) (lf 1876163)) (lf 3539297)) (node (node (lf 10551960982613777399830) (lf 113258154016796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 1004399483322499084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13503521126143666995278) (lf 116559171977244)))) (node (node (node (node (lf 1597573) (lf 89620801896478) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 116558836432926) (lf 123708011454623) (lf 123708011454623)) (node (lf 100344827939109294114947084) (lf 14966587448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986896947)) (node (node (lf 110511187370117) (lf 116561319805012) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 12215287862) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 696403) (lf 639585917635510280) (lf 696403) (lf 696403)) (lf 3227913)) (node (node (lf 26939175854089) (lf 11543969816) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953558553) (lf 864791196093382710) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 7674611224670521081870) (lf 1007691) (lf 1007691)) (lf 3244349)) (node (node (lf 3691241495) (lf 1474588) (lf 3691241495) (lf 3691241495)) (node (lf 1663171) (lf 918839884616663104) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 8781442902787499622436) (lf 1876165) (lf 1876165)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 13691543628) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 7822239229252087496734) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 1044957720103157796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1117025763797401780)) (node (node (lf 10403045515) (lf 86871082516496) (lf 10403045515) (lf 10403045515)) (node (lf 167133284139057) (lf 116560447045686) (lf 167133284139057) (lf 167133284139057)) (node (lf 778263) (lf 6567788562548890320904) (lf 778263) (lf 778263)) (lf 3490073)) (node (node (lf 114909770817679) (lf 136349643374616) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015911211163) (lf 1008911881727639616) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 8781532965983954173972) (lf 794719) (lf 794719)) (lf 3424585)) (node (node (lf 10330573028832560988180) (lf 136351522422812) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15503794375) (lf 954873080621727816) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 7674701312056231444522) (lf 16577781927) (lf 16577781927)) (lf 878288798419763216))) (node (node (node (lf 1543577607) (lf 1597566) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 12215222326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750412361) (lf 116009886122026) (lf 53331750412361) (lf 53331750412361)) (lf 1693419987324829752)) (node (node (lf 112711552835723) (lf 9664708624) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816619585683) (lf 113262583201856) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023623) (lf 74774038904840) (lf 2023623) (lf 2023623)) (lf 3260709)) (node (node (lf 1204243) (lf 7527136356769936703512) (lf 1204243) (lf 1204243)) (node (lf 35738356211743) (lf 7084387493895012302902) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 96767761121328) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424599)) (node (node (lf 3959676955) (lf 1116994970222805020) (lf 3959676955) (lf 3959676955)) (node (lf 114912455614661) (lf 116007603994632) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960491) (lf 8560226103384309628990) (lf 7449960491) (lf 7449960491)) (lf 107212585173016))) (node (node (node (lf 40133315338245) (lf 105564055928896) (lf 40133315338245) (lf 40133315338245)) (node (lf 15637815433) (lf 100067101884470) (lf 15637815433) (lf 15637815433)) (node (lf 114912858317001) (lf 116011228299326) (lf 114912858317001) (lf 114912858317001)) (lf 16711950529)) (node (node (lf 113809185431691) (lf 711652306021744664) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772698647) (lf 116562057658446) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 7674638245168773726220) (lf 14564368585) (lf 14564368585)) (lf 3244337)) (node (node (lf 117110136283283) (lf 900806791724777500) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565935550622) (lf 954863185017077814) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892547) (lf 104464342941758) (lf 1892547) (lf 1892547)) (lf 3342697)) (node (node (lf 88521357615255) (lf 123152819290140) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663051) (lf 1004392886386851854) (lf 1663051) (lf 1663051)) (lf 16040935630) (lf 10939662364))))) (node (node (node (node (node (lf 90117) (lf 13087522846) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 819749700785061918) (lf 105014031999119) (lf 105014031999119)) (node (lf 13758980235) (lf 122605076840462) (lf 13758980235) (lf 13758980235)) (lf 62129856946225)) (node (node (lf 9740205143287027277830) (lf 954873085252239432) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127555161342088) (lf 105564660023360) (lf 127555161342088) (lf 127555161342088)) (node (lf 123709085573265) (lf 1071971067906121808) (lf 123709085573265) (lf 123709085573265)) (lf 3219847)) (node (node (lf 113810124955783) (lf 918817891967795224) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 8781587004781436207116) (lf 15101272217) (lf 15101272217)) (lf 3277107)) (node (node (lf 810731505810817156) (lf 1116979577059786780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356228145) (lf 8265006138411358617658) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 114359947591760) (lf 1990851) (lf 1990851)) (lf 3342701))) (node (node (node (lf 1204363) (lf 1597620) (lf 1204363) (lf 1204363)) (node (lf 1008894837821472912) (lf 819754098831573022) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 14966587500) (lf 114362968260804) (lf 114362968260804)) (lf 16712098005)) (node (node (lf 13490135177) (lf 83572547584016) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 13825900622) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 87970057486344) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 10035389073414974177288) (lf 94568201453592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1405189058732695606) (lf 100067638755382) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1826971) (lf 8781505941087655018510) (lf 1826971) (lf 1826971)) (lf 3440961)) (node (node (lf 10671546515) (lf 13690830876) (lf 10671546515) (lf 10671546515)) (node (lf 112713432342661) (lf 954868681635692608) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 8781505953182282924068) (lf 7047274535) (lf 7047274535)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069256880132) (lf 837756400565698590) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 1004399485067329574) (lf 113813078204559) (lf 113813078204559)) (lf 7986798647)) (node (node (lf 7453250302387237781643) (lf 1008900884195442704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751766673) (lf 105565599039546) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777875) (lf 7674611221371986198536) (lf 1777875) (lf 1777875)) (lf 3473693)) (node (node (lf 114909770817677) (lf 927840489486008344) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816283967642) (lf 109963243290696) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827023) (lf 855774099891798052) (lf 1827023) (lf 1827023)) (lf 3457357)) (node (node (lf 88520954912905) (lf 927841584031383580) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486430125394151096454) (lf 9150593983432754987092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040712) (lf 882802291236175920) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 878301992559493136))) (node (node (node (lf 9597689991) (lf 900827140072210486) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 13825835086) (lf 127005875298439) (lf 127005875298439)) (node (lf 62127843434513) (lf 122607358115888) (lf 62127843434513) (lf 62127843434513)) (lf 8523833459)) (node (node (lf 774698310208405636) (lf 918833289694380048) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061900174174208146) (lf 12885934144) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288981) (lf 8560226073697495678984) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 12013707411) (lf 7600977376260437671960) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705567) (lf 7822284278442500816950) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 1071953479075741744) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 12550627467) (lf 105561572507676) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035269) (lf 936823495659749384) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429734148749317144652) (lf 8781587035567761784900) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 548892)))) (node (node (node (node (lf 155659) (lf 878301993499017246) (lf 155659) (lf 155659)) (node (lf 8191210140627843072142) (lf 12080889886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1679437) (lf 1004399483859370004) (lf 1679437) (lf 1679437)) (lf 62129722695761)) (node (node (lf 10268778631) (lf 112163273179212) (lf 10268778631) (lf 10268778631)) (node (lf 1342130966965346338) (lf 1008919577772163150) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 123709085524113) (lf 1071984262045827155) (lf 123709085524113) (lf 123709085524113)) (lf 3350935)) (node (node (lf 927828394321764490) (lf 83571339657240) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642742935) (lf 15033303136) (lf 105015642742935) (lf 105015642742935)) (node (lf 9150593986187708924056) (lf 1044923084010487822) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3424567)) (node (node (lf 954862087049461892) (lf 102266124582940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575601) (lf 1116994970223247418) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 130852622024812) (lf 7047258149) (lf 7047258149)) (lf 3441009))) (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 918833290633904158) (lf 303139) (lf 303139)) (node (lf 114362968211596) (lf 950352990869733412) (lf 114362968211596) (lf 114362968211596)) (lf 2040021)) (node (node (lf 2885787659) (lf 837748699420655632) (lf 2885787659) (lf 2885787659)) (node (lf 96768634470564) (lf 16644472952) (lf 96768634470564) (lf 96768634470564)) (node (lf 14564368581) (lf 1071944681372106760) (lf 14564368581) (lf 14564368581)) (lf 3522833)) (node (node (lf 79724190736521) (lf 105563317338136) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341803) (lf 102266661896250) (lf 4228341803) (lf 4228341803)) (node (lf 122059885199514) (lf 87970862792724) (lf 122059885199514) (lf 122059885199514)) (lf 3547567)) (node (node (lf 12282159239) (lf 917532) (lf 12282159239) (lf 12282159239)) (node (lf 7822338331541218279556) (lf 7600977402648716738632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 6567806593440074252326) (lf 16040927463) (lf 16040927463)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 7600959365160463040542) (lf 12148056197) (lf 12148056197)) (node (lf 8781650092566125265038) (lf 122606955462698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1117028513516142774)) (node (node (lf 9887580933094851559428) (lf 102264245534736) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 116560715481146) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777815) (lf 801715504221143048) (lf 1777815) (lf 1777815)) (lf 3440927)) (node (node (lf 114910844690577) (lf 6863008534118911098904) (lf 114910844690577) (lf 114910844690577)) (node (lf 21206925370) (lf 113261778174030) (lf 21206925370) (lf 21206925370)) (node (lf 12986944728738600517712) (lf 936839992696242214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539279)) (node (node (lf 972861642219094152) (lf 1116992771199516700) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 44535120437257) (lf 1117009264277127252) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 8781587024572645507120) (lf 16712016101) (lf 16712016101)) (lf 107212048302096))) (node (node (node (lf 10134610055) (lf 107214598553654) (lf 10134610055) (lf 10134610055)) (node (lf 15637733541) (lf 16644407416) (lf 15637733541) (lf 15637733541)) (node (lf 62128917192781) (lf 116010288775216) (lf 62128917192781) (lf 62128917192781)) (lf 14093884496544902398014)) (node (node (lf 918828891648401540) (lf 837748703044780048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170901) (lf 13422690376) (lf 12148170901) (lf 12148170901)) (node (lf 6510288969) (lf 7674485122781442850828) (lf 6510288969) (lf 6510288969)) (lf 3195179)) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 7600959378354602573878) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 114359947362360) (lf 1892581) (lf 1892581)) (lf 3473761)) (node (node (lf 10478164980977407000588) (lf 112157702848540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035209) (lf 122606285062156) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 1071984262045859944) (lf 1957999) (lf 1957999)) (lf 107215269134364)))) (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 109961766567966) (lf 123705863954585) (lf 123705863954585)) (node (lf 100344827939109294114947140) (lf 116009886548010) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510992464)) (node (node (lf 9731907717) (lf 1008922877850550356) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431499) (lf 1117015864433901664) (lf 102815948431499) (lf 102815948431499)) (node (lf 1008921229322190992) (lf 630578718380752904) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3383707)) (node (node (lf 9346855575561) (lf 7822131139562495524888) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 1032304) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680011) (lf 747675607227482126) (lf 680011) (lf 680011)) (lf 3227961)) (node (node (lf 3691192343) (lf 123156845821980) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 7600977398250670227520) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 765702103854563364) (lf 1908965) (lf 1908965)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 98966650732574) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 950363985986175012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1876149)) (node (node (lf 10403029131) (lf 79172353622032) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 7674584199774221926408) (lf 974937) (lf 974937)) (lf 3408153)) (node (node (lf 88520417992841) (lf 116558433779736) (lf 88520417992841) (lf 88520417992841)) (node (lf 67624193450027) (lf 918839889180065856) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241820749) (lf 1071944682177413140) (lf 6241820749) (lf 6241820749)) (lf 3342661)) (node (node (lf 31337759285257) (lf 102266661453852) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 927851481917931592) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 855775195913764902) (lf 16577847527) (lf 16577847527)) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 16643981379) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324087979878400006) (lf 86869875228702) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 53331750412365) (lf 950373881993625642) (lf 53331750412365) (lf 53331750412365)) (lf 1693419988264484920)) (node (node (lf 9887797112474236461060) (lf 123154966773776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 102816619602099) (lf 12483280954) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827015) (lf 882780298319167496) (lf 1827015) (lf 1827015)) (lf 3178789)) (node (node (lf 7674638256168252850316) (lf 9150422813661565763608) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35738356244535) (lf 136351522422896) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272273) (lf 936842191719497770) (lf 15101272273) (lf 15101272273)) (lf 3473749)) (node (node (lf 2080612379) (lf 918836583665713180) (lf 2080612379) (lf 2080612379)) (node (lf 99135164195684672269221896) (lf 1004392885984198664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 1071971067906097208) (lf 1925227) (lf 1925227)) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 954870336271843392) (lf 13356032135) (lf 13356032135)) (node (lf 11879620745) (lf 1008906383632629814) (lf 11879620745) (lf 11879620745)) (node (lf 53331750363153) (lf 1004407182454145074) (lf 53331750363153) (lf 53331750363153)) (lf 2040033)) (node (node (lf 43432789811215) (lf 7600977371862391160848) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638441930803) (lf 13691125836) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 855771899526365196) (lf 5973286937) (lf 5973286937)) (lf 3326251)) (node (node (lf 10182981046450943836164) (lf 819741997224149020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935583414) (lf 7822347328837284118582) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876131) (lf 882809991307231294) (lf 1876131) (lf 1876131)) (lf 3309923)) (node (node (lf 10551960982613777399822) (lf 116555749425180) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262138234951729288) (lf 950363984375562252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131407344877774) (lf 116561319460892)))) (node (node (node (node (lf 1138823) (lf 107212987940894) (lf 1138823) (lf 1138823)) (node (lf 106113677861009) (lf 123155906297886) (lf 106113677861009) (lf 106113677861009)) (node (lf 100344827939109294114897932) (lf 122608298491966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8255332403)) (node (node (lf 13490004101) (lf 123158389456992) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578930204834) (lf 12483723322) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1745107) (lf 7674485120582419595272) (lf 1745107) (lf 1745107)) (lf 3293449)) (node (node (lf 44531361898505) (lf 819749700382408728) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524816023607) (lf 900819993112412214) (lf 66524816023607) (lf 66524816023607)) (node (lf 614427) (lf 7674638246268285353998) (lf 614427) (lf 614427)) (lf 3277117)) (node (node (lf 10268893331) (lf 12214255644) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 918839885556187200) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 801730900873592868) (lf 1876133) (lf 1876133)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 13691805772) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 819742002056183838) (lf 1351717) (lf 1351717)) (node (lf 131405666967755) (lf 122606553235492) (lf 131405666967755) (lf 131405666967755)) (lf 2023543)) (node (node (lf 11476787339) (lf 810734804009205776) (lf 11476787339) (lf 11476787339)) (node (lf 167133284016144) (lf 123157516910646) (lf 167133284016144) (lf 167133284016144)) (node (lf 974919) (lf 7674593206973476683784) (lf 974919) (lf 974919)) (lf 3522841)) (node (node (lf 114910844559503) (lf 10201579544) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816351084699) (lf 105565196779584) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 8560226080294565445652) (lf 778319) (lf 778319)) (lf 3457353)) (node (node (lf 84628054252196339615170568) (lf 12080627740) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13490512007) (lf 1117002666804641864) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 8560145027595900534826) (lf 15503777959) (lf 15503777959)) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 109964250480712) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 12483657786) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434569) (lf 122606955888682) (lf 62127843434569) (lf 62127843434569)) (lf 2040055)) (node (node (lf 95117487743109) (lf 819754097892048912) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213631667) (lf 116561118134336) (lf 133603213631667) (lf 133603213631667)) (node (lf 1630359) (lf 1071931485487300616) (lf 1630359) (lf 1630359)) (lf 3309861)) (node (node (lf 3422724115) (lf 7600923333064909127704) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956087) (lf 7379535399074901999670) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 855780696961564720) (lf 843877) (lf 843877)) (lf 3473751)) (node (node (lf 10671579283) (lf 102263037575196) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147973) (lf 122604673761288) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 936853183346114622) (lf 16040943819) (lf 16040943819)) (lf 107212585287704))) (node (node (node (lf 40133852274697) (lf 107215269527616) (lf 40133852274697) (lf 40133852274697)) (node (lf 96768164659336) (lf 927843789363068986) (lf 96768164659336) (lf 96768164659336)) (node (lf 123709085573325) (lf 122608298065982) (lf 123709085573325) (lf 123709085573325)) (lf 16644833472)) (node (node (lf 87420906365063) (lf 10200776728) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104703966975552176150) (lf 123159127523406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885013) (lf 936825693676175372) (lf 16711885013) (lf 16711885013)) (lf 3309873)) (node (node (lf 99516071190661) (lf 918821190502694940) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015844192414) (lf 9150593966940080570422) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892515) (lf 1071961175657136190) (lf 1892515) (lf 1892515)) (lf 3178861)) (node (node (lf 88521357615247) (lf 136347495825436) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302231115) (lf 950352989393338382) (lf 5302231115) (lf 5302231115)) (lf 16040902862) (lf 13087146012))))) (node (node (node (node (node (lf 155653) (lf 98966986539038) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 837764099294576670) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15772278987) (lf 1071979316391034894) (lf 15772278987) (lf 15772278987)) (lf 62129856913489)) (node (node (lf 9740205143287027277828) (lf 109964249923656) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127555161325704) (lf 927851485944463432) (lf 127555161325704) (lf 127555161325704)) (node (lf 123709085556937) (lf 1071972723750453328) (lf 123709085556937) (lf 123709085556937)) (lf 3252619)) (node (node (lf 711647915559436422) (lf 927825091356753944) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802505322675) (lf 14227996756) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885001) (lf 792721504877281294) (lf 16711885001) (lf 16711885001)) (lf 3309875)) (node (node (lf 954846693886673028) (lf 86869874556956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543153) (lf 864793390553235514) (lf 4362543153) (lf 4362543153)) (node (lf 8929278100447367282850) (lf 1071971071261786192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162479))) (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079192) (lf 837768497341087774) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 936861435992506508) (lf 130856044986478) (lf 936861435992506508) (lf 936861435992506508)) (lf 1990869)) (node (node (lf 7379382255801213173892) (lf 810731505474273296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 14228553812) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731908) (lf 855771899257929736) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3375377)) (node (node (lf 10035389090457605750796) (lf 12080840728) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1405189058732695576) (lf 864793395116638266) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1728715) (lf 7674728318260832927758) (lf 1728715) (lf 1728715)) (lf 3473729)) (node (node (lf 12282159251) (lf 13825064988) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 954868682575216704) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 936838889694953508) (lf 7449927719) (lf 7449927719)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 15033172003) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 7822284265248361283614) (lf 12148121765) (lf 12148121765)) (node (lf 8781650092566125297862) (lf 950356289807319082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130743)) (node (node (lf 1155085) (lf 94567664697360) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 109963645616186) (lf 12953460881) (lf 12953460881)) (node (lf 1827033) (lf 765686710691774472) (lf 1827033) (lf 1827033)) (lf 3522845)) (node (node (lf 114910844559501) (lf 98966247964696) (lf 114910844559501) (lf 114910844559501)) (node (lf 855786745484361882) (lf 1117002670831239240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826975) (lf 936838893184614436) (lf 1826975) (lf 1826975)) (lf 3359055)) (node (node (lf 720660063086346376) (lf 954863182198259740) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1646665) (lf 1008922873220038740) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 8781532981377116962864) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 878307490117713936))) (node (node (node (lf 10134560903) (lf 918841538581725238) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 14228488276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 1004407182319927344) (lf 53331750395977) (lf 53331750395977)) (lf 8523833451)) (node (node (lf 918813498284261508) (lf 927840488949137424) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 113263120072776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385289) (lf 936823496532164616) (lf 5973385289) (lf 5973385289)) (lf 3260711)) (node (node (lf 12013723795) (lf 8265096191712208519192) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 8265006136212335362102) (lf 69823216672799) (lf 69823216672799)) (node (lf 942187) (lf 855781796473192498) (lf 942187) (lf 942187)) (lf 3375457)) (node (node (lf 837756402512576650) (lf 918844280247222300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 114912455598217) (lf 1004417075240370184) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639371844329750628) (lf 1044949470007853136) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 1597468)))) (node (node (node (node (lf 548875) (lf 878307491057238046) (lf 548875) (lf 548875)) (node (lf 8191210140077751713934) (lf 100066161770526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 59928820162629) (lf 122605479493652) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695729)) (node (node (lf 110511187370119) (lf 1117004868713644108) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130965958639626) (lf 113261241417806) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1008921229322191048) (lf 1071984269629177960) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3449251)) (node (node (lf 927828394321764486) (lf 86871619387416) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322663) (lf 136354475212896) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 1071944681774759950) (lf 761931) (lf 761931)) (lf 3506487)) (node (node (lf 954862087250813060) (lf 109962706092060) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575585) (lf 1116994970625966138) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 6272640672762163413028) (lf 7315693637) (lf 7315693637)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 12885426211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 927840489888661534) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1004396186398179364) (lf 1695823) (lf 1695823)) (lf 2039989)) (node (node (lf 2885804043) (lf 900799095143366672) (lf 2885804043) (lf 2885804043)) (node (lf 96768634470540) (lf 1474686) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295802005) (lf 6125057697579801018376) (lf 14295802005) (lf 14295802005)) (lf 3178773)) (node (node (lf 88520417992845) (lf 109961363914776) (lf 88520417992845) (lf 88520417992845)) (node (lf 3959840811) (lf 1116994974249844794) (lf 3959840811) (lf 3959840811)) (node (lf 6510321749) (lf 855771900063236116) (lf 6510321749) (lf 6510321749)) (lf 3195205)) (node (node (lf 6715326495144419672198) (lf 16643981340) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412634141899923931268) (lf 918844282663174216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 765703199876530214) (lf 16577798375) (lf 16577798375)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1335408) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 900806795349000222) (lf 99517413499013) (lf 99517413499013)) (node (lf 8781650092016033906830) (lf 950363986388828202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2039929)) (node (node (lf 9887797105876965343236) (lf 105562780467216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289920815357227327522) (lf 123157785346106) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728711) (lf 7674647250169005228040) (lf 1728711) (lf 1728711)) (lf 3473695)) (node (node (lf 6493974569610265067656) (lf 7822239225953552613400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 21206876188) (lf 1117005969366122574) (lf 21206876188) (lf 21206876188)) (node (lf 1585320401457348696) (lf 1071947981517602854) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375445)) (node (node (lf 972865490711134344) (lf 100064014286876) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 57729259970569) (lf 1117015860944175200) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 1044931877821808688) (lf 15638241481) (lf 15638241481)) (lf 107212048416784))) (node (node (node (lf 11208351879) (lf 900827140743299136) (lf 11208351879) (lf 11208351879)) (node (lf 11879637129) (lf 1409150) (lf 11879637129) (lf 11879637129)) (node (lf 53331750395921) (lf 122607358541872) (lf 53331750395921) (lf 53331750395921)) (lf 14093884496544365527102)) (node (node (lf 1171471) (lf 7527172381168909221904) (lf 1171471) (lf 1171471)) (node (lf 12148056213) (lf 13422805064) (lf 12148056213) (lf 12148056213)) (node (lf 8120967257) (lf 720657313635139596) (lf 8120967257) (lf 8120967257)) (lf 3244331)) (node (node (lf 46731190509587) (lf 94568603435036) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115691372703) (lf 900819988549009462) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 127554087092280) (lf 1925349) (lf 1925349)) (lf 3490145)) (node (node (lf 1302559) (lf 954876376337989660) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769540) (lf 1004392886252634124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69826572574823) (lf 109964249595932)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 112160789856286) (lf 106113677910161) (lf 106113677910161)) (node (lf 100344237589254090412032012) (lf 122607358967856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13577312605488242360368)) (node (node (lf 110510650499205) (lf 116561319690324) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167038635) (lf 123156846067808) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008921229322158224) (lf 7674476113383164837896) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178761)) (node (node (lf 26939175854093) (lf 8264852997332330070040) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986125593821334) (lf 16644030584) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007699) (lf 7674593210272011567118) (lf 1007699) (lf 1007699)) (lf 3277113)) (node (node (lf 2080563219) (lf 136350985551900) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 7822338327135587500096) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7231916400593078714404) (lf 15638241477) (lf 15638241477)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 13423108168) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 6863008537417445982238) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 1004407181514620964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1745077)) (node (node (lf 11476770955) (lf 1116971880478375952) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 112162400469046) (lf 62126769446929) (lf 62126769446929)) (node (lf 729111) (lf 738665112927502344) (lf 729111) (lf 729111)) (lf 3424537)) (node (node (lf 114908697059465) (lf 123155503644696) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276715) (lf 927847088434823232) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 8560145015501272629268) (lf 6241820701) (lf 6241820701)) (lf 3375433)) (node (node (lf 48932092846101) (lf 105565196386332) (lf 48932092846101) (lf 48932092846101)) (node (lf 5302198343) (lf 954873079682203720) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 8781505954281794551846) (lf 16040911047) (lf 16040911047)) (lf 3539327))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 1324114369164140578) (lf 1116979577463177246) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 62127843434573) (lf 1044951123436044330) (lf 62127843434573) (lf 62127843434573)) (lf 1693419988264353848)) (node (node (lf 95117487743115) (lf 9664593936) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617462112403) (lf 109964048269376) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023647) (lf 936823494652919816) (lf 2023647) (lf 2023647)) (lf 3195173)) (node (node (lf 7674638256168252850312) (lf 837753102030815256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35738356244511) (lf 12080627824) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272225) (lf 1044928582776586282) (lf 15101272225) (lf 15101272225)) (lf 3539285)) (node (node (lf 3959660571) (lf 1008908577555300380) (lf 3959660571) (lf 3959660571)) (node (lf 99135754527527676485877768) (lf 950352988990685192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 7674728344649111994430) (lf 7449976939) (lf 7449976939)) (lf 878307490654584856))) (node (node (node (lf 7305658333200028598407) (lf 1008911880586788928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815461) (lf 100067101769782) (lf 15637815461) (lf 15637815461)) (node (lf 62127843385361) (lf 122608297689144) (lf 62127843385361) (lf 62127843385361)) (lf 2040001)) (node (node (lf 9961593097067773902854) (lf 918813496337596432) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339772796967) (lf 136353133035596) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 936836692819181580) (lf 8120901657) (lf 8120901657)) (lf 3178801)) (node (node (lf 99516071190675) (lf 837756396002066460) (lf 99516071190675) (lf 99516071190675)) (node (lf 864796144299327646) (lf 927841587252805686) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 936853186835775550) (lf 1925351) (lf 1925351)) (lf 3211625)) (node (node (lf 10551960982613777367054) (lf 1117009263874179100) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769480) (lf 1004407179904008204) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040935654) (lf 123156241842204)))) (node (node (node (node (lf 1204359) (lf 1409187) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 10604118046) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082829) (lf 116011631378500) (lf 114912724082829) (lf 114912724082829)) (lf 1990835)) (node (node (lf 10268844169) (lf 123158389571680) (lf 10268844169) (lf 10268844169)) (node (lf 1053936882281627786) (lf 12886376512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 8781289765007005958152) (lf 1728707) (lf 1728707)) (lf 3178765)) (node (node (lf 44533509398543) (lf 837764098891923480) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524279136281) (lf 918834391621926966) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 936826793187803150) (lf 1007643) (lf 1007643)) (lf 3162431)) (node (node (lf 10671562903) (lf 12482723868) (lf 10671562903) (lf 10671562903)) (node (lf 46734412161093) (lf 7822347334334842257472) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 7674701308757696561188) (lf 15369543845) (lf 15369543845)) (lf 3473785))) (node (node (node (lf 2483200005) (lf 13825761358) (lf 2483200005) (lf 2483200005)) (node (lf 160531180961796) (lf 7084387480700872769566) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912858300559) (lf 1071979317867429924) (lf 114912858300559) (lf 114912858300559)) (lf 8523817079)) (node (node (lf 13624270987) (lf 11543904272) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667154960) (lf 12214730806) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 581655) (lf 747672312182259720) (lf 581655) (lf 581655)) (lf 3375389)) (node (node (lf 88520417976457) (lf 819754098428919832) (lf 88520417976457) (lf 88520417976457)) (node (lf 104466155454634) (lf 1116998272784728128) (lf 104466155454634) (lf 104466155454634)) (node (lf 1040479) (lf 8781587009179482718228) (lf 1040479) (lf 1040479)) (lf 3539273)) (node (node (lf 10330573028832560988168) (lf 837769590141796380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15503843527) (lf 927853680941187148) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 8781505956480817807402) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 13087703152) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 12886310976) (lf 12282290311) (lf 12282290311)) (node (lf 44535523123217) (lf 1071972721200316458) (lf 44535523123217) (lf 44535523123217)) (lf 16712130793)) (node (node (lf 112709673787525) (lf 837768496401563664) (lf 112709673787525) (lf 112709673787525)) (node (lf 6863008549520194945170) (lf 123158187999296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023575) (lf 7674701293364533772296) (lf 2023575) (lf 2023575)) (lf 3326245)) (node (node (lf 3422740499) (lf 7822284261949826400280) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956063) (lf 9150422830154240180278) (lf 69823350956063) (lf 69823350956063)) (node (lf 876645) (lf 936845490254381104) (lf 876645) (lf 876645)) (lf 3539287)) (node (node (lf 10671579275) (lf 927847081589604380) (lf 10671579275) (lf 10671579275)) (node (lf 110514274869385) (lf 950363984107126792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 8781587032269226901566) (lf 16040943787) (lf 16040943787)) (lf 89620801110044))) (node (node (node (lf 9739988966106397196292) (lf 105564056043584) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342116) (lf 954865387127341114) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912858316945) (lf 1071979319612260414) (lf 114912858316945) (lf 114912858316945)) (lf 3162371)) (node (node (lf 113809185431687) (lf 98966247276568) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407757334) (lf 13825343566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 76973062160396) (lf 14564368537) (lf 14564368537)) (lf 3162419)) (node (node (lf 117108257235077) (lf 954849988058529820) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 1116992771602710582) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 936856485370658884) (lf 1990891) (lf 1990891)) (lf 3195245)) (node (node (lf 105014166282395) (lf 8456634396) (lf 105014166282395) (lf 105014166282395)) (node (lf 7181295691) (lf 1004399483456716814) (lf 7181295691) (lf 7181295691)) (lf 131407344877774) (lf 10939777052))))) (node (node (node (node (node (lf 90119) (lf 107214464598046) (lf 90119) (lf 90119)) (node (lf 8191210140627843104918) (lf 1116987276192055326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893197963) (lf 116009215361044) (lf 13893197963) (lf 13893197963)) (lf 62129856913457)) (node (node (lf 84122371432583) (lf 109962102554696) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 1008916279237279816) (lf 1400875) (lf 1400875)) (node (lf 114912724066449) (lf 1071979320820219984) (lf 114912724066449) (lf 114912724066449)) (lf 3285391)) (node (node (lf 7600770206283894702214) (lf 1008889885857382424) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 855771899660582926) (lf 14564270233) (lf 14564270233)) (lf 3326259)) (node (node (lf 954862087250813074) (lf 1409052) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1441187619047669808) (lf 927843786276061242) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 127554087125096) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079184) (lf 864790095105359902) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114362968260748) (lf 130856850292846) (lf 114362968260748) (lf 114362968260748)) (lf 1990837)) (node (node (lf 1138699) (lf 711647907975233552) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 15033860192) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 936836692550746120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3457297)) (node (node (lf 10035389090457605750792) (lf 100065759117336) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1531963) (lf 900822192135667770) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 8560226076996030562318) (lf 1728667) (lf 1728667)) (lf 3506497)) (node (node (lf 10671546503) (lf 14227767324) (lf 10671546503) (lf 10671546503)) (node (lf 117111747289221) (lf 1008911878103760960) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 8781587017975575740452) (lf 7986798631) (lf 7986798631)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 8265006123018195828766) (lf 11611185285) (lf 11611185285)) (node (lf 8191291231262545068174) (lf 950357389318963242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880247)) (node (node (lf 15944059559941) (lf 12080775184) (lf 15944059559941) (lf 15944059559941)) (node (lf 105564995944592) (lf 112162668904506) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777863) (lf 792708304966385672) (lf 1777863) (lf 1777863)) (lf 3359007)) (node (node (lf 97317584773257) (lf 1116991673835913240) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362559517) (lf 109963243405384) (lf 4362559517) (lf 4362559517)) (node (lf 1843297) (lf 1071946882005975076) (lf 1843297) (lf 1843297)) (lf 3440975)) (node (node (lf 7969714099905612644488) (lf 1008906378532012060) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259987013) (lf 1117009263874408532) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016103) (lf 8560226095687728234544) (lf 16712016103) (lf 16712016103)) (lf 900827137522073616))) (node (node (node (lf 11208302727) (lf 954870335600754742) (lf 11208302727) (lf 11208302727)) (node (lf 11879637157) (lf 15033794656) (lf 11879637157) (lf 11879637157)) (node (lf 62127843418185) (lf 950373882396278832) (lf 62127843418185) (lf 62127843418185)) (lf 8523833403)) (node (node (lf 7527046280383705464964) (lf 98965711093776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 116561655005256) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 8781587002582412951560) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 12013756563) (lf 9150539907251877609496) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719620923899934) (lf 864791191529979958) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 942147) (lf 936846589766008882) (lf 942147) (lf 942147)) (lf 3408225)) (node (node (lf 1946329101) (lf 1117002666804314140) (lf 1946329101) (lf 1946329101)) (node (lf 128107668906181) (lf 122604674187272) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749317144652) (lf 8781695128555888640080) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 100066497314844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827138461597726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 102265185058846) (lf 88521357598865) (lf 88521357598865)) (node (lf 59929625468997) (lf 116009483894820) (lf 59929625468997) (lf 59929625468997)) (lf 62129722499121)) (node (node (lf 13490004103) (lf 1117004870861127756) (lf 13490004103) (lf 13490004103)) (node (lf 10994736881380117200906) (lf 1008922876307046484) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8265082710607389065360) (lf 130856849883244) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3482023)) (node (node (lf 927828394254614662) (lf 810734804546076696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855784546461073558) (lf 15033417824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007709) (lf 7674584203072756809742) (lf 1007709) (lf 1007709)) (lf 3178809)) (node (node (lf 1237015) (lf 113261241024540) (lf 1237015) (lf 1237015)) (node (lf 12953460897) (lf 7600959383852160712768) (lf 12953460897) (lf 12953460897)) (node (lf 7315693605) (lf 6567788577942053109796) (lf 7315693605) (lf 7315693605)) (lf 3482023))) (node (node (node (lf 1089541) (lf 12886237248) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 98966650617886) (lf 352291) (lf 352291)) (node (lf 61028331806735) (lf 1004399484933111844) (lf 61028331806735) (lf 61028331806735)) (lf 16711852213)) (node (node (lf 5033517067) (lf 918813493921284112) (lf 5033517067) (lf 5033517067)) (node (lf 95119165653132) (lf 102266795671606) (lf 95119165653132) (lf 95119165653132)) (node (lf 972894631594852500) (lf 6567779555349635563528) (lf 972894631594852500) (lf 972894631594852500)) (lf 3277077)) (node (node (lf 97316511015053) (lf 112160387203096) (lf 97316511015053) (lf 97316511015053)) (node (lf 8254873643) (lf 102266662010938) (lf 8254873643) (lf 8254873643)) (node (lf 6510321741) (lf 936836693356052500) (lf 6510321741) (lf 6510321741)) (lf 3260741)) (node (node (lf 1253401) (lf 1032220) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 9150503904843137646664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1071947978161717286) (lf 15638257863) (lf 15638257863)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1597552) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 927828393113272350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 1004407181917274154) (lf 1712209) (lf 1712209)) (lf 66528440295481)) (node (node (lf 9887797112474236461066) (lf 109960827043856) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11289920813158002606098) (lf 12483166266) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023635) (lf 801715507710803976) (lf 2023635) (lf 2023635)) (lf 3490079)) (node (node (lf 7674566190327676371080) (lf 819738703521300504) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 21206925340) (lf 116560313172052) (lf 21206925340) (lf 21206925340)) (node (lf 1585320401457348688) (lf 801734202898137130) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391829)) (node (node (lf 972865490711117960) (lf 864793387331960860) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 57729796874249) (lf 1117015861346893920) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 8781695110963702595632) (lf 16712016073) (lf 16712016073)) (lf 878288798956634136))) (node (node (node (lf 13355835527) (lf 918841539252813888) (lf 13355835527) (lf 13355835527)) (node (lf 15637815463) (lf 112162267037772) (lf 15637815463) (lf 15637815463)) (node (lf 62127843418129) (lf 1071972721602969648) (lf 62127843418129) (lf 62127843418129)) (lf 14093884494345342271550)) (node (node (lf 17043571204107) (lf 7600959357463881646096) (lf 17043571204107) (lf 17043571204107)) (node (lf 99517749035156) (lf 116561923440716) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288921) (lf 792721504743063564) (lf 6510288921) (lf 6510288921)) (lf 3260715)) (node (node (lf 46731190542357) (lf 10603446300) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911309471) (lf 900819989488533558) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 10738303032) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 10551960965571011592206) (lf 113257214492700) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7969930299079227113608) (lf 950352989259120652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826572574799) (lf 113260637044764)))) (node (node (node (node (lf 1335429) (lf 107212987826206) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 113260301500446) (lf 123705863954577) (lf 123705863954577)) (node (lf 100344827885064449117683724) (lf 10738098232) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13577312604388730732592)) (node (node (lf 10268778629) (lf 116559172321364) (lf 10268778629) (lf 10268778629)) (node (lf 129204227498123) (lf 136350985601144) (lf 129204227498123) (lf 129204227498123)) (node (lf 1008921229187940496) (lf 720654014831771656) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211529)) (node (node (lf 44531361898509) (lf 711652312464211992) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220062870) (lf 837769598329110582) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679963) (lf 8781397854696597929998) (lf 679963) (lf 679963)) (lf 3178813)) (node (node (lf 2080563207) (lf 11543756828) (lf 2080563207) (lf 2080563207)) (node (lf 1630403) (lf 8265060184905422045248) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 7674638258362913259556) (lf 15638241445) (lf 15638241445)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 13423370312) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 7600878300367170224158) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 1004417077119418404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15369674933)) (node (node (lf 13624254603) (lf 79173293146128) (lf 13624254603) (lf 13624254603)) (node (lf 167130062790672) (lf 113261912113206) (lf 167130062790672) (lf 167130062790672)) (node (lf 680007) (lf 6272640657369000624136) (lf 680007) (lf 680007)) (lf 3473689)) (node (node (lf 97317584773263) (lf 10201464856) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015911276699) (lf 954868686199095360) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 855765300309114900) (lf 6241755165) (lf 6241755165)) (lf 3408201)) (node (node (lf 10330573011789929414664) (lf 12080513052) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 9150539933640156676168) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 801734199408476202) (lf 16040911015) (lf 16040911015)) (lf 107212047613968))) (node (node (node (lf 1006706695) (lf 1335422) (lf 1006706695) (lf 1006706695)) (node (lf 1324114368157466630) (lf 1474732) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535523155985) (lf 1044957720505810986) (lf 44535523155985) (lf 44535523155985)) (lf 13872496543862660726840)) (node (node (lf 112709673787531) (lf 136349106503696) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816485367955) (lf 112163071557696) (lf 102816485367955) (lf 102816485367955)) (node (lf 1826967) (lf 1044909887320424456) (lf 1826967) (lf 1826967)) (lf 3227941)) (node (node (lf 7674638256168252833928) (lf 7379562404179991855128) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823350956091) (lf 136351522472056) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101206689) (lf 801737501433020464) (lf 15101206689) (lf 15101206689)) (lf 3359063)) (node (node (lf 2080595987) (lf 102262098051100) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485861384) (lf 1004399483054063624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 882809987817570366) (lf 7315742763) (lf 7315742763)) (lf 900827138058944536))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 1116992774689718326) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192721) (lf 130856849883192) (lf 62128917192721) (lf 62128917192721)) (lf 1843393)) (node (node (lf 87420906365067) (lf 927820695592353808) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930791) (lf 13691240524) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 7674584201973245181964) (lf 15101272277) (lf 15101272277)) (lf 3211569)) (node (node (lf 117108257235091) (lf 864777994168942620) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565935583390) (lf 9150539923744552026166) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990887) (lf 1044939577892864062) (lf 1990887) (lf 1990887)) (lf 3228009)) (node (node (lf 86441664369572064459407374) (lf 116556688949276) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443753096) (lf 122606285078542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 131407344877774) (lf 123158389325852)))) (node (node (node (node (lf 1335431) (lf 1597612) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 136350046027806) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713566560397) (lf 122608701145156) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243)) (node (node (lf 110511187435657) (lf 13087260784) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 13423247432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1990867) (lf 7674512142180183867400) (lf 1990867) (lf 1990867)) (lf 3244301)) (node (node (lf 26939175837705) (lf 954857689203769368) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023577) (lf 927841590876684342) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608356753915930) (lf 7674701296663068655630) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)) (node (node (lf 10268893319) (lf 12885426204) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 927847083871420480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8560145024297365651492) (lf 1892455) (lf 1892455)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 13826023502) (lf 4630814725) (lf 4630814725)) (node (lf 160535408844834) (lf 8264979101420431556638) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405666967751) (lf 950352991003951142) (lf 131405666967751) (lf 131405666967751)) (lf 8121147447)) (node (node (lf 11476885643) (lf 900814493138354192) (lf 11476885643) (lf 11476885643)) (node (lf 12953460909) (lf 136351656640566) (lf 12953460909) (lf 12953460909)) (node (lf 974871) (lf 6567806576947399835656) (lf 974871) (lf 974871)) (lf 3391773)) (node (node (lf 114908697043081) (lf 837768496938434584) (lf 114908697043081) (lf 114908697043081)) (node (lf 104466155454618) (lf 105565196894272) (lf 104466155454618) (lf 104466155454618)) (node (lf 778271) (lf 765702107344224292) (lf 778271) (lf 778271)) (lf 3375437)) (node (node (lf 88520954929301) (lf 864791188308672540) (lf 88520954929301) (lf 88520954929301)) (node (lf 13893165191) (lf 954876378217087054) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 855780690384846896) (lf 1908841) (lf 1908841)) (lf 98966986424336))) (node (node (node (lf 2617368583) (lf 13087703166) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 13423181896) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192783) (lf 1071979318270083114) (lf 62128917192783) (lf 62128917192783)) (lf 2040041)) (node (node (lf 112711552868493) (lf 864790094165835792) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273753084066) (lf 12885819456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002143725928598) (lf 8781505937789120135176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3162407)) (node (node (lf 10134659219) (lf 864774698855563288) (lf 10134659219) (lf 10134659219)) (node (lf 34638576148511) (lf 837769594705231926) (lf 34638576148511) (lf 34638576148511)) (node (lf 942181) (lf 1044931881311469616) (lf 942181) (lf 942181)) (lf 3359067)) (node (node (lf 12550660251) (lf 954868679756480540) (lf 12550660251) (lf 12550660251)) (node (lf 114912455614601) (lf 936823494854443016) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 1044939574403203134) (lf 15772246187) (lf 15772246187)) (lf 107212987154460))) (node (node (node (lf 9740205138888510980100) (lf 107215269642304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 1008908582655885370) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123709085573321) (lf 122608700719172) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 113810124972175) (lf 819738698689249304) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730988573316399126) (lf 136353267253326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272265) (lf 1071933684510556172) (lf 15101272265) (lf 15101272265)) (lf 3195187)) (node (node (lf 117110136316053) (lf 1008893184392282140) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592313) (lf 7600923351756606799930) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 1071964474192019524) (lf 1925315) (lf 1925315)) (lf 3244397)) (node (node (lf 105014166282383) (lf 136347898544156) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893214411) (lf 1004407180038225934) (lf 13893214411) (lf 13893214411)) (lf 62129856946281) (lf 13087260700))))))
set_option maxRecDepth 524288 in
private def p25884 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c374867f0e2e0d2a342c8f71976330c11785610ac60a3437586ed0d061a1466a86e10e020bd472f82529d1b3354746824511ee00dc65d8cc319923a7466682f515320cb41c28a9b153a0da419e4e9d9d1a0914053802311ee00dc65d8cc3045e33241198e9f070a3a8416e82e305e215dc12a86e10d061bac74e828d0bb2339a750c0a711ee330c117832705121ba433f87171d1d3a7e74682451976167c2d28ce71d3b008c47b8037199208cc1c28a9d1d3a3a6674c82e29d3b008c0f1834106d23a6e1708e998afa17d2746c0a711ee00dc661822f19923a3419382890dd219fc38b8cd51d2f0e141a54e8d99aa23dc6618a5b0656337401b8cc9070a29741c68ca68cfb19f40074e8586fa39e66538e4583fe0dda47bc037199233541c288f71cf232ea47bc8f719ba3a3466a82331d0a0bd46668335053223dc66e8cd51d0a0bd4666833505e23a3411980231c8a0b92742ce8d006e332474b88f719ba3a34119829914ba0da452c48f79d1a33541198e850cfe1b7c73c8cbb045a0bdc12a82530b4a017c47b4e799d1a29a41358ce3006e39e46644e97816a02ec64a81511936045445e4e858dea3a1401b8cc9016a02ec64a8c9b022a0ada742c6f5006e332474285dd1d2b37dc15c4e859d1a3a12747c32706953a3601b8cc9054a091464a8e8f01763a32747c037199233947478cbb04d6338c306824515513a4e0f0833e9d1f09141198e8f0bf633541248245006e09441418e8f0bba16ac66483850466208c54e85851d26333417a8a9906d2191c1884e93866a0b6c66e82f715313a4611682f505993a3e01b8df715511a06340800e9d1b326c0a88115118d3a2e3c987189d1307fc6534e8784060412742c23305391bf63d186fc9d070ec46704e81872a0ec2039c07309bd39fe2f282b90efa39863d286f68f0719fc730468b8d161e0a73ec7a30dbd1b8e34286e29cf7175c1454e798c1a339273bc6df0f461bd273ac585005a098c2c2802d0c9239a60d5831694df008c14982e28e0708cc2cd861d049e005417046ad85161a762eb8ce48d0f1b843d286ea806f099c01b45678d0e1c0a1fbce6f0e2d00de65d822d1cd2327c3568cd519ca00dc66183f7005e01240288c9519c210ac0f380ab082229bc17480d1199a1a740ad82f5065a19fc37e82ca87ef00dc661859b197608b47348c9f0d5a3354119824f04ea0ba46718ccd0b46056c17a832d1ced00de2cd8cbb045a39a464f86ad19aa08cc73a824f04ea0ba46718ccd02b60bd473c80a7017602d464d8c9500be00dc1fb86e10d061a0437f800f0ace0b3a73ccc9f199a056c2d1822d05320c9c73bc2cb0dfe1a0c37082549ceb33940248051192a3384215841114c139ce1ca80510b3a0eb2738c39500a216741d745e38baa178a737c7a30dd139ae3d286fe9cd30bb402686ad1cc708cc2cd824e9cbf002416746ad854e0a846728c951986175c0558e5f1cc633843568267197633547348c9f1cd639b6256818a9cd708bc0ac8163199a0cb417a828f0dda1e4c38082ca9cd332540f389989ccf07fc11046ad9cc633842ce8ce5054e32541508cc31cbe175c1768c9f0d5a39961748ccc8d431d8c35046ad806e079c1ca80ab045e0cb40ad828f0dd219fc34e86ad01a205cc20584a30761398e1538c9519ca10442c682a11986175c731867f0ef617a2731cce5192a02ac2eb822f1cc31ba41464e5f8156175c1178233002a00bc028824d009a338464f841103ce034434e867f0dd20a3c193832d199a397630e82e29cb70b1c5dec389194d2ece3bf8bad8f261b5a5d5c58f007a090a47bcc9b19ce02ec2ee829c91eb1ba43d1877a91e713dc2ac48f1845e017c12b48ef8d4a04363d586c68217042c00d810c8c731874174863891db23bc47988ed08ce114447b48ef91ea23b4478845511dd23d647a8bad08ae2eca47ac46f08c62eaa479c47508d211745de48ed91e623d422d88ec9cb30a0c13d85970ba1395e13a82ae8d2318f432b868f870e1e643cd872283771e743cf868f0d221cec35c83d5097a06ea72ac78f0e75394e2a084ff09161562728ca29146217045174e4f804200442cc83ae9c9b0ad449b4e4b8a82126c27b84de9c37150423d83ff088d0f9e2a18e1a87b70f9c1ed84de9c9317742fb4bf397e62fd426f4e47866a0b942be829e9c8b15f414d4e4386f230d2720ce0d041a38fe0ee802c87ef168c12c43f187ee131c1f84e3d872a12b42cc83b09c77176c2954e398a0e072a71bc507039938d63b38e338f4e1d3a718c535094e07ac717c7510f361b02716c53103d6152c715c6bf0f4e1d9a714c3fb0829389e11982350501389627f847f076e386470e83f5080a388e2d585f49c4305fc0e544b9897e12e43354e1f8a860edc1ff8479088d38762a0847f1c370edc2254e19876e150423f84468bf7177414f45f98bf615d42fc4e178d8e1eac3584e158a120732709c53f03b2199c0f98e118cd6383e367876f0f65073e26f86490b0907160e784cb038938360d181db0419382e2c985d09c130ad42378e0781920492702c53f03a637fa701c1df040d380627a831d0ca937fe1ac8df89bfb14e4271852d0a9937ee4a38b3d06322c826fcc19903e137de6738ce50c0633226fac53908ee13bc2a84df3816602dc2954df1845e0cac1454def82c60b826f6c22b0481) (q (ReplayFast.packedGroup 6 0x2ef436987a30dd215dc12f85b719ce176447b8cdd052e008c7444297847200dc659822b05ca0c9c14780a71d1103d664d8173198602b43578cbb052e08e401b8cb30456399c1808bbd0da61e8c37486a3051a0a242ec832719ce16dc2fb8265085a0afc02a80f503da0dc25dec037196608ac5de4e67806e32cc1158cdd06560a2437687930dae2ef2357c1731986335401b8cb31cba1abc64d86eb80be08ac37582570ab6158411f8e950d051bae11586df0dc21e8c3d286d30dd608fc2ae86829cbb00dc659822b19ba0bdc74e87a30da62ef611f858f19c91abe5de86af194d1e0e71182808e370d2c255c7870e350be60b182eb1cb90a5e0b98cc319aa00dc659822b0ba612ac64a8ce50b1e0be465d823f0da61e8c36f86e904b6337414b8683193604bc5de8e7906de08846534683815a0a3214bc17319860be465d8cd5006e32cc1158ce50b1e08fc36987a30dbe1ba412d8cdd057e329c2e98037196608ac1468e7b015a0c9c14b425b85ee096a17cc037196633942c78173198608ac11f85d3006e32cc11586d30f461ba417c828f064e1a0a17cc6d70f261c6466a8575047202b464d806d04ca0c0466e837f05f11a0e2e98037196608ac147832b0f063372255c5d302e6330c01b8cb3045600e405584ab0d051e0e1808a828d5f04dc73344ab8f061b4a14bcc9b03fe0dc20b9c239006e32cc11582a319ca32542c7803904861b5c36c87930f0e1dfc3578ea11d4a327c0f3861d052e0b9401180150056056414f81730ada174c25185e90763102c2088e82852f0bc41518c95193e079c01b8cb3045633942c7803904861b5c3c9869f0da61e8c36f82391d52004c01380a7052e0344205841119c216641d883ad0b0a12ac2cf83b907ea16c47538cba9d530a8c64a8c9f03ce339411c829f0bf615b42ba85d319ce00dc659822b0b1e00e466a82430dae1e4c38c877f17c22f941a785e90d5a0dfc2088ce319ba3384181830507b6197c2e84ea585d63a92723c23906020b94723857700360992753c22b04a93a960b18ce5054632547508ea384723972750c037196608ac2c7803919aa090c36b87930e320c9c19a8cdd06fe0d2a74fc2a3192a079c1a64e9d8dbe1ba412d4e9b8b1e37b274cc0111d133a240824e959cde1b4a748c7630e613a3638c834a9d0b39f43694e7f87720fd2736c0470305399605a829884b70cac14582890ac2001c12d4e5f8bae17a2356c5ff0d5938f61dd802c9be317dc0f6842d01e92a0e11c85750afa099400e82e491ef17646f847778daa398415c46ff8472006c01182650aee0b9216ec5a50bb20b72356c5d50bc91a4e11582888d1b00e433f4685809e39b2341c037196619fe115823c8b53162c6f64061809e38f201bc0371992018466a838504d6338c47b8cc319ca175c30685871cfd169e30682b88b2f1e4c3bb432f83c60784016416580da0992030c8f71976330c1178cd500c2059466682f504aa1b8434186eb0dfe0cb474885650515059647b8cc3045e32ec01b806119aa059466e82f704aa1b7c33f871719920e0c17cc32b0695059601b8cd519920e140b280611d1a23dc01b8cbb1986332452b824b05ce327c67285d705ba19fc37a8717056e3a741a742dd845e1b7c3748257000e0a320b2c06119aa23dc01b8cbb198608bc664816519ce176416e8257000e0a34374867f0dea0e1401b8e9519910b7601b8cc90dbe19fc37a8df7036b0e1415c416580c200dc14188f71976330c11785ab02ca0bc412a86df0dc219fc34186f50dd61ab419381b5193602b434e828c836b0bc412282470466165c00e8e9882cb00dc14181b5006e0a0c2d5824500c2335474688f71976330c66482330dd21bac33f86830dea1b844788c9b070a0adc088868480c300dc1418cd5197633242d28ce7065e018417882f5199a06d4374867f0dea0e140b241b5848a23dc661822f04661ab41938e9f05bd059666a8cbb00c20bdc66e82f5199a0be4178832f048a169467385a70b52167c2b08e8d11ee00dc661822f199208cc5f18bdf056e04443428c9b015a0a3465386e90cfe1c5c1c68b3f0cde1ebc34687590982059474782dc82cb138466a816302ca327c0e581b512811a1654e8e9b003a04141b585f50afa0b7a030c32f048a091c65d85a519ce158c01b828311ee330c117823300c2001c00580ad04a6326c36f86e10cfe1a0c37a86eb0dfe1ab416783270656333466e85971c4600742be82e280c30cbc12282471976158447b8cc3045e1a141468ccd0dd21bac33f86830dea1b84129805500be326c2cb806119b9165e7468037199208cc4118a99005a0b6474282b7153a04441b6810480c332ec47b8037198608bc2b0828d0dd61a0c370825300c2017c374867f0e1e1bd419785a70b5233546648be317be0e0c15b8323064213d426087570d261a9409180c505590cbe197824b14ad0cbe2cb80371976169c2b08cd511ee330c1178cc9070a0cbc145828d065602b466e8a5d14b20db45368e1314010cbe01b8cc919aa0e142cb8cbb0b4a169c2d4856111ee330c1178be317be1ba4375867f0d061c3c37083230642094c27a806109821d6434687af194e397c195832f0cda33741c68a828b2f08cc01b82830b2e093c65d8cd505ea399274fc57d1c453a7608881e701c6325272fc03719920e1447b8cc3045e) (ReplayFast.packedGroup 6 0x1c841c34e6589d23992756c19d0a8a083c10281cd039203dc0ba8e8a9d5717fc3028dda9d530d8c708c53d1c2106e627a81b883033a3432a4179830205e40164ea78a8a06a40ef820c9d4b17041ea4ea189b613641894e9f819207aa188c3ff0a5506e60dc82430ca90c3e18784dd062137de6fb86509c2338440f84e9d83423a6627e81c88dff151437f438383e20e0c1c34e95813e38da746ce330f2d3a2e048808700593a2624c839d09491c263d587089d071ddc3ca47578f561d5c2604e7b8e4e0e1a38ec51d0e391ca639587289cf31ec43a4c78f0e91399e03d81bc9ccb05bc0dc4e6189da14c42a64e5d8a7218fc33383610cd61e0c2a64e5b89e2391e2e086568a9313ac23885489c770b4c18a4e179be600b26fbc4bb07a937c603d81b699c315146704ce78a8a0db467380630415339e2a2836d177a0c240ed802c99c30dac70146e98a621ba266ec6e903221dc40f886d18e561b42664c4890ab11c2e3cd870a998714c427786e9037232ee3b486b58f361ad21b8c3710f512f7e5ef86c6996735a41c28d5a8edb1dbc3b64c9f9c2e06e264ac2d306792f96169833e97c714240e446a38a7a1a8a5efc7ab0ec92ef62a2836d0352081a351c54d0eca1eac36387a90d452a0e284869291e7077407b82048d6713a424c86b28e4f1db43b787268f071d943bbc7ab0f511d4608981ea8e9f19140d4873785a60c4a398c7651bf91c7629e864106ca19aa37fc36f0352380a374c4ef0a991b7e1db83f48daf0f5c367c74f0f4e1cda35fc79b0ea11ae624c84e3095238d46fe46b3895206e4357c74f0f4e1aca351c1f1097e19aa34ec74f0f4e1b22349c1a1039116ee3b786ce8b730d440f8440f8f4e1afa1edc077024d0ec63b6876f0f3d0e0e36383718f561c821b3c359063635a2199c19d1c050cc62a088f2861307741034241807e0902183c3a1095d0be618f84f503790a3e2dd85b909bd0a262ee85f484871e7c11ec76f0d7103ae37e86d281cf08ac165800504850036006803701ce09ea057c5dd1c4500360758bbd0da61e8c37480e7047200dc659822b001a33741808a830dfe02bc14f8c9b198617dc6738e23050902be07a8284801b08f466180e7001a0bc45de86d30f461ba411c8037196608ac1958289050a02b407a8c9a801b08f46618bbd0da61e8c374800d11ee339a006c28f19aa00dc65980e7199208f46618383177a1b543d286f7056e044415c87110646193436d87630e621b4c3d1871d0dd208e41158be317c22f7c5f285eb0b6e33942c7860d0bae39ec671828d06620ccc001800d015e02b464d806d01ea0414183830903da0d9c31e85f50cd215b43d685d10f4e0f141ed876119c2147c207839e851f08f4661803719662ef436987a30dd2029c1958692847b33540738cc907060a3c64d823d016a325408a8bbd053305cc15b423d81d6039c664823904790a3e07580e7199208e405d823d8bf637dc3bb8bbc82e7398436a416585ee169475340f58b620592075c32719aa039c6648385177a1b5c3c98e8c81cf00dc65980e7192a00e40b9822b01d60c9c19a8cc3047a02ac36987a30dd21a7414740eb977a1b4c3d186df01ea03ac66140f582e603d411c8037196608ac14c829b004602ec2be82e51c8e326c1788cbb00be094a075c17307162ef436987a30dd200dc65980f504560b1c653813719361bac2fb8cbb19ce0c0454185b70be9039e11c80f501d639946618ce5177a1b4c3d186e9006e32cc11585d701ce029c14640e781ea0be40b980e70bae2ef436987a30dd200dc659822b0d050be62eb80371966163c5de86d70f261dfc20585e881d705cc07a8037196608ac193833519862ef436987a30dd233942eb828f015a326c0978e5a81cf326c0978e9901cd03a6074801301d50a5e74586d682e705cc66e80f519aa0dfc52e4173871e329a07ac0f5047200dc659822b17c22f940b98cc30546339464a858f0072090c36b87930efe1c6414b8ce70baa1ab42f48ce30816104467083950b2a1a8c1938371069e079c6538c9f02c6013c0df83b10d5e05fc17c437199aa2f845f2837d06fe337430f86af033a0c0c1b846af8b2a0e541ed83a9075a13f402781ca8c3f16b430f83050cba192a351c037196605cc6618ce50b1e0a5c673822b19aa0a8c64a803904861b5c3c9877f0d5a338c2ea85e9082233842ca839508161c6407a823917c22f9474f834b193e0dfc0b1804f19ba329c1d883ad066a06fc0bf83db05f3187c17142dd84720be214bc1731986177466a8be505ba33741bf8173198633941518c95006e32cc115858f0072090c36b87930e320a5a16ec5dd04720cd414f85f50bf202ec06085b5088d0a5e30e8239069e0d2c0f38327193e0a7c1758a6e82e705cc65d8bbd0da61e8c16e8ce7057e335401b8cb302e632ec72e86eb19362f845f28783194e07fc1bb83371c7505ce01b8cb304560b045de86d30f461ba40b985b7052e339c64d85f78bb21a0a0b9c0f5035e2ef436a87a50e2205cc36987a30d461ba415f823904ca01540368c9b0bee33740568037196608ac144828d064e174c2ec83711be2339a2fbc0ad06a2399a0b9ccd505e20c04190837f19b903d611c817319861abc65d80f500da0afc16085f7052e09922fbc6af197605cc6618cd5060233741bf832b153a0b4c561429780da))) (q (q (ReplayFast.packedGroup 6 0x1eba7a4cf4903dd1066758860308313df636887a09c5738ac2a64f7b8f3e1db42a64f7981e634227bbc07703993dd62d78e0a9ee706840e64f71876e11127b7c08b033e071a7b6c51908313dae3b086bb1c853da63b6854e9ea3022c0cf8f509ecf012c1d544dd89ba07227b2c04b1ec716641d74f6181e607ca7afc3b51c613bd629684e308ca0e7477a4f5d81fa00b277ccef909513d6e07f81548f4b0ed43d24f5997be152a7abc09d03893d5604e81cc9ea7131c26d81ca8b97172c2c24f518a12072a7a7c59d1d013d363a4876a9e9706740e64f49897a10ca7a3c4531c613d161af81d91dc13d0e2f78437086a12f47a0c51b03dd3cfe1db84929e7b019c13e4f3b881e07aa79cc7490f6219ba36bc39d0a661b5c2534f3781e61de20c0c18109513cd61b1872a9e6710c473c86689e631ad47884f2f876a03cc7978f108d5f1abc2544f2f8d760f52796c25f0c9216f215ec1d905793c9e31e8f268f4b03cc3d24f2b814a3ca600e81829e4f17bc3344f25808a01042154f238846012c1d74f2188623c7e28c86689e3b14743354f1b821a1ddc38ec71d1bf13c660ef8be48eeb1d8c3ba4f178c7a19a278ac1df04193c4e01181829ddb06947764f118d961d1c3d24f0f9e0e090c6ff4f0d8cce3c2e31e866a9d7b0c7475e4f09876e111a783c193063a06f2782c045075537de2e08df69e07100429547a783561e9a780c3a108553bfe0c881d303dd38d671a84a49dfb14c42a681d30eca04340f74efb894e3be671987670a993bde1ce84a708261d0c3a94ef5894e38cc3b3854a8d9f14cc1ce86cf094d3bce0d1802c9de308140ef83729ddf13bc1674eed85aa05a2775c59907593ba61ff8444857b199c1af8e1082e737b40b982bc9dcf146c2194ed98a9638d42544ed3834605a2709c5b704c915a629b816f1cca0e74709400f801e15a275fc595075939a62ff84308d5f1abc0db4e6184ba39a2721ce430ca10f5e2e083d6849f01442ce824e9cbb0ec41674e4389760f42720c10d0eca0b3a718c3fb08610b9e173826b062938b61e486569c430b4c1874e138d5e129a387c67d0e1d339e2f784309987173c1f84bab8b2a0ea2537c3b707d91eae0218045095d1e9e0d2802c8f4b14ec76c47a389fa3b4a3cdc1a919cd096e29c8cc2845f08bc12d41bb89e606ea3ccc5451c811e4e24c8e308f1f14e4716478783b23afa35cc52d0d711e162768e5c8efb1514721477986c6384a120c59104811ab629c8e608d07161c356422d845a1a0a3b9c02514dd1dbe1158baa8aa313f4710439f86d628820f9c53f03e5094e1168252859f14e42a8423184620b3a166c23105990b4611882d0859708c41654257845a095a12ac22d04a90a36117828c851708bc1454291845e0a421c9c393073d08fe115823e886714ec21944a9893212a2252c4990949153e29c854e8cd714f433541f78a7e07da0f7c53f03dd07d629f81f48cdb14f433646698a7a19a2338c53d0ce110e629d8438886f14ec21b44318a7610c221ac53b08691aa63b786a88d331e4c34c47138f261c4a340c7a50d011cb63d2872c8dab1e9436a47638f4a1df23a1c78f0e851a9e3c786a68eb31e6c3ac47618f361e623adc7a70eb51d063d387408a3f1eac28f471f8e3e1de2399c71f0e651a6e3b1869a8e2b1e1c38a467d8f4619f23afc7a30f0915a63b985688a3f1d7c28f475b8ec2147a260c75b09811d763ae84c08eb31d642604ee58c7a3aa633381d91d513b8e2d18259845a09622a4c5390a913b860cc81f18a7e07c22a5c5390a9538060ce82068cdf14f43374dff8c7e3802664c53f1bfd18e62a08cc88613151418443338a8a0cca07ac23501e917de11785f68b37166c31c470385d21c0a76fc5b71c9117ee11b85fa849f08cc12743a9872a0ea21d7c395075d05a6250816884cb08d413245598a821562257c49b095d10261cc840887570e541d543ad872a0eb2223c543088d0f0e1cb83c2853f08dc14f429b846e0a6a14ec237053911262a18448888b150c222444b8a86112a226c543089933360068ccc85c708e417142e584720b92170c23905c10b7e11c82de9bdf08e46f7420b8a8a082a102c5450409380e2a28e02840f151410342098a8a0822768c4ff1da13a9e1b78ea69c1b15147064edd8336071a106c54504193b6e1dc84de9db307bc28d84329daf0ffc2134e839d06195276ac543076e137a769c1c9039a05dc74548f38a8a23ca768c541090a1562767c1a103951b3e36783d08dd314e4374473b8f1e12ec39d83d481ef03dc07d802c8a9b14e42a64ecd837a090c32b4ecb84260722764c3ff1d8f11ec211473d84261bfa39cc54104260cca395c53f032207c21b8c371070d1aee3cd873887a71aec1e9872b0e791b1639586c49d8b195c3ca87a98f5614f43d4866a8e031e4c3804ec38cce14f41b086410cd53b06298866703aa0d8c351c6a3096a12cc7084ebf89da199c1b186a29d7b18fc32b4ebb81ba00b2253c499094d3ae60b786b2870714fc1c146c78a7e0e1c39087230f561e6c363879903e212fc32b4eb7876a0f5274fc5371d3d1a2610e8e52801f003c3b186889d6b14c40e98cdd8a7e33722dcc53f0c7612fc2dc83129bf314fc1b28df89d6712640b584a88d571cac35547458f561d12758c0c908ae0492183c49b060d1e363c7878c9d5f) (ReplayFast.packedGroup 6 0x123c5f88c6d0b1e08fc36986d91cfa1c542f84a378a8615145ba8a4f06c228da5bac54306c60d7c5ba45fd828631a22f8c0b5046e0a7c2fd85750afa15fc63885f118862f5c00e825d05ca17f4630832915a52f5e1a884d509ae0994178831318c60b541bf8321005a01040238bd70366302a2f8c5430a8a169412b805500be043c5fe4165848a0aac24785f117f21b4c36e8e7d1cde1a2c60688f702ca1a0c62b416584de312c0b28c40981b23dc62d4bf984562fb6120867f047e00d4540c03d0b16163c6448be7181a31fc25683e88deb04bc08545f1891e29dc62f832b191e175c2c7823f0da639bc145448f848a123c1558c2f058230b42a1854502162fb45fc86f515020ddc2f8832b186930be15f82aa9853169412b4bed8a861514085877d17f12f4e54083768efb150c2a28a21160203cc46c475f84363d5237ac5230a8a1df41bc83410bfb15147e445f18a8615145078ac901e6232a247c245091e2fb22cbc05f0b46095a247c2a3185e30ec05a85430a8a123c2fe8c3d0c06165c61485a50be22fe4085810f0222015481e45f18a86150402f903d0222046408e8bd3186e179e1f584948b2f17f461e82a3185e1c345fc8c3b0c0609c45e9811911aa17f461e82a3185e30ec3018543209630dc2178afc891f0a8c6178c3b18721834826870d17f2413c61e85d50b42123c08882bb0dea1d7c2f8842f186e04fc142448f987230f42d08c2f1876175430688d50b0e18342a18541023a30dc618838505721be437b85970ec6170c2f383c50816123a827c5431dbd4136151827c8bfb150c2ee85ab0bf9412e0a18c10a09302ec2fd504783a614c40f550458eca410a540c523150130060858c00a087138c7cd4a8185a60d0a53bc5430bf11c362a18545017601b408742ff83320d9438682fe940f29dc5038a80835b07040d65041806a37b281fc0391bd940f615d8e7704ad40ee281821d0c71390607984611c8207ca81cc3b508b210ca802c45f08692eee27684eb177504ae020812b20090fa61f48595008a0eba81bc4a91c5e3a7a81ac4eb08b2152a819c161017200b2818c4eb059d40be25884bd0a962f7c0f8502d956e3b0c5644f4d83520db410a820a8863117c2f7902b0cd212cc25d854b1e9a10c2815c7b10f661d243b684310962152a814c5ef19ce190479c502789d611c40c6429b85360a7c05a82b0a04b362c6b1860d1b11408e3fd85c10fd9408609e81490849407e3c6876aa03b0f142e8501b8026008c0c25019802200740c24fbb89da11ac7dd456583f602e408242d1865a0d2c16887190e2e2eb47378ded0abb000c14842d18aca1574196834b0e322eb43808ded000a0b4280bc4e31db140563558770a02703240944a0786be281a808c0470315403e276854ca01b10d4805c50d0a954026297846b0a95040608181010059401e025900581620392801c0b501c9400611a823304fd3ffe0268051095d3ee60cc863f09da0d947dc8fa19f42153272ec7611bfd391e27684711cba391a7fec6cd0e921b2c29f80f3076a1d6428984329ff73cec3644ff98d92032429b8f3a9fef14642184f9786ca3e5c6fc4ff5851e099226dc4db034e111c7f9c40700590c1e27c830699f311bc0648cf89fe3011c02584ae81ef3f6c07b8e3f9fb6082c10481a71c7d0226049808900593fbe05881089fdb13bc2a64feb88be06327f4c66703193f9e1b581df067d3f960ef82089fc7132c26d83f29f333e647704fe19bfe0ec43744fdf877e03f42234fdd81420fba7edc1db0346081a399c73307253b4e0ed8ed29fb3068c6704fd7808203927eac3fb08693f4e3da866e9def17bc3374a23832606445114ef3834e3bca673c46707f60ed46734e6988ce0fec7348ef699db03246764d2f890634ba75cc53503263ae27e8c1d30e553f3e03b83ee9f9b0644708469f975a1a7a0d6c15f03593f2e0268e629f933f245068363155d3f261b08365141d25962768964993f064464f872a9f8f013c7404fc58cde1e0c2a5496589ce13d44b245ad8b5e16b426f4fc388ce1b5a5e1c96709de2f0a1a7c23f052e0d3a0c6c18d0a953f061ce84a69f7f0d9455c4fbd8c7a18fc5bc4fbb8caa0ec42a54fb98a22143c7084fb7857e0ac27dac2950b093ece0c981b89d0718fc7418ec29f6333a464b811f1a093ebe23b854e9f5b13b43c74fab81463ea60d08e369f3f3e7c1f64fa786ca29620c6c7a90ec9061e0c68015030d247e23680c90f1d096e0b7825a8eab16c4132475194ba19dc48f46c58322074c274816f0a6a1abc254874d0eaa0434362875103dd247e5328919130e247c5338ef982de14d477c4fa5811e00b27d1c0b505393e8678d87649f3f01147404f9d873214aa7cdc52d0a953e665ef8dfc9f2f383c3374f958b7e18527c9c5df01820a7239bc4cb09920da439b470d8e1a1c2c2dd8f918f5e1c72351c1d906c6199c3514f8f8c7a195204dc08f013600b27c6c5c90b9a16127a0c0f31e8210d279ac1ed04452a3e07981ee9243076479a491f9242247c2778a8e924313a427189208e671ccc36e4f8b805a3e260ee810104093e1e2e084f10c7a14f41fd83b50bde10c43a387491eee1ec428a86689bf3074c6fc4f8583a607c27c1c3c309bd0af60cc82bc9f031294746ce8d0ca13c863a387af1e413dde35d875907aa063c7bb4f7f8eb2)) (q (ReplayFast.packedGroup 6 0x4fc2a28a01185e186414c811101c604fc38681d3057a1d4417f85310a9e1d940868c3718ca2fd408a81f285ff186414c8111027e150c2a085450e3a2a2a15ecc2f07d618641c88521053204fc2a185230a82028c142827b0b9e094415e8a9515162a4c079863d0ef229fc3c3833f14e60b2417f42bd827e30bc1f586190722148405182850b9e135c2a8870d03a60a643d28c3705791e9661783eb0c3204fc1c885210146135c2a884c503961c340e982990a86148c76087870f4a0bac19f47a594fa29ec5c384e31c811e1e30c8299022204fc2a1854516ea29ec38ecc37021603cc5ff470d87d630bc30c83910a4204fc2a084d71326265c38e898d01460a142a885cf132226542968fb90f0e1c344c4471d8532150c09f8619131e03cc2a0899308c2265c8188765021a1d143bb87a50e3a12fc4c487790e1b2dd44c546198532038c1f58c2f071a04442a1854517d6305408a86188a431c3414c42bd8a862a3454b8a9108c203cc27685211f350a660718c2f057a30dc6168c65186a0a645fa42bd857a038c6178c2d17d6304414c8c148ea3150c2a08751117e2a2c22e8a86917f11842398a848ea3150c2a088c31182116445f452197be07ca26ac0f311790b46287851d19b9038e071813f0a8617e45318a6d14d217bc61340e381c60af61c683ea81c730bc1f58391027e30b42a185210a82135c26286350c661d4410d80e901c6072c0518041092a0ebc21140e387d630bc1c88c2d027e18d43a8821b09aa19d4062852309ae05ac02382eb01c60c4c19f80b5057a231461a8c7b18e6313c2c782d0918b151450388c5141228141b08a02918b15040e98b87146e231454a84611f592e1e1b2836314e128de2a18a37170d30e603b8128985f0fac1c78c2f183630de09f8545140229b47d3836316ea296a618c6270b0930be1c583ea985b0df41f54c29847208dc1a142ff8c820bfa611c5e10b09307e2718fa0983305041134c0d84da0c5a605cbf91bd9301609e822692db04dc08542bd8a8a262c4b68995132e262431e82bc98071a643764c0185a60de25fec6db0d3601f25fcc69b0db51a7e34f8dec97ef03cc5fb4bd78bae0a32247cbd7091d2fce35d8eb697e3064476640eb859603ac6f64bed8bde26925f4ca1115b203cc4664be786ba0d945584bd78a8a2f5c569835d141d2f5e2a2835506ae28825e9c36312dd2dd62918be4827f0fac09f8245018a3eda540c11300ae01f23bec64105791c362a085450222088a246c3c509191be674283488d1b306c1bf8c1885330a6434646f586ba0d6c1ab8a348d3f1a7c065461b8da61bf4166461982162fda2f8c5410cf5098e1318314891f151415dcac314220d8c571416580b630a20acc54506ed04fe0ac813f02ca123c01a867f0daa1bdc15d45e780b609621f5c541085d0aee2a082bb056e0df421742bb8a8615140888119021629dc602416582b20acc12281650555075e088810a82cb04fc0ac82b3091e091415882bb0daa1bdc0b28a7717d204f461341658a8615040b282b914ee2fa4647860d0c1e32342f38c8682cb0e042a2837d09aa135c1c28c7506ee0de419a8c77209e0c5209fc48f02b205940eb86190be21bd409f83ea857708ac120867f150208fa09fc111027e186c15d43eb82b2123c0b281d70c3217c41f586f597ce180c15c838517b50fae247815903ae0fac37a82b887d7150c2a086030c0e186c24a83eb19111bd60ac85410a8a0df41c28227183117c60eb85430a8a17c430d82bb022204640908c008c3718243018c808be300d433f86db0d363a4405a81d70be20f1430d86f5022204c415d807f0c06015c60146f58a861504249461b806a150c2a2840b01be108430d82bb00fe180c02a80570de9186e01a85430a82151408c861b044e088c1be81af0572020430180550deb041c601461b9846307c2c783928be3150c2a085f101be125230cc1590566091415545fd8bb20a322f8c5430a821232269c11101c9075e11586f9175a2fb20b2c15905660914158415989a613542a084d7098a05940ac81d705462fcc1c5842f8c5a19ea1a4c05f1851075e247815917f21b4c73781650a8615140eb8bf5189e29dc63e85f70dea2ffa0ebc38b0a8a2f4c1bc4159848a0aac0b28bf1091e0914632854502b20bc41a4837882b331b42c7823f0dba1a2c36986fd016a31942a1854503ae28344018a21142e056414d85fb0ba631c42f785e483af31b42c7823f0da61bf4632854503ae2b0442c815906ee0d261c68c1482b302d411b84d509ae0c9c19a8c61062a0bbc165825d008e056401641d798da163c11f86d30dfa31942a2834906fa0ddc193833518c20b34165861902bb186c0ae81d71c210d26636858f047e1b6425587151d1e318c19083230c7a0d2433381d91f990d262a083491d6a2b320b2c48f048a148c2a2835102ca0c9c1a0833f05a617c45f88c6d0b1e08fc36c84ab085e2b04506835d069510be2a18b7506ca2c0460a8c6305ee310c386904f17fa31c43be842f0bf92dd62a28a2106b60d2a2f8c2a30a8a17c45ba8a2106b630325bac36506b22dd22f8c545158228347db835d1561059612281650be20a8c5eb8ad318162f5c1ae8fb71585302e5eb8545141d2f5e2a28bd718160d5c606cfb71421302e5eb854514412f5e1b1835516eb3edc57145f182ca) (ReplayFast.packedGroup 6 0x428c7298bab1342074c64f816f0c6a2b9a5d5c35d15d90d561aa8baaa147193433d50a1821a31940f981d31215427e12e8c2ea13b08e411b833ca13701dc0b581c4a133091483d50978a062ffa84acc430059424e02381848e971d2c36881eea1231d8453f508981da4222847c24505820ac2846c4050889422e3a684a4a1130b040a65087829a0b0452e4bb1976211c422c8bbe97632ed422f8bb0874f0e9c212508585860e42841c063005942061bc8d5aa0ff07b41bc8d68a0fb03241ce879298830784620415d85960574166507b813a0b040e6828504f6067c3aa5079812e05ec0e24f6788423d9a1c1c35903320e0a83bc48906611d6e3ad81f2a0eb0ffc23e84269edb05fc198850314fa16647b681c4a0e70d644cd50719cba1b2a837c06d020941b67f880e4874b0e943d58ff11ffe014a7afc4511ebd41ae3b2905f1c2141a6266852a978711ec5e18ee8a0cf0c7c492506588f61562831c5030ab141860588156a0bf14442a64edd89123b72726ce4d114541662339058a0bb26640b78924a0b70d74556493d86360c7c49e50598a660e742e08e429f831d343a987770e863f043354edb8c923b6a82bc7ab0395390e2788e429c5b1d643b08e2ca0ab0684829c0a31c7130c63198c309e3b0edc23f84ff1e3a16641f64f8189ce3e02828c5bf0ca123be31e877718ca23bc337495da0962572721c4a50ea638cc72a87971c851a3e3478654a09f0d7449d504d8bbe102233ec0f10cf9412e1ce873aa07b13fc1db847f07dd38f61cb8e3ca02f0f243ac4f9f8f2a396a78ec47f076e13fc7cf8c769c3b1c8c1c34bf1863e13d431e835d1e392eae1ae8ad291df03b42f58e1c8eb723bc092473b9afa2eac6c046b797e21cec35b44b7896e1d6a800c4831fbd3fce24183309fbb3b9459f4fd584be0c527e6ce5d0e4530061a18c01068129ee086877714f5160e2bc85830c96315a2b9c5730af617427e5c5710af217427e1c5ad0ba103d613d80f5050926362bc83970afe0e644c6418189ce06027e0c51908293eee03181049e9f1ddc337405180a23d3a7d6c3ab075239cc022859505093c7632a8795021a1ddc78e872a9f4f02841414fa5816204127cdc16305c5337666e808f05093e467758a7c9edb0f943d583ac9ec3030414f4f5d846608dc154441b850a3e3479f4417882e143420d4f558eee3c2a79fc28504f616c47054f3d86c62c2278cc2451f6d3afe1f18ebe9e1f058c19f4f09887a14aa783c4c909960c4a71ac4cb09920c5461b8e349dbb120c20441a5861e0c5c0d282e280cf09f403382849d9b16640258e8086070c1418184de898b13142954ec7a05619ba07cc0f91eb93af614983409d1f2c3c1b18acc9cd31b2c7c84e4184a232025afc63d16bd38d612e802c99bb33741424de5849a0ac26acc5cb048a337679e80a499670d8c7864c8f87e63cfc1f84523876e148a232c465073a38d42a54c8d889211341db849699130afc1c8406780ce0992643c23305dd320627a81bd0cae01dc2df828298ff05ac54b4c7d8f56071a5afc1911d512a562e08f7694870d641aa8b5e8deb1bd454a8a4298f70044009810498ef13fc23f86de8f530d743d484b50d2131a6086877718d131d62878f6c98e719241de8e4a8f5318f41ae838707061c8428e87a898e33e34636c4ff08fe0edc1f683f5008a3e92634c35d14f73c2c28e872a86e30d5c1b88a7a98cb04343bb81f30a3a3c2a631c4f5063e195a5f8c4f517e131861fd83b517d5317e31f863d16d1316e122827a98af0e5c24e84de989f15cc2bd85d12001312e06a80db0059310e27e81771db9310616b8c3d833605a226ec4c909b930ee0cf807496832d0c2f78b40986f08e411a8314986b133c24f82e3062930be1dd8074952b0d5454a4c2d87ea0fbc3f9c5951d011fa628380a3038d1f9e3f887f3005919663f487e7005902160bf8f568107020c00080848ca7194c25986588daf119c2e086d6982b18f4608c5ef0cde39e47ea4bff83423d52405c2ef0c3a0b92404c809101600b25fac4811e112fae31e86670bde3cca5efc4ff08fe15621a9c35706a627325e1c4c70ab11d5e29e87770eae14547854b878906156426384cb088e14a41024a978a663f0254ac35306ae28ea549c5311f412a362728fc2951713d478746d789ca1b5a367c4e50d9d2a1e2969016950b25945e14a7f89ea3af226ac4f51e0d06b62cc84d480cb01940d6424186de3c62115c22b048128260ce8a0894fb13dc25742ed85da3f2a53dc66706ae3c2a539c5ef1fee19b251bc44b08920efc7f9455185a6092c2a84a09842233821eec06907ba0f0a503c1df0a8a14aa502c1df0409280e107819d039a23cc74544318cce10c21c0ccb306fe0e046ac49978c82409a4cac39507323b1a4c7c3990afe0e5c2bc8483131d264e1ca839709fe122c7ee4487890e1c724c8cde51b8e180c6f3498f8bea11124c6c5f50899262e42789898bde2162462c52f1f75230e296818c91830d8c33588bf897e07c23d2c3390a551e1e14d82aa8ea30d8c7b0471d872a0e5c04f850707dd1c3627d84ae8c33142424e83970c8a068426f45cb848a0afc1424551861e0974197833e8a4703e420384468a430ed429b84f3073a05bc25386cf0e9a1d1473444d5895a0eba17fc5c70b950af626a8a6285331ba43c18ec281c7)))) (q (q (ReplayFast.packedGroup 6 0x2d8e3a2810d01e607d40f984bd1dcd2d8618f894896770b440c884ed0c7a29ec8354b39831e072a291c4810a450f5e1ce83d6966f09141774b33848a29b258fc8d108ee2c1258ec49d1f392a5623b82ce94eb031461c49fd9e9e1d924fcc08b1d9d27be16c8c3c93d708e464349e3811a38e24f0c3ff0891277629684a493930ffc834844c92c730e40e549578a860c4248ec0f31e851b9607986e48eaf390417d473b80f637da372cf41097a10da358c3ff08f23dc2219c6cd021a1d243b2900b086512a61fd80f31e910e06366810d0e921d94806416985b205a20aec6b10e7605721aac5311c56411a173ce8d095105761c0815d0a7e0d5448e895709e20b9c5cb8b950a06156424c8b9b1732113c241863d17260ed42f78a951e410b9e1c086e50a06255c2ac844f09060b9c29b81d302ba258c62f84f1123a1d5c2e0809d13923e1c5ce8b611eae0e740cc836502d62a5c3a68fc1021a03140fb908914b927265d28ba112bf257c7ab47578dca0e042818559090605744b18c5f12ae13c448e8ba317522d9c5cf836503320ed43ab874d18fe3d5a4b1c381212e1b924afc3b502d61b3a4abc15d12ae1b924aec4d1033e385a48ec3550702057448e42e78702057417389e31f0e27724acc3bd09bd255e7298ad4923b13f431a8b391666394c1988b3f16762cc422784831f0e2cd21aac15d0a8e0d5454e491b8bde3ce471846e586aa1ac60ae8a9c86ab24741aa83810c6a05747ab816b15b63bd456b435586aa05743728add0702027c0e9815d09da14c42a687650ece0434207891b033207bc07686b11ead246e1c0809f0a0e3dcc48d491d82ba2b7248dc15d1561090e1218e648f2f05bc254438182ba2a741c0873b82ba29742b4c0df211d148600b802903050e060ae90a31ca60e044ac895f12ae119c2e089610a42256c241833112b9148631e84f10b82339c3a383c98ec219421c0c15d15ae05741aa90a31ca61e5c56a84f50322193429f838115be119c2e083c90c7a15cc48d85210ad2120c39d839d16c64244734456989ea2e745b0831d0ad1246e0c38b37166a05bc697452188ce394c169863315b2120c2ac8d810992132c7ea85d08793119c5d2839d0a421cec2418ba0870305747298ad503220e041e4839d08ce170439d8521090624723cbc15d0f2e18d459947978f2e428c31a815d0662120c59a853f02ba064427a8b3b12362cfa48ecba11dca2dfa48dc63d0ae51e5e8518e530dcb057456a46c79cba39a2358c16b208e0314843457388ce339c2f783fb076a1d1c79985150eb10f265d48ee517090e065d28ee517010d9e2b98e2686ab05744cf42e793c205761b386b102ba0b9c1e483550d8e2c8c851903b0a062c742ac84671f0e120c58f43558c7e0c6c7a342f9809a062a173c15d013a1ac41b3864d05f20f242e082e705820d5452c42e7878a07b41c083791eae02740d08bff09920b9a1e4c3670d62057404e82f90d8e0f241608a74879307b41e446c782ba19341aacbff0a0619ea173c2e704be18cc2e88eeb1ad90be6278853f033218fc18d8e051946305c71686ca82bb0be418f892506ce1ac417c835506360c7c82781ed0d8e0d1c1c2879702ba246c160908082bb18f42e083c50c9a0b4c319815d058224620aecd5f1aae17440ae859f04be159c6a486e504a91e5e0f6891d05820ddc6ad46c785f20c7c49d4355863e24da17cc36706aa249417c8aac86ab1ac41b384f103a6428c1aa89c90b821b1c15989eb127618f45a08e5b0f2a1e5c3ce810d0eee42843a08e5503e219bc07684bd0bde182430183d500ee05540a684890906031463a896293d7074c27882f9193e05bc31a8b08939327244a282f916a927261aa893703a613c417c8c9f02de18d45e443559392170482d835d06b22b041a88d6d070209bc710835493930d7458949c386b242924e0c58f047d26de18f89268d630d9c3588ec5136e428c81d850317fe1564227848313920c6c4e689c11f0e270a4e4c6b10a062ffc839907e936f13c44fc89fd2076140c31e835d13d62ffc2ac89c9090606644f783b50eae1d344db86351eae31fc4f94fd381be05320d6c04f035931a612e80748d633f4c47d8367135e0be60c884f10a7e18f41ae8c69110e1e5435885170a3a0be432b4f9f8c7a31a47cf4f7d88e23df280bc471059d090e1218e5a9fa70c7c47d4f7f898e111a1e4c37907010b9e14182e704f50be617c8f0b07923dfa47fcfb911fd3df63b290309ef7151c33d4f479c0a3df472d4eeb870a357a762c54721452eae77584ae96db0ed481887650e8a3d1a5b5c34715a52d6e31e8b410cae143c7bd4b418c7a3b1258dc0df20e9221e18f819109e214fc31e8c6906ba38443ca86b10e56145432b82f9202e1b2a1b3cbab2146140c729855909062ffc8558367168e18f41ae8b1b1c0a1b445a08fd286cf2eac85185031ca61564241809d17fe42ac1b381d30a8241e462081cd031e13440cf88870c7a0d740f886d10f6a19bc83f831b16da17bc5b548879112221c5b7832f005a0c6c1c1852b1be60acc853436783da0dd40e68367031e2d6c7728b6ea157428c72989a09eab1e542878f54988305d462050a9829a055c240810ea14f02f40a650a586ba2b021d2c50702fa0e927d4c09f1f51290e1ae8a429757428c729892d2146394c54f831f09ea) (q (ReplayFast.packedGroup 6 0xc3a2d2c56304b1001e2d285d9000d08b673e8e6f11e2158411648bd8c7a19ba40ec0a31c6d1d3e0cd817517c51b5e08981b68707074c1c140b3816603921a2c239046e0d12209c49f05c50f4620985ff07a11a7e05e81088c7333bc0898ca087bf163c34f42bd87be01a41e14243958628441af8ab0843f066c4ae40e984023c22029ca670c722464121821d0426087c4c386d7057a155c52e88bd103e20743398a6d14d629a416382b514ae0d1c31a8a5b188218cc3a780ed00a603a470d8e1f0b6a297c2e883e788ea17046e340e9930e22f453080e919f1014e80a83e7146e03a47d68097049605ec029474f917a0d1c52d863d1402074c0f98c650da21a943da8e090cde29842f583ff1dd2385c26681e312ad0af6121855714ba280445e8a6302160af453482c7056a118c68d46d794ba28041ae8a6c8c73299c5368a570ce629ac12186391402086452e831f042e22f436b8a5906b639743918c87070d1b5e31c8a010486086452e8987068e090452d46398ce629ac5368bf10cee29722b9c36f0e9d090e534867314d615cc48c8677048629b22b9c5730ce629aa2b9c5730c7222f22b9d03b0ae518e631c8a5914d219dc52e8a6d06b60c6c36b8c6114bd32ee0768b928daf0ad47328a6509ce170434846398ce629ac281867714ba32ec31c86d6997719cc53585730ce629ac33b8a5d0daf3eac52f837d0342140c0e4816b039a01dc45e8a69058e0ad47328a650dae32ec530505b8a0608745ff504f81fe3d3275ecb5f159907760ee82049bdf058c6f7836905c525b6016832f1d7903ae0ff896c81cf039c37682910006002c07540e7975a1c040734e85806a179c7428deca07f163c81f504b833a084c50244bb8e8a1ddc71884bb0cd1411e31e83b0a06f11ac2a74cdd805a16fc66e503389923c8279ccf39041540c60c581caa05f3c0c2c2501588f62782806ce2b0ec902360cf808d1c6d3d56276863d0b820ec47aa8650a017134426181ca8f571eac5d54ffd81b203840164c23893a127c2928c229f8316541d74f9f87c60ea27cec329065a35427c3c5d705211be637c8dec9de33bc41bc45e38c06178a7a1c2f51e85001e12b8007051937766ee85571af5399e2798e669f07141c71e802d011a0fba7bbc04f08493dae09a8c8f83b60812254c745021a074c2544c1188aa3042280c501191e125a7b4c2eb1bdd14062828501092d3d86202844c9e93007401181089237115448d4c1588aa30526ecc16103c90216042821b013e141c61c8e37038a066c6ec80db2132062a6ecc21b013e0b0c0428e37033e066c6ec81c50a0e30e484c90a90026062a4f4c52d0a5e14c44f44085813e0b0c0428c43846608d413d40858436310c04288229887086c04f8c431e92312c0cf8e949e9f14c4823840f0ece153a7a4c09f04360b0c0ab8481029a126c1d28e37038a376426b819f021e40cc05e852a9ca7085c7294d5b9ab63d1e80a81249e8739f437e85e70ac608c27a0c63d0c7e2c8a1d8c4ed0b8215241d886509e731424790c1cd0392018c02190329e3f128424d818a98fb13f40be8c7c85bf187416f4eeb833a23cc102815503b63a2a773c01302113ab625a84bd07a93a3627984bd03620f52121d0a314ba0c7c6308a5f1f3e2804121898698c329747298bdf18c1090e31e834714b61bfc52c835b04863994532424383260c7c12d824314ce397452f87231ca60e1c15a88bc98c322f416382b518c1399631a8a569c830da42a84e3994ce31fe52c8a6b18fe2802716c4ed059d38ae3a287770869385e2228449077e0412066c0a9019937de1478f829bb7190417e4dd9833a084471b4a6f88f229ba6adc52f08da153a63bc16103052e4e109819d1de2355a5c3c0a318ed1d2e1be815c886b10dc21a84bb1e3d144607f8b868873118425887650a222e4a0fac1f503e612f425f851b0a3a10e473c867088330fec22b80f30a6e03240e981ef0e961b2436687410d4e10626abc19d0426082a6a4c0310b0e10441e683929a5f0cd42fd4cbb8a06156423d8c6194da32ec534457394d229b45308e5314be119c2e08d49123215cc53184831a5d15ce27884670c7a14f463083b50ae6296c48d818f03220d447018a009a93394c52f8503174a15642418a629a5f297c530833120962992673cead03b6280a65dca630bf217bc6b14c9f9d82296a643c2b514d131fe7dc8a6c987b05bc64f4c3984362ffa61bc5310f091e6e0e6826d0721026610881a11c6e02643cd4c178a62153225cc35d09711b960d08645186d12e63bb810d097112c63a2810d0dc90e0636683810e9212c421b4b938a9e0b3c2868b929487007c01281048deb290c37a4b87842e2e1a4f7c1e113dd277627189dc952f139454b45df8bbe3d825d4c4f11eed2e9622a8f868aa308cc2a84ba38a6a40da5cec45d1ff9136e0d184da8ea313c47b546af89d21aba219c36303b203cc2308751205e10ca5cdc4010bc119f6077867c918307643bb810d0cce23025ccc35d0bde22fa5cbcddd1bb617fc6ec4b95817641ba5c9c4b50e951446288854e8e9703cc3a58434970b05ac35c44b983e607d428e84b896c711842a78b630ec922fe08687770cda19bc28e88be85ff0bfc1424b81997606da5bfc66f097629ca168c4ef03220d943208fa105a214447084b679ed21eca007c58d001d) (ReplayFast.packedGroup 6 0x1e8e31a8aaa831b19dc1b5836d031a2c2c55e8acf160a1e8c33a8b108f4714b43c28b12831b19dc0c68b0f161214b433a8677161e2c541b68ac10c7e0dac56988470f46067440e878387622bb20c6c18d0f0613841b5836d1682233c4124b4188ee19d446b48cf96823b0c4674b418f661db48218675160d233e33a8ad08f07063433b86751619063633b836b06da2d04467818d15762b34385c31d1d050636270836b06a2063456588d11e1a1e0c6fa418d8c7a1934270836d06a214b46278667031a11dc3854c4f86d60db45578193063a096c4ce48cf8cee2d041b58351119e2b34494819d103a3d545624b4189da139c58148cf86a23c343d9876d0cee13844678b03152a2342467c3510cce18f433b84e11682234c451852d204e067440e88ce96830d4478687b30eda19dc5a09043189e14d44d44b4188ee11d449a8b4115d1313e1a88f0d0f661db43d787610c7a19dc2a58935033a207457485c10ca12d060ce881c822b04546484afd831600447734afb8e861052578c16b123d280e0bf8e989187199c7858783201d1e8e49387a31275211e56089af1fc22c523d1c8fb186e24e2385c8c9115230dc46b44e18f46138433b8b0e89c31e8c1b5902d0cea199c27087a306da0d4433b8abb161a064c3208ec3063a13d43d78b410ec21c2c2df8ddb04a22c2c72d8fa715d113863d184e10cee24d241ac29915351e8e1b586750f46138441a87a309c2211c49d8fe1135d211e27687a30c7e085416284e106d60d4442388fb133a26ac0c9831d0cce3b0c5a087af0b7e170438589a11fee0bf2423c4ed0c7e14c47f08929126e199c813818d125a113c22f80a11eb624c241ac93915a22c5414c89ac8f470db43d188258cea2afa3d1c4e106da249c560836b155e199c1a88f0b0f661db4374899a89c30dac1b683510f4631945018cef104a13845578ac1157e209c333863d09ce339c28188c3157513864128cef18ca280c0ce82150f4623cc1b5836d06a220d429684e3108e19047a3882b09c20b1462780fb1dd5211e1a8836b033a08546328e95140620d43d1852d09c6211c7ab816b1dea2bdc2b49098908f2bb47a38ac4906b067410a8e9515fa2c3c574864118ca1e8c572853515fa08545788f56904b280c0ce82151d2a1e8c1b5836d06a2215c4128829106a1f84320866709ca14d40c68afb108d33be501819d042a3a543d1836b06da0d446778857104a20a441a87e10c82199c2728535031a33bc33c884699df08540ce8c6514063a543d1836b06da0d4467788271056216441b87e50c82199c2728535031a19dc4254c65842a41cc1b58c65153540b633b8acc98cb0db454c8aab18ca2bf45534c658f46266429a878515591e8e6328215033a23cc1b5836d06a2280c3d184eb205a2ae45848acb0c82199c0c68531134d40b60ce84fd0ebd1e8e74a8835106e1e8c5734c65842a06744798afd108e212c3d18b0295fb067457dc5030ebd2bc6425884719de2c34272816b161617041734ae58cee26a2501c19d042a3a54501867715ca31945748afb08a22bc406f805295cb280c0ce82151d2a2bf4572845f15d52bf6238845915f9280e227819d042a03fc102852903b6111c22484c7072e0ef450185810be931962278215071602740ab44e1842a13840ce8e9511e6113c1b5836d06a206342a586670eca20ac4148ac50eee31943d1866f038a2b2c56785ef02d63bd4816847d158d13860ce8e9509c213ac0e68835106e319214ec33f053a15f4170475584f61d5414250998cea0b140ce809d1d2a3d5c1768f3e989f027474a8f5720f2313c0ba802d0af2425e1328e58a0ff0b141c85073833a41fa7fbc2511f4d3f3622f85ef1ed529862e08b40837b29840de4eaf856a0d6c25b8eae9cab0c741ad8fcd070d38f61fa83f1074638f23cfc3b508b617bc7fb8f16847b01ec2e084751cb61e743cf8e55047a41ca848ca7b0f2a318a5bfc5290845191e32382db06251cc6366873087070c6c1c1479b8f3638820fac46303e912de3bb87450bde118c5bf41f586ba07d221acbeb096e1eb20fac5ef086a03cc0fa4b9d8322106228bcb9d0eb2145c5474a6983a629a474f4f3181da1d6a6f8c4f31be1399e079845d076a06447988e6699d303246744e639ffe398a797c4f300f63cba6fbc54700a530f618f8c3c80e701cc6fb4eb986323ae27b4c61d1ed1423e2bb864905c60c4a795c0431e553e9e1628fa683df07bc3b284b50a95422602783aa987b074c2748c3ca10f080405c90819c2e042a7a1c32705c9056e0ad8f42814b0f14052507f813a385235bc19109ea0c7c2e0847500f61adc73348f58522163c47a8e5ea0eb08740ae50739d5a399a835d07900593e2e0ce9079103a07340e48491011605d47c55069842e1bfa366c35d117d10d636887b50d9a1d2407985ef08694056036810886e30c7c1b84e659cca2a5a806c229044e067478a50079de6137a7d6c2c5013a053221bc3b508ba10da7b5d00d20853d1e3208fe89e1305bc2534ed586ba3ad2732c74d0e8a3d7a71bc2c31c3b08541c8433b867614aa3cbc5350f2d346e29a816f03d533e60ce820f140933be2848ce6990f025c0e54c65833a083c4798f6b1d1531867a3854e94d312a435e4a678bb61022530c6b51c39297e2828ed494b71084803495d888217e2478c239046a))) (q (q (ReplayFast.packedGroup 6 0x1c3632683c508b617047e58de688670e0476281ee870319dc425857f0af20e042f9848703de20fc27684330fa6086c44182cf0eca04343a2870d0f9a262c21c470d9106213c48e87bc886713b40d7819108662fdc62b870d182e1d943b487450eee1d843ac889f10be22242e0873714fe21aa3accfb90eb21e7c434873710b91d66431873710b51c363268fcb0a76408c3fd87ff0fda17bc31e83b50926322c3ac44338fca06bc2768c170ece38cc2194573904e3ee442c44bb88b611743e54135826a3d2a249c7470f5e1e7a229d00d1fc910c63b2854a87a3150458e425b83a607ca0f7c8550ce6212c42c838110aa07bc12d83d1107620fc229852f07f612ec249864108623b1a249c493104d12ee24983510ae6209c1ad84ba8ae7114c2978fe506661f4c07684ef0a961d942188e2a8977085441944938ae6208a1e8c1ef10762154427883f100619d4229852f0a9e1d944198b9910b1096e0f7885504b60f42230c52f07f640ac25d86690eca12cc2a543d1907e1ef42308547072a0e5c24986750e1a03cc4088817101a224c15a83d12086206c407876b0bde14141f6878d1f291c3633a8547092600840138107107e1ef4230857f0af21f3c2f98d290bde206c38688908f9f151c40b888b0e1b089c5b64659931634a212dc8550cea20cc42a81ef070220fc3de84610a8e00642bf80270af218ac4f480e504b6124c2f986590a9e1d94386888b10ca0d6c25b470d88c21f94064898b1a05196600c802701ca1184448889f0ffe03244c48d0284b7151437f8619045107be42a825b03de1ef21acc18506b107be41f84870cb21ffc5b181ee8cb3121c41f84310871121e4018ce7070110c62f7884e84b7096c1c0c4311055096e12d83810cb2142461c84868cb30684284839507322a0c81081ca890f096c1c08619003200ac1f584598c56062a1c0c83f0a8e1fdc3f283810ece38cc317843390861f4c271879686b317bc69984330fa5096e00c802b004e008412d83590ffe19642a387f7183e1f9a1acc25b107e11640e9886b19de3e641ac867510fd11662a387f708b22af433a85ef0c562184398886688b3074c1b28a931e360b447cc84eb0eca3a64243886e84b7339c41f80190056009c010881b1012096c33a880c84b7151c3fb835b04b6121c40783b508b240d43b287450eee29cc40b425b8fbe1f3c31781930632096c409462f872a0064015862f0e1912c61bf825a87031ba474c41ef8a62074c23080f3070212c40f744318862342c42a4ee78eda4022685c7e51a1614c441f84ed109e117c2a587650eee359442c4e958a0e0e541cb80a307dd35963338f269a17342c4254d3d8aae34f2685c6770cf106c60d8875898af13e45fbc395003200ac3e184ae96db115c7bc4b639312227a543c98b1a19225615a83869107118422f87ca90e7083c40ac19d1d291fae44e849515ed1f560798d2687a3117c82187690d761d9c3a0852d09d60ed41fd839d07a22db23e4c395003200ac53e87c38c6a060a3dccd891a1617bc07987cc8cf3315c41944fb842e41da24ac3950732121421144318cea10c2219c16f108510c6441843118ae1f542778495107e118433c862b10e614b482184330eca20343bb8ec310c23244282886d09f61faa232c4e308c91ed67ce8d648cf318b442f44958cea125462b887e89f7116431587b8892b10c433c8c57107e199c24a88770faa13bc3da880d09f6218432083610fee3fac43d44fb8a8a21dc0d48c9109f6141443684590fd61ee6439816f150d1ed62188c57092a1f5433c87b510ed125644a8883102a1f242188679107e00642bf802b0af217cc5b187c30f721edc3e581a91922151422f85ef09f614144688185092a05bc69e4b639006209c2a281a91e9a213c27d80ed08be17bc7b58842912b1f244418679107e199c277864106c21fdc7f582990ff520563e4867910961ed61b181d90e56043436887650f6a20fc6ed8dfd11291f2621887d28ce31ddc25f8670886310c477587c9031a3b9a3e4c6790fee2fdc218883f102a2fdc797867908621fdc41f8b630f921edc76087cc96c73d1436887b51d862d8c44e4815902a1ee440d846116cd3cbe1af836110353bae62b883f0cf22fdc21887c510fe21dc23087f716cf2d9c7614bf78862142433c8c57107e009c01086750f8a218430c8c91101a041c1138bf69dcf009c0108211033a04241054e839eb23e12449c62b1025220e33c884a8fef3a0c3fb8535112521be3158882886319e441f8c570cea21dc31588730a5a3b9c436848710de21ec1fd843110fd3b9e43b862b10e614b477587771e5e3b9c4064f2f8a1232444308ec310fd3bae43b8459208a21ca773c6a310fd33a60798ce88cf3315c33c88329d63083c8394e998a9e117c3ec4e838a6214b43f348958c5622526edc6670bde19b2677c62b1131224e31588928fcf00640158027004218ac3f34c57868e1f92317c62f030513ee27d864518ad339e2a281df1639324632285450352315a632c1d31ff23e12627c0f30d4a3ac2467c1911e5d2096322867a89c307fc7dd418d871a19dc1b5836d104a06345858abd159e2c4c61b89aa831b063433b882509c20dac1a88635154e233c54d4b41903a2b12467c999118e14c427684770a961d943bb8f0d1559211e3338f0b1cba1eba412c18d0cea) (ReplayFast.packedGroup 6 0xe2409b82c7000a0abc27082808523150c26684430a550a2e00e80230209002e14482ae800b0e2409b827901d607fc11082270a0600140e584d100d6159408280bd0cf100163438389026e07fc63d80eb000a02ec05c80bd0cf2300478f4005871204dc0ff8221037e1a1c113850304de03ac3de817f000a133c71d8378800b07fc09b810500de1a1c1c48221044e140c0d780eb0a86137c2d68645020a01bc02a8021003e0c9c13a8279058e09bc63d85430d46187c1bc86330c4e0bc438e85d10b0a1e941e28c2d0ba6102c14580050c36002c0738d931b1a1764370825881cf00d433f8bf90101002e6db8d911b56163c742400581ce157400282cb00161bb4148800301021a5434b8e7d0daa179c33f8d8e80171b8c34c85e7010200d46c74005800a002c0408c030521157638285670d361bbc2ae808081cf1c043838cb5197a039c12c855f0dc239ac16647078bb21b8412c8cad0b1e039a380cccf197232bc2c785e904b21b8c3bf428b8ab6158c145861b0e02333c65785e9176608fa380c0e7059a32d438386f38d1617a230dccb7198a32fc2ec86e104a50a2e2b1855b05161d8c6c68dab0c3608fa145c28b0ac6156c37686f3175a1c043459041059a1f123b1c2530dc21b543b190410bd2364a3e2c5e91b351ef6082806f003a09e463d854303163c7c72585ad0c8a382c342903c8e3b008400f84050b261612351c543087a11ec3d280e51cad1a1e1c48e448cf3150c29545d99cd61d8c166855f0bd10a362ec828c8c8b19141bc428d82ca1a1c14645718cbe19ea00cc0190ae219dc419457180321f1c01080270f9604143f28ce70cf10066427802b073215fc1cb8579109600642b888330bea1f2c42c844501da03fc2408803106e12e47be4679868e20aa2b8c019109600ac1cc8571100619e42408bf50e3a03b43e984ef03223bf43f246798ae2200c00c85790afe212c0158399072e20dc27585f50f962164222813b027211f441d852f1f421a8c413882b0c5f0da41c845718032019e01580ff0f95006633c8395031a15e42b8857f109e019c41b802710b2207c31788550ba2170400c8211141235dc14f882b0656355200cc0190f8a208a317c84b106e1cac3f287671c661d943bb87bd0fa618bc3cb88428f7b00ac2a186191412209c761882a8eeb08441c84395804e00841ca4067804e00840338395820a1f2a033c84f0f7a212c23b839500ce03b43e543958a9e14c43f240678eea207c1598579072a215428285cf1922019c1228822872b1d9c71983950a0e13e43e988430f2e1f921cac84b09da1f9c41d87710d561da43b0884f0f7a11dc1ca83970fca0324091807707e616fc42c863d0ca11f9e2bc857f005617d4358477590961ef4427847700560e541cb87e710aa14143e580ed0fca1fdc3ba8c610ee20324355883b024e11e47e747e79096213c3de84771c5a1dc435587e5005615fc2bc85f50f961ac40768e07107519e633c882b0732127401380210f96281c08247758a9e212a37ac32306960bc47a14131816204c422090148d07161c2d086830eea170a121c6f504850f7e01c83de87af119c1eb47df89da2d6a21cc03f08711f6e0188a808fb3138c77c44e1817613823ebc21b1f591f562748f088f9f163c72f44658a5e11923acc4a10eb11f360988a5a8f2f13a43cb470d83561c323e5c98d00551f1e4c7802a81830304826441b932a00aa17fc2ff08351cee278873a8f8b0afc6ac47b991e239d23dbcbff20f50f5e27383d68f03118c48e42e789ce0b9a3bdc54313911d662688c348e670634495472b89d6405a386c08f213d10de3348e79086d19662988e828ae711b46ad44bb929205bc4dd449583660202243ce910f0217a221cc5910e6608aa219c373031a0dea1e8c77b0efe39bc5d68bd7000637b2103c5450a5613441034381846e004c01380bb1c7d0d662c790408573409415c86030c0e361a15ccd610bfe357a0f7c2b91cee09520aecd791af618046ba40c78a6a031c0b881ea820f086c83f402b909e20fc0f784870702041c2bf85790be61f9442c884b0bde006401584ed182e10e43b287450eee1e7c2b987bd106e3ea462b8358820f0e042bf85790be60f44219848703da07bc41f8027004219dc43f85ef02ba041c3e280f31a1910ce33b887a87a3121c0f7883f07a20df43fd87ff02ba07d43db43d18afe15e42f9848703da07bc41f802700420f443a581070f9603cc54343d1890e0df42bf85790be6151c0f681ef107e0064013802102ba041c1e8849501ca10cc3e68ce90fd510ce0fa87bc87a30df40ae864d1f961ee42e0888903ea1f1a1c0c7cf08660e0424381ed03de20fc2bf80270af200842f9870d1136227c1e881d10aae1d6444288870fb2087408384bb0f9603cc32c470d8afe15e42f987cf08660e0424381ef107e1c342f7889d0aae20fc0f78487070210cc3e7857f0af217cc38685ef113a1ffc0f6864d003200ac3ac8fcb1112116c2e0872b20ea1f243ed8185113205bc69d472b890e07b441f80270042041c3ea87cc8e1b07b4395889d0aae1c343ac88888e5718f41ae81f51dee1ecc2dd863d03da193433d855707a21c340e881f10e5612f448d87590fae1f1c81d88808f9f10cc1c0848703da07bc41f857f0af221ec43b887f0be617bc2ab870d10da1d664c98e950441)) (q (ReplayFast.packedGroup 6 0xc46228c49070a00046158c59006609dc62a860d0b4607ba019c001185601240188c4518920e1424d84a117aa00cc0c48c0903662502019c49b0942134426190308013127c25084cf09a20b8c6238009189a0ca4624831305e62c5a004c49f09420b8c03e800917de000461584cf09a20c54019826917a9002662380011856133c268807f062a09ac004407d893e12841718c4700fa2fbc6248031188a0e1403f8001185600241358c3f05ea2c64066c38d182500265ea8031188a00046158c5918aa18340048b430936133426183f307ea1084028407f806231140008c2b18b209dc62a860d18920e141348c3f0b460bd40f7407d893e12841718c47000230ac0198bd504d230fc62482f509c230240f389b0806701dc0008c2b09a2130c62480331812072c0f381b311f900ce24d84a105f100c60008c2b093e12840668bd500660a9c5f78267057e0b041228c3f189200c41718759188e01f417a85a511b500c60668bd5000230ac1338c3f00b609d462a8033048a0a9c5f7803118b2149c24f849b09420d041a185a505c20bc477186e10dce1cb434d8d4900fe31441e28e70806703345ea800118560bb4604803304ce09d461f8c4918aa016c2d180eb18a20f3424a86951cfa096417882f50e06311a075c05b000230ac1768c090066126c738824f078a0ba424a80eb188d033600082731855002624d8008800331240008c3f019a31141c2813705961b6436a87150dee0adc622823b04622fea11dc11904e22f52118cc45070a01b42d8826504e20bc45ea8321023e06bc0d9825b17dd04de0668c45070a31542c5823f0daa1bdc2d38c58819b033412a8001187e08c462e826d17aa00d42db823b0a4a126c266813706fe304c62680b9088e17d40a582c70aae174c13782af0cf6316433f858f0dba1a2c2f4840b1d9a140209bc001187e08c462e826d17aa00d411d8c590cfe297436c86db055e1c54255869b04de315409b860b18a604c45fd8057059a17042cd80e6859b0d2c193849f09420c8c37a82f106e601f209bc001187e09b45ea80350cfe1b74345858f026e15842f24255846217e462e4231800230fc136826f18aa168409b85ff18b104de5ea80350b521b7438f858b0476126c26884c30b860f141e68c511ec606b40258c0903960abc0d98922819b0e3c609407d989a0dfc26784d1188e0c4c19482f316b100fe027818480130f141e683cf18a23d9c6294001859a000401f80090172304a004c0cd17de002417a8c47047200fc24e8251047609ea01fcc130596002417a8c47093e0bc425082e5064e1b64255803f1d2e311201fc03f18b2131413c8c54807f0b2c1f48c51007e2fec02f8001019a2fbc36d869b04a208ec5ea807d023604646298c13188a0e241a7828080fb04dc2af807c801303345f782cb0da61bf473e800917aa016c129400984aa094c2b1800900be08c45fd8c47047212721a7c5570ae1033611d80cd0796311c062855b1812079c609834f06fa0e146228147055e0b1a2adc49b0942010c175818a87970944293849b0942133c26882c905ea0c541a183cb1812010c0c281c3182513860218f1e879712840b581e7101626c2066c2cb07d2314401f86db0d361a84000825117aa016c2d2807f18262f541e58c530b4a00fc11d849b04f6052c05c88d117f60e7406643e98dba1c7c36d869b0002126c25084e117de00e42ec83e90bce2f521f4c49b07d231542d1861b18a6156c1e285c30c1631622adc5250936156a30dc49b07ca3d8a2f3c05b0b4a04dc03e8c09035e06122d2c1130b4917660008045009e2f54604805b036604dc3ed85a5823e2fec60980b91889156e21383aa89c31b7438f86db0d36126c025855b18a6138462a83e91f822f541e2803500b602042cdc4950abf06bc12dc25b1811156e24d84211d99138624d8c590096168c30585c308870f147b142cb859a0b2a000c001059b163c62c400180021b8436a82cb9bda00bc01a803d17aa30242218c128003313417b849b05961bf436980011dc6096462a855b1bda00fc01a8c5107d22f52000c49b0002016c6f685a917aa164462a83e918a10b2e62682f7099e134412883170a4e127c250834105ca311c19482cb059a00242d244c5871e0944293849f0942133c26884c501720d0418b8c4d05ca0dfc17b8c4706522d62262c58f047e1b4c73e8bfb098a017c6048ee305e20bd47b48c46893b010424e84a10162420a262c03d0cfe1b4c73e858f0a4a127c25084cd17f6017c37c8ee318ba0bc417a8c4705c217e42238557085d110e24d84a10386061212dc49b0942424a0adc4c3098904de01a81b317fa37b2075c15b0d2902e605c849b03fe0e241bc813701d6001411082270aae1384281825b07fe255c2118565035a27e212dc1ff07120de409b8221000a03ac113855709c231ec7c881c31c4e05fc0b581a118e6126c281855f0a860d4407686250c62161420285d90bce14ac2f5863b03a22664556866f0f5a1ecc20785bb04b628ac74f88ba817307fc1c4837906ee04dc11382210a0600143398df70c3602c405d80b90886166c1a1461b851631ec7dd906f1d9e0a04122818a8bcf137c295806f0ac9176622290870521159e2b5856d0be9157e0108027020915762728e8888870e2409b82c703fe0abc5ca844289c3141c05186de8887) (ReplayFast.packedGroup 6 0x6457380a10aa20a1214cc533161109ae294833e83df19d456589a712662c0c14c8b0709662bbc0f78a6504d6156c4688b0503aa247c06486e90ee21aac3b487610eca1ddc2358b090cce18f433488c50ca215760d986070251156e10a82c30a2909ae1358eb51431152e07687d686270da4189451586da0e42289cbf3092510de2f78436899306341c844b38cee102c0238b0284d73cf450c4047808e269a12dc4ed0a25076e4608765152a12d42598ea881bb14c47d74047808e157457780470ab619d42b0819d0422037446880991132225c0ed836d177a3f6c1058f2109920c5c5a7806d0a29076e5e58bc90a623ef440e83b1177102660ed8b07160a14c41b688f1003202648238ae683b714c40ed87851571076e5bb8565178d0376108819d11e603740ed809d09862d3c13581750ac603ec3eb80df15210376108836d01ba3d3409d839083b708440ce85310ada13b42b887b30eda152c22781db10e62ec20edc8f307fe03fc7ef87cb040a111c4f081db04b616d42fa8581005915c67618ab88adb199c108853116ee2f1c1b08641204e20545db40dd84360db45de834f0a520bb406e8f768ac3158450c456588ee2d9a2b1c899112e00b22b0cec11611157e03b8fd28ab7011c2ae855b008e2bbc4998b0516121ba43338ec10eca1da450c87770ec21aec33a8b071e2e3c9c2f58af9209e1ac44688b1f0e762b9a2adc55b008d0a6614c8ab88abb0d1c56d455b957224cc14cc2991611011e02389a68a3b083c37f4047808e2b2a28ac19d061241aa226c0e11bc908261ad8ab8808f011c10442f995722c1c7dc8b08840f18b4552404795de011c5048a190cea081c1b481a1154a0b4c39b8e211d4200cc17c8b75051e086c468836905a60cf45f282890a5214542268b09160e2c143568765021a1d143c08af88a2b01b42b242078cea2c245048a19157214c43208fa11f723e5c2758bc70bd617bc5db86b11781011e4d38acb040e011c7bd4207840e24cc02384290c5a2d3c56d8ed51431135622f8e2a808f24cc1038aef008e2b2c214c2411549011e5658b090dd21d940868369213a14c45828aa505a619d45f2852908523bfc0768019160e411c573870d1c820cbc17783a3008d10a61b48be50a520b4c187909d1026390412e82ef065e013c023c0470851035e06b8eba85f710841584207840e08261048aa484a33f8458342098a8e10ba103cacb0a3a081c4b48b7913ee3f8428a420795de339c2a3867503de24cc10389a715721ba43b486b50ec21d94384836b03be0cfc164867503261904583831d05f609441c78c80840f0dac0ef8341068a3384104820707023bcc07683f907fe13544f989f513da17bc22f855b1c561d243b287b10a96143c79344d581da1ba43b2874509aa2af42ad8b7289ab1ba43b2874501da135457c855b8bde401226ac6e90ed21ad43b087650e8a2f1c5df84d514fe40e403b85bf176a0e8c7f1451d961219d428e855b0a6715742998a388abb0b4450c455b93ea27147dc897c8a3b14744b345339f7e3ad228ec94d1f72244a28ac6751795144e54a87271129140628a850080e701cc147864a8a03144c799443586c6376a1fdcd6507f610d20e3c503042606740e3429180de133429582910d3d13860158543163913164dc8b4516a228c427586588987086c7ab449f898e13242de4495872e0e64222802a890f0b5c74944258a661572209c5910df10fa600b8029030a27aa1ebce8f14350f3e3cb869d1fa10f2e24d852a869f23c4827802b01ed0c8e27e8e62817f02fc10243138e6e0be60d0879a85e71ed47ce832b1a9d0bb610d809103890ba60cf89e285c308440ce8f391c010b367a48afc85972e9450b426b80220b14125875484b714a406e847d01fe1094022814e84b308540c6907e84ab0df433d424f839607140ce8226847f05ac59c423ba1360f5a118c5c108ea1852090c58d090e04820fbc19d140a281c201810900c63d2a0adc9b9068e2cb2097c6010c123582090c58d00760e4a08ec0bb0211046e08d811d0242325a08dcca10236341208fcd5d194e047c67a40e592ba388c0fb823f025e0e2c0588231009609bc00c80b901ca0804145837906ee0cdc71a83150ab22092072c0b903ee165411f812f0bb6056c2ac838b0162012c072824f093608ec1d7424f92ae17e211fc23f071607dc05c82c10bf203fc1278a5d14021d2c535424f81fe16541a885cf0c560ebc0278f5700a6280448c8eb5130d08fe1c582c704ea16ac005423b8b9e19ea0b4c32f0f4e05a20fbc65f03ed08c60358e8683ef0e2c7bd838b03ee0b0402941f78bf216fc2f580b901da0acc1a8827904622c2c469867b161e330c57484750c2a1e2408687770cda19bc28e8667097e19040fb8acd15761bfc50d42319c4615b42d5903d0ce617420f7ca8512ca138c274896a83130044794413784be0c5a075c0131e25033610d8fa880ff231c15a8aa880fb1284209404988f60ffc7918ed68067133c268831280630d6c58940098b2a3e7a000c031000230ac00482e9001200046158245019a149c1a18c471892133c2688c4d06260bcc1948a70806300046158009006231146248385048a2972004c0011856126c25082f90942127c293800906860b84178834106d20c0461f803317de00c46228c49070a30240f389b48067))))) (q (q (q (ReplayFast.packedGroup 6 0x44420d8aff009215b45218e1e801f0dfc55f851d008e186c1bf835d03a619042ed8f1b03321a9435e873f1c22031c58886630cca14642f5835d0cda0dfc29a84a303ea17b457f885110a60f3c57a80c908de3824632841518ea03c4077816d001d14761bf851d0ab507760ce811d03b91476336815b06fe1474299456d83420b4c62082450ae2098c6008c95065e022c12e8f7304f60c5405c84d9187514ce1bf863b143e0dfc336804702b6310428181110a820674109904b03be160c614811d833a047228ec73d143d0f3e35886330091056e34e815b06fe156a0adc64506fe056a081c3ff12ae11ec21384cd01c20364081844682b71a541208a1e808f011c1bf88d6808f14cc30d866d06fe14d41e78503207608740238b4916a61a242ac8b45089e120c1ce8b4d173217bc39f8e6503ce38a2023c66d043a40ec30d837f02b62d2451885110a3a33e41998b53169a2c840768351008d0f3e299861b0cda0dfc251837d030e15b40ad89470cf228c41ae83ce8cf341a46fd86868a670dfc46b866d1bee14cc33c869d8c360d741bf83cf12711a662d286cd0e991a561bf8abe8cf319b41a3837f0d2a2b4450f8c4119f2077c07d8c290cf11a561a3837f0d2a2b42322c37f0c891a56336837f0d2a24e233cc21d033a23cc288802b0cf11a5e04e8f4a8d2b3ae455f9069143d04762b882451e9609440458fef023a0aba343c2171a5519e6745802d02f6071a337c37f155519b61bf82548c8b3ae449c463b86fe29aa131c29505261614016864904c5187e0b587928c370dfc58a424d82f60934177461990ae17ee00c802c86ff19cc1bf45d9809a0ac21bfc37f0c5a2aa225cc347159d0dfe31685e506fe18b42ec8aad154e17ec37280190a122ab42fd81a11bfa1d941be8a0b0e6212e45cc85eb01da2a8c35c816b13de07240e582270122052451b45fb89c614d45058fa1153117661bf862d154e06742848eb10bb2231a2f3cfa1155d176e3208f9686ff18b4492862d0bb62a9c1bf8a0a8bb718b42ed85e5868e2a6a2edc62d124a18b45568eb9154e0df454c8ea70dfe03b411480ff1f9a2a8a049c0930ea917666fe87710d5611dc15a86b902d6079c4b145d1868e2cba2e1c19f010e07320eec08b03ba00b22dcc5571b39169e1ce8d730aae37522d2c2450b433acc177459b88f63ba22c5c35b124d14ce281821d0a651396272907c8ae70ed422886ce8ae305ec643456f88f63b5a2b6c16f128d156e1a38ad0817f17ec82480be8967107429544b197661f3a229c347127d10a66f884751d190fee1a3892886ff06442588eb484d30d1c50742519f12040e081802c8413001458240478c823042002cb0704a202640f780470a060014134837f11a228641098b9301da2c2455c820906362254757872515f21a9c8328e0915dd0dfe281821d06fe120c2ac437f84d240ec5778b0915f228641048cbb182909a683a88d1056a0e0c55c400584a2011c0f78099000a09a439e8a18800b41d421481d311a20fec1bf8df704d207b4281884100322c24552863d18820b4c319824505de05ac0bd800515de11bc0648e9f18ca1af436086c3096a1ddc36687610e863c2c32885ff18e90016122862708f60ffc76b8559084603641d78c6d18e2385c70f85dd192a0014155442991a22c240fa8af887f70ad458481f515f22c243d485bf0b822e1c573404783de09441fd8b03013209a435687710d561ca43b2810d008e2ae431f831b1c0a391c50c8ae710e6234444a8e0906a203b422943fb83de0fec21488d1056a2c0c02380c90ae603b41348ea7143110a61fd81ef04a209a428e8a1887f707bc128809903da074c1fd88d1044e0ad4581804708d613b4356891f0ee205ac355901300ee07121fdc2691606074c35687690ec21d942768aa5013a04340d082d30b7229941608245062741441424251960a24cc583831303de0fec2148b0906b6395472e82b50f5e234445e851104a110a650c81d3085111b62318ddc885341c4664431392662c1c189846d08522ae2236c1ef16122fc450c43fb813219ea189c26903dd0be6333853d07f509a61a38aca83df2b6c04cc9a70966156c0f78099154a282450c8aef04d219d417c426983420da418987371c420b4c10d88d1019211b47a7816b039609a4177456581461d522b1c2451e32158680182aa88c3067c0e642eda0c20552170c17b05d90b6630c82e081332c1456581ef05b212cc577846111a219d42b0867701322c0a2b0c67708de03240ea8211178a03743b38771081e1aac74f816b038a01dc09482b3099111860f78b0905b212cc577855b08d619d423085710ada1ecc2768ee688c3199c577904f04a2118457c455b8cee2c0a2a8c56f0ba10b665658a190cee0b645844533848a1eda16ccec116050a663068d8084cf0da464442519612094457c41ef8cee07ba128c5ef160907be4d3893303de099c2598aef16060a6433a825115710a6637487710d560dac0ef8341067e30a437f8ea705b20b6c10a80ed01762344064846d0ae6048c03b807b0566299400c8ae7052a3e34142824704921ee2133c1ef160614cc111829911a213bc2598aef154a0da41698e2117ca0e4413381d115e20bba299cb0305322c0c0f78aa5160a12cc57785370cea0b145848b070dd21da43b084ef0c7a411c32885bf06d2) (q (ReplayFast.packedGroup 6 0xad46fb8c29023a062418d8f4b00ee049c35284b7156e2f7c5594189856a0dbc007411d833a1704348831b03923d2c0c48a9881d33104109904b19ce140c08e8df680ff003c07582132096077c6738031040e0824281819d1bee30a403f8aeb17be3d2408e82cd0fd101fe39e8abd06361ce41a882132096339c27385030ab20f1403f906501d2071c60e839d15e501fe0ef8c290c7a3d24347811d00fd03ae01882070412078407583fb1ca624b21fdc4fb07f512ee22d82bc81d700c4103820903c20fec25d8511001e41a449b86650c7a396c3b080ea897700c4103820903c212ea15ec5c1057912ee1fd84bb048200c41038209001e139c726858b0a321704493831b0d2114660078abd06360e9227dc4bb048200c41038209001e139c726858b0a32249a25dc031040e08240f0892480df00c4007820700de082425d85030d1240ec10e8559089e120c57b84fb14a6293452785c112bd071e7829089038d13ee2818696897700c4103820903c224ea037c06f16d506260bd817503b901be037855b162501be27d806f0e7a28cc6fb86270e7a206440d850306fa02f6319856c80df13ec0378535001e06240378535001e252425d8b61017906261208189122d13ee27d852106a21ce4510452180de2b0400784e70a3318fc18d868e89f701bc29a800f0a3213ec49d451986360c7c4a744fb82de02f2229ce690ec218f42738654874b0d6c00784e706df18f434741e1801e05bc18f85350179073e61e800e81373e34242809b1c7906260b7831f017b1acc25f818080df00c41038208806300c431a85e4806300c431a800f00de06240f083a703ee18f405e81cf0d121efc3e088bb074a074c471905501460d14472806120790d161ae8ef712361ecc25e85bb03e1073e0078189006218d405e837d00de07dc0e79075118d073e27b88bb145240ec299821d039e28aa05ec1f7006207841d381890c6a0ad405e835d03ea0d141b7840983a62a8455180c908de028c7988e2486df18d420d882107490d160c481f7001e18f405e81f5006207840d086250c6a13dc24d8821153e006455184f10b820a446fb86310ca216143ca8405052a146436642bd8bde18543c487450eee1e7a0fbc63515590786007837d006202f483a863503c2236c03f838283c302f40c482b5070618d454c41cf974a28b205ec635141601be01884f7093615041038ce7033a077c109873d0e72412c63e852b066203a405e806f1dba07dc204406f893615d42c0857d0c96137c03782bd2129062631a8aa8806318d40c480310f92249455485e5001e394c31884f7093615040ef8aad118e0ad472a8df718522a640d4836f0c4a3b6c0dccfb5068100c60188189924a2ab431d8a0a8063003c5548925063e00c40c48aad0c7a0d1c1a2823d1cb623743b0851109262ca20c4c00f155a18f40c4851120d22a8c54f8aa106fe2a620c4ca9f001e0c7c11e88c681d7124c49840738e9238c2018c7c909ee126c2a08031090a18c418383a11e0203ac0c485210c4a108c7f8802d0802057c0394031801e419c0dc80310f92003c1038925039e114c55683470c7628947288a2f100a186c0f084931459114e45d863b11d106e6018800f09f606e418f88a48373003c01884fb0936239c47088e90b820d1c30d88dd0926077c4ab88e480631f2427b849b0a820df408880311da2121431883070742088478080eb0a4218942118ff108023bcc039c585077216b41f64031822213dc007837d0062088483281b9063e198c5b08073128906e627b837d022200c41109065001e17440e781b90d6e08f431e8a32839f28a431d8b46837328bc7338b4a80e707d44a140318062003c0e7831f037201ca1a2c347164d073e2298031037306a408887c909ee126c2a081df1d4e0dbc3128a07068a073a018c11109ee003c1be893d0062088483285d10662003c5118f41037205ac0f38a7d084233c22e8c90f128a250c0fa89488063003c49e803108a601ce2e8863d068e2c9c11e8b2a8063081c007893d02221f2427b849b0a82077c5038957080624946fb8625006230a47f8841f1de612bc0398f691e560d0c15182a504f500c600784f5022217e434e8cf119fe155c67d8f4100fe33f4347860100622af234ec00f09ea044434e8f8f0f421ca403f838706b62a6234ec00f03ce3d047d98b2288af115c53446838bfe1a0a34bc20f0d2d12a622b84a88d2b00d42d446878a6a1f5233cc09913bd081e32682068cdf1a5c7c542ff98860bfa26bc4750e75087e26b821e81d3150c07443838706003a336c45d119d18e618d89b6822b3ec431c81190229199618d89268cc70c7c4874653856a2872322cdf320d918ee5f8800e8c371d8432945ed8de61b722c1c2d71da50e9624d854107420e942428f011be63e0a06bc0d702a110d67078434874f05dc4f741e18912126c1ff89572002078406b83a7065d003e103800f160e081c3d142918a8619244ac41cf8522100431881ce8ab70ad446c4533843a3fca28ecf491c1914662f585e0882b0d1c465437f86b640a2103c00f0c56081a0adc4470055011e2658204801f19bc1bf855b06fe2c440ad800f0a3a19b4023861b1bee18cc313837f06ba140c251837d03ea105416981d303da0914177816b0a32319425a8ba28a33223c446856c882b18cc31381ed0a06) (ReplayFast.packedGroup 6 0x482094c259126e04a412cc6350c9d04a633a818d003224ec3e8893909da18f409482b31232096445180dd0ed21d841ed8927186e24a40ef81a7067e0d0416b8293048a3edc328804119b90f6e31e8259114603743b487610eca1ddc27682411252199c33486070ca104a649d86751272246412c88a308ee03743b8876b0d561e340948927186e24a40ef82bf048a069c32983db00ee17ac2f7901312621dec49741298cea24e431e8259114603743b886ab0eca1ddc23b82411252199c6b28669126217ac15f82451f6e1e1c0628125025203b403b8f61050a0edc7ba41a786d6091415f875501ea069a1edc0ed07b603d2329c6150b7e0a1453a82b0834f069c78a464f8fb20262322c5311f0a12fc1d8463b96ca00144e343178056042403683168bcb291c002897e862f23c481983168bc723cc0338e8a8ba30db4170834e89af1d8435d84d68b4f1e5c04c451b8ea6146c57d458b83861eaa0ecc1d9139d145e1da845d0a7613d40c880f31cce19b4788864f0a2d01a60348e1a8a27170422d85128afb00144ce456f800a26622b6ca45000a25f22adc4f11d49152e2818f728a6717e4655452183a628f228cc5031e9509a61348ae28a230d8c1b289bc837711d42e0807b0376396a280c4f114c110d621a8920879f00141e744fb800a268a26ac005135912e61ae896e896f082433c443d800a26821ccc19109de3bf21cbc7f5000a21d20d1c1a3191d056e1cb839902b5030621e80c0892f04f47eb447d878a125a1acc8cd000a22a2116c22d0da60d620fac1f5135511e656e80051351114e2a2900684073bcc10640bb8176080c08740d3874a25ba067c0cf0006034a003ce6f000d11062c785e2875b0f141d644378222041220dc5dd05463e8a20ac3e31ce510362068438881308b4369822a87f711047244353933e0d4c4ce43d5933e0f3e4ce8357135d0eae5f689ae874b22a407989a487071df44e5436f935a23ec18e899a868f140c0ce8eca8307060c63b8f0e868b0db470e423b84762a5a17cc0c50a950b662fc847907dd0b3610d82c30c5d0b2e24d8644857b14dc22a82f884d32b7c2f78ad884b7063471b40938022091c049425586d638da124c5c109e211d431e843709260ed415e86bb02320f52103c63d0bde081c1da8500840f18f429e85c109260ed45d441f5800a2b7a0f0c36d11e2151416c41cf800a2a7209bc649026d071e31a87d90411062631f831b0cad035e1ff847d1fbe035a08ec249056103ae01a808117f21a5205ed047158901fe0ba82d51da501be122827c800b0014103825480b717bc26a40318636096a007c05b01cd00161038031041207841a3800f06fa01bc0029075125202f4007806f01d60d7431e80050062081c1be90750412139c0e981ed1bee04740e381890ad224bc1a2807f05990626007806f000a02f46fb837d20ea00c410381890411071e1be907512490626492892d0ad24164497411d81d601bc0078031040e0df400290750412047449340eb86fa01bc007800520ea24ea05ec031040e003c1be806f000a41d41048b1306ba073c49b407f8c7a3c742df865111de1e52002c07f000a105203fcdf700fe01bc0758031000a234408e835d039e07b41be88c90c4e1eec00c80bd114503ae463800580de01fc1ae800f0c7a074c018820706fa06240fa8005056a073c1a38df701d6071c134836f1592074c0f6837712522b1c28181a1019211bc2b8875b01da0b2c56283ab0b4d0dbe29a84e708362b2423d83ff0ade108c06280d901c20e6c3c9816b048a27ac1778f6305aa3e042df8c6c84d301bc1038031000a0d1c08e8aae81d701fc037800f0312081c01880050a6a37dc1ae81cf09ce074c0fa81ed06fa071c134862705a600641b78633166e05ac5d1883901d624ba166c6270c660b321b7c2d30c4e139c0f6837d0c660b341e785eb0d310b3600c883d01d624c2134c1c700fe01bc0078189040e00c40028535023a0d740e784e7056a07d41348ab703a62ad449380c908de1d6c07682cb20b22aca165c0a31c4909a655b847b07fe0f3c21185eb07361b3484541c780fe01bc0078189040e00c400285351bee0ad41ae81cf03ea071c4928aa10812416454f41c789ce0d74551847b07fe15bc21180e107363d8c25286b10e9a17ac45f4189868e2b3c5548df700de01fc1ae81ed0062081c1be8209039e047455e8627003218cc42680eb126d0476007831b08a503a62b3804880ff2dac46c8b1301d201fc6fb40eb8a0615b203fcaad0c4e081c018800500de07b41be807f10ae24ec00c80bd8a0602f2074c06f16260ad41c18ac080ff1b14037c06f00fe09a46fb80e901d6003c18d811d0a0601bc03f837d003220040c440e9823a140c00780e900de01fc0e38689207608742ac848314260b2c50a41c79bee0474075806f01d2140c1038031000a01fc1be88b90ca6006440083a50313283431380bc826b0b4c2d2411d81d201bc03f8207006200140f0890c81d701bc03f8a0a81d301bc50e807f81d6140c34b807f082a03a41a3807f01d6084c0ce8b41056a0d1c03f80eb0426140c2ac844f001e0af400c8a9b10522b24832866e81d312e403fc0eb0426140c2ac904b026a01fc07587bb01d2231a03fc07f01d6412c076873906a2084c0ef873d19ce00c41038209001e139c2818559089e))) (q (q (ReplayFast.packedGroup 6 0x1c4c190412381321ae40338a1d00ce02f404c84e30a62153433a87671c6607cc0b7890d02d6287c094863f0246071c083c245057e041a0e3c0670cea31fa091c53100ce287c1d88a12820f0ba42b240bd81321ae40e38acf0132048c0e381070cea2b4c0b584e30a620be456890550179071e0918ec11626048c083809909c614c42a68765021a3d14760816b0132138c298854d0ece38cc33a8b151582071c57b905520b22bb20e3ca6d02d6138c59982bf20aa3c642d0844d1e7e036416a808b0c31048e0338a0f00ce287412c81c700ce0c24510802108ee075404c84e30a6215343b886ab0ed21d843b287770222126403385470a72199c6b2863d142a147c78b8a1701920fe42f58c8d01da048a184c1c70132138c2988067144215343b287770cce359478b8a170bd61ac48238a12838f19d418441078cea071c033810712190b6e16d8a9a85f3179c56942158a623b047d0894a820f24ec7608928819b1da435a8767081e1d9408681d302de064477f86d71a3500860668021118d03360668099042a008427182ec819b03341b481070132008482e86b9013105a606d80d502d2312a176caad05c32a4c54c42158042082a07ccb1515262afa010c02111b20084066809909c614c418b8dfd15261d9c71981f31191035e1258097062500860108675019a026427180d71bfa1d9408682150436074c07c4215819a00841b5821505c23f8449d42e181321f644a742158cea008458a41f385a60cfa06bc0d704360e7c83f40d781ae07cc03382151fc2245a10ac06714a907ce0338a3a81af0264033853105a6138c2a687671c66168440d8e408043033404c84e30042074c6fe8765021a035c10d80f9898641fc0b5835106aa0be40f940d786d60264015c4e315261f644934021819a19d41b5809900ce14c410a8c41141a28743208021013a0b14621402184360b8404e84c3058a41fc0b583510042138c0158a13011a00b429182ed142e113c2f78fc48057138c2388ef51f8a28542f78a1701f2035a010c0210af200ac07d8481212d0dae04c84e30a620d3e1698dfd0ece38cc19fc5a100323902128cabd1f422c4a094c067141903361288ad304a22b3c33a825102522b4419f834f0132138c54988cb019a2aba1a7c53101790cfe04c82510fb224a2094c12904a3094410582db9d822ab2128c25105b619d419f8ec111b10cfe04c8dfd0eca04347a287690d761d9c7198ec103aa086c19f8b7d157a29e4161808507222dbc1a885c108e208ec0f98f851d5a2dc4076855e867f02647608b13067e086c6fe8765021a3b041a782c307220d4432280cd15d90d3e7608a6c867f3b0458a42db85b6019c51042db84a219d404c82db062f019c45c42db89c6019c10d82db06f6421412c430980ce287a16dc21b0cce019c29880cd04b20b0c1c88351143e18f47f48a1d204e117c2358a4b1636292212cc0671401094610a82591d8224ea10ac09900ce1f64486420b80ce282a094c067141d049e17582e881f715e42bf85f5092903de315867a81eb001459a4067809a3b14026800515c218b4002804d1539016e2b082b0809b063402d819d04222074026820b01da019c15982bf01ea01dc07b86a70ed614c433a854d01ba2eea07bc12708ee11cc54440f580b608440ce81cd09fa02645c281c480cf1dd402d404d809a03ec463404d8cea04a402d8211033a019c40e809d058a3d5c1b3818d041603dc02680f481f7016c07d82bf042903ee07d88d5031a016c108819d04160c2402d80fb0422282416d827302523f6c40588d901da016c108819d1406026407d8250861303ec46c88d500b608440ce82db0716082c07682bf1406026407d81c504a305d40bd8fcd00b608440ce87bb0032094453142db80b6085610884c881f7016c298809d01f507862ff8dca81f70b84033819d042223cc501809909c607140b58175058a310c01680fb02aa113c76c412980b604a41b6821107220afc52b412980b604a4108819d06da14540bd81e0825304a41088bbd033a0db4184820b1fb623c418b801904a1078626e8c0d038904a6108836d1fb623c40f08a09033a21cc2b685e3069e423c0e681c5009a0b1478382850aa20b8a02dc2150ba21ba43b487610252016c33a8dff1555016e02d812915310a7670682e280b7016c1b681df067e0b6c1a0909d0ba206a409b829d052a193c67386310b090a762e885451f260f2c327405b80b6174433a8129155a2aa414e86e90eca1ddc3b484ef15362aac0ea86671aca247c78b8aa3154217ac35884d7153d0a7623b86e90ece1d043b287770ed213bc0b5816f01321d8454d8aab0cce18f426b8f17153e13e418384af15420e6c06484170d06194202dc05b0252231a10ac129039d016e09481cf0ba204a402d82150ca62ab210ac21503be0dac7ec8341070238dc14e405b82523d3482780ed08622aa455686e90eca016c5514431926e3d340768675209e14c449d89311272117c02d84ed0861194e41a8a988ba304a4492429d853a0d02094c62d0251162e0ea8ac2825304a47bd4179803205e2091c4ed024601dc82885ca89b713f42c5415b82b6136a2b6c2150ba102ee03580ba835706ac634434f842a0d3a1e8c58f07a11466109851887b702642b643238c6a0c8a0eec69703b9098e11b8262869f0db41a741218822) (ReplayFast.packedGroup 6 0x2ee01382c304360e4406f8b1b055a1f5c05d875e81bb23fc47c40d785b627341af8984818f074c7fd8fd0816723ec4b782d1133501e62768e5d0d961da482f8ee080b7009c0508382805723c40158169023900ae0c180db0bb1009e33a8677004e069c02d802b00f202cc4d48acd03aa3c6406286350132346c71781da80b7016c0138241016701e4553402b804e01e41b1802a811b0b54187407980b6009c026802b042201e406e80b3011a26ac27684771bea1d943b487710eee1d8435589af0c7a26743338f191e2e031431a80991f1e19442ae86b881670904046c04d1331009e013808d01662c3458a8107143d02ce046802700b602cc06b88d30056088c50d863d035e0bc41be81d31092211456688c11dca1de43ca86bd096a06540cb80ef154e18d404c80c70d021c441908f8e81af009c0468b0f0167008431a81f714161ab43b2863501f1023601389a9135e22a44b7836b1355009e02d802b04460e5404689ad004e0e3c1b481b8811b00ac02d822306d20e5406b80b3011a2a9a0dcc1a10c8e04dc08e801b09fa0e9c7f8906d0c62071c10587b8816713b41c78021074e13f41b481a10c8e006c84e81f1089e18c40c781c70f7215d414a81b9055a02cc5bf84ad13f1082e20089f904ba022c73082950bc212b472c84d905b107c601083a709fa0da40d0864700364274318818f038e1ee42ba829503720ab406289f902d607443c7418f9ffe3fc415840d78056088c02d8369072a2664046c1a10c8e0b4c64a8c410c660934131405b811a063c02d802b0432283202dc18f00b62aec026899a80b7016c06b41db8c6a169a0c7c67700b600ac111818f034f2c3402689ac831f016c0c781db0056088c58781a7159a0cfc42341a7951601dc0d38aa683b700ac02d8223009a076c0c7831d09ea18fc1c7838d135e07c412c87df1b7e082c54a860713f907c60268fe7059226ac18e836c83b700ac02d822300f2234a0c7c02b00b6088c49a80dd809a23ea046c05b0119035e111802a811b00ac33b8f3480b7023402d802b0422099a02dc08d0cee2aec046867700b618d4553405b805619dc0468211062e234c06b805b161e1df456640d7857e2f3202dc0dd0056074c108808d0cee0c5c0cc81f10d92103c04c88d3018e14d41c786cb0ec20df4273818f154e18fc12280d700b5063e24c819903e21b44273853f0c7e1d7419386cb0ec21b24719840b094a19441e3858907261c6c39740dd95ca02360158211011a19dc0ed838b0c6a063c10a80dd0eca043454c8df9155908564cd83091359076e01083130429063e588839f157900ae0ed818f0056099e33b8a1a8417211c4eb418f831e076e0c68c88831f00ac046c96f004218d45054079809a22a2015c67500f200ac33b8b0c805701e404683bd031e2c540158ec10eca03745c5418f93b227ec0ed89fe811b235c03cc08d00f219dc5854079877a082c046818f05e20df433b8b0f159a2124422863d16be23047728779126a1e5439a8195032e03bc7d58ae908ea170472d8ead064201e4387420b811a19dc469408d831e0234133820b05da26ac7608ace85db076c4ce80210c6a2a6a105c9af03ef07dc010408d877a236404688b31d8223aa046c4ed03da0fe43b28c1720121cac71682ed115e22b4227808d04150fe646088ca811b023476b43bd84ce063e33b818f16222af4585839f9f722c4a0c7c39f19120d440c78abf057f06644d683bd1f09063e1cf82bf13362aec644835108ee13b42988eb50cb2063c5608927103a411c55942bf83da32241bd8351057e066431f83f903a63e14364810d1c661d943568b0f1c22143c55382450c6a026427385a5066a0aaa1fcc30913510ef6086876501ba2c321cfc6770717232446988d71f7223621c1cf8d0b950db623b863f1c5a064c3b287690e121d8435a875683e7022c230411d823a07ca1b5c1db13390d9629a816f0f2e1abc338874c86c7084449a42ed915622dc17688b486ab0d8c4ce433f961e0d845664317961e0d9450d431393360c267dc89ae811b02347d28e1e824725444a9891109da048a17ccb8d1482254c1688b5c85db22845af88a685d30e0c4ff42db86c60d844b94259933a0d844d74251888e11241de8288804f0084586402389d62eec2358bae8037009c00d80130046071a10ac0211359082e22f8477116107ce84e82ad05620a4c14a82470b0a1e9c09b41c7a13a25b209cc4ef03222e047f640fb8f9604e407d412980ce3f22091c21512a9041e7608ad081f3230454d402b91822b42010c02b155200ac55680210132138c298854d005603e410581d30eca0bb40668745021a18f43c089251546041c550891f08ca05ac82a8a9e820f138c298854d0ece38cc3b48761076219444ee8a9f0b7e0e6c2838a6e81f319d40158aaa817b0b6c505402b817a026427185310a9a1d9c71981f30246094404c84e3004214c42a68123019a044433a80bd0ece38cc0f987690ec203e4094802b1f4218fc536893b057e035c2b1402b94b22b04010809909c6074c0158ab5123e11940b58107156504a604c84e30a62008433a80bd0a9a1d9c71981f302461d9407c81d3021a04a47d081990c7e3bf454780ed1602387c3c141298132138c29880210cea02f42a687671c6607cc09180f9019a1da43b08327000a2b041a58f8f0e32)) (q (ReplayFast.packedGroup 6 0x4d609a8022827f04fc01141038206008a005c00b0045080e62d802283ef091c01141f1854a008a0f1c2a700450386070802283c30a8401141dd8546008a06cc0d90045076e1228022838f0ac401141b98552008a0d9c2c10045035606a802281b7036c01141a783523b6a06fc0df0045001e73e8006810306cc6058080806f177406b4019803200da0cbc0191ff9040600c8100832b00640e3418d8032114a0c1c019040505a600c902e8137006404d413f80320772081c019020504de00c866e8253006477941238032087a08ec0191861041e00c87a681f7006419740f9803238fa07bc0191f1903be00c87b881bb00643cc40d780321612061c9a1135a269425d89aa817b00143ee40bb817600143f040bb803620ba059cf5d0045029e15580228133073c4cc401b8036008a049c2ad00450226157802280a7283c569835d1585008e4c3800514ba19d44c38053004637dc71c4023930e00140118a5c80a7019c02940278566009c0154085800a20ba03cc079000a1fbc3fc85ef0ff901e643e88710bde21e202dc46308ba2e4201bc2371f690086010849b09fa068476d80370c5617c201bc03703420da409b4037804219242bb81a10c6a41547cd8fd4805b11e403389988043016c3248577034218d412f8137062a00841c48def1d39008607b805b010a19240d0825f062a04dc03c84fd09360a442bd85790aee008431a8e4b0b6a0f0404482a1054e09cc2a585191ea602e40bb8f9b005a0cdc05380c30aae100c476803701262fa400280d28127346468a828d1a51022627e849b03420a4403c80850c92392c1e085410b5a097c18a81370aee18d4140808901263e6c1a38376812719240d0825f062a04dc2bd8579074e0cd47fe82ae8113124426d8330810b016c163807980b60b04162825f013a416c19182810b8e19ea02dc1a109fa126c02d832304be01e42d6827c80f3097c2a0827d0b8e19ec011c02300a50196147831480b7016c315801b0be1016e24d84fd0342192426f83c1051e16b42bd8579062a0a0c04e805b00ca05dc7fe82ca80cb068424d84fd0c92137c1e08edb0af615e401084af1756107c7fe81670a55016e27e81a109360a3c3248315026e15dc2ba8635055a0cd43b9829e809b01346e38dcd0c02373a026c04d0c1618146e8404d83c23722015c9910c12183c6f540278c0e18446f4402183420082011c0270036008c4c38a01193e29b2013c01b009a261a011c0230c6a0264271852d069d008e00d8a56804313f40be9056803719d433b8021161a021401382c300b60d1400d802b0cee00841eb807900ca009c1618345004619dc0108915147e3c343d68e3303b5019603c801b0cee00840328085804e0b0c01580850239016e00d80230cee0084013805b01122dec4b58b89179e3b0c1b087b30b763f4452884331c6d0226010867700b6006c0138b0f00ca096c50d40659d7a24d202dc0270586086c1c88433003700ac01382c300b6189c1b4862f0036121c64a80fb0c660a543dc80db1bc9016e015863500b6009c01580b307d203ec1c682450c4e009c161801b090e0224155829505fd016e059802705860e4401583e9017604fc33b8627048a024c31982ab052a0ce419a84e1166e0bfc02d81852032019428584a11fea3f0c13e40b382d200aa03cc67700422c3a015c0210cee2a9a011cae50043008401382c300560d1433a8a1f0046008403c81070cea2c5203cc675004226b2015c021004600ac0c180670cea01e45968ec1146101e633a8b56805719d40158021004e096c4c1402b8056266403c8021004619d40f682e905f101e60108023004e0b0c10d8635072219d404c835113b202144e589fb0a5a199c4cb89e68057008433a89fe8043009c161802300f20d1401580210c6a02f2015c0d7135e02cc01382c300f20d142768023005626044ba8f0d0f661db4804856912f500ae06b89af016600ac01384ed00462cec480890911821d9480485691205035e4d78027058601e41a2802306aa2f4c4ba40b38056009c1618079068a008c4dd88fd12e22d7c4d9402b804e0b0c03c83450046086c042839106a2266431a8099135e26ac31e852d09da00ac4ba80f912f100ae2b4802a80f3008c059807901ae04a429880670c9a151c80788c30ed2048c72e8eb51469035e49d8fe1158101e60598023004e096c03c80d70a222cec06e40d780f213b44b989750e1623e203cc90b130a27344ed80d700f102ce01382c304360e440c680270586086c1c8802306f500ae29684ed00561d943b387690eee38cc35d8cb313a208ec4e9402b8a9240244f240238166008433a87a30166008431a80b30042009c16180ef0c5e0da401180fb005503be07780b3030718d401040ef816603bc05d84ed05c2282a077c0230166008435687690c6a252472e8b22816702cc33a89ac816702cc31a8998816713b404c852d016637f43b38e33026a2662059c9af0176008c05940bb84aa009a011c547004e0b0c10d8a09059a0e4433a8351010a060c01085310c6a13f42e186250176063c5d581771bde03bc0ca819705c212d427680230989065e4028807005906565ab8b55168e3d041d84183933205a60138675010a0b0c08ec245013a3cfa083c675020d00ae312811d005604b409e81ab09b2398207cc4711fd103be0f182930685) (ReplayFast.packedGroup 6 0xb5c1698337032e015404d82290442040c09485f917360a342cf83c104c201d403b821f0e321c5c3718e6f0036095c03c836f000a1ccc5708a8b1561026e14d862d001e006c04d83470cf5026e14d8099066e006c60040998536021600782ee80db0c9c007806d010a026469f8d471a860aac47b408580360a6c31680850bf10266010867f138200f4698408b89621dba042c0e90cf501b6007829b05de0c9c19b806d010a255a036c00f064e01b4042cc07181e041c610406d8112003c14d80e30c5a0bbc19b84b300da156414140718782137c03885bc80db022414d80e3001e0bbc19b86270c6602ec0b482d705a6038400d808500da17e424f406d899601b477840858536038c781862701ee0a6c0718327001e022400d815e80f336bc6d685f71a25014e2ab8c18803b006c1bc400f81120074029800f01c21162007c053001e022400e828301760384736818b01b2084c0bb4053801e00740448033017603840c281970a06084c0f94049841214d41734033803610ba007c089003a02ec00780e1030a00cc0c5801b01be089c06c81768067006c007842e80431b64255821e801f007404480e101be029c2a08033030a06bc281802108421a140d6906305d60f140df81c306860cf429380b903fe387c02485810be608d400d807900a6344464e800f1a2d014e5f482ad0179012606c81971c7a09bc61740218112038400e8033030a01242ab842316fe10041a18c291ed20bac010818a80933b2404480e1003a00cc0c285030ce61504768804920220bac1a1852700a6065c1b38089003a065c2bd83c30b020bac31380e1030a029c00d81c109be021432540538a0607ca024c089003a012420e80e1006606142a083cb017603ec045808901c200740c280bb02460732024c33120c6424a019c089003a006c1bb80d91bb21504070818505ba012483184b30066061a024c08901be014c2fc810b003607d42ab804904be0a82024c08901c200740c281c301b2037c02985f91736042c00d83770c6603bc31382430092026c11a807919be36f46918de11b4608b46da40538036037c1bb80d91bb20ffc76480e9044206bc0e18957035a0b7401983c51c32090c0828bdd18660154073401d894205844ab801c8053088c150856f11be03d45138f37167d0076145805302c200a425082670a823c0c00d8163003a022406c80df02120a5c11080990036022405380e101b2030c08e84ff034d0a5e2fc81f502ea084c150855704bd0a2e029801b04ce07d40b081630686022406f85f906e61474110824302ea0a8400280f5119a09a4236425f800a03d4466826917d2118c69441878036102c12f4053830e113c04480df0596099c00d816102c60d0c2fc837705e6014c4ce82cd1bb9061e04480df0596006c0fa816102c60d0c0c38375048617e40ae418784ce0cc4831818702c212842a08f0300363b440b1808901c2036406180a684cf0584205808901be036400e81630686099c00d828b045205d4016428b82c212842a2801d0112037c0d183111fdd099e00d8227020a0ddc17980531aa2350c6bc8d070bae02b447a425f86ea090c6a88d431af208361e887ce830b1f0c0c240e99da203a20afc5f901be016c002827d1a66362c6a38107843e0a5c3b7405b8bf22334134805b184a12cc6c240498c6618d402485f903ea038406c80df07d618b41758107017604740af90192126042413384a102c20dcc259820d0442090c0ae415f81b2037c0ba8503032e0f040f9808b04c2155c109828b1875041e0af8185024607041b340c3810a02ec0834085856618b412f83150c92047404280c30ff9097e11a825f023904c62db813107f60222168c59305190a2e84083ff02150796145810b03ca255a167ccd919a6104464942cd800a09a212cc41d04b1096e5038220834b18740d282de839b140c0e6421b84860d4c002806704b62e9c1b0821a857f34dc01e82be82ef05dc27e81f2859700747f781a2858f0b1c30586051b510b1e6d285ff1b4d076656e8067133d05f60be81d50a4105f60ec897682ef05f40bb42c5813a3f5a14ecea70539008631886250042035a161c0c90a6e139454b839d0a350b063cb8e2f1a350afe6d08d211bc2375c2098db280b7016c5cf8475171d0ac6177829a855f177405342ad97d200141d242ab87ee087a154c4cd099e16f461142a78ade2502074c47b17860cc407440ef8c4e03ba152cfdb020203e2151ce03070204a2150c56f13690a6e00d8098852b14bc81b40d38222034a149c273133d0a4614d80a680db08d40364037846e00da146c2390c3a035a09fd079027d026e27f809a8507006c33d427d875608620ffc5ad1cfd060618e81808237111422581ff04d5046608d8d5d1a1204646534273800a12e44d740b182ce0b8a036c0b100da17ea133c0fb068500de2d5803684c70b4c011425b96ca019c4df42598876299a034c06300d109562478c1a834f15140d3424d800a27320bbc1770bf5091e002890a848b190c2d182fc847700d433f422393660014592421f869a00141a5421b970600144ea42058c2e407c167404d82520812015c5831dda0dca013c04d004e18340154219803607d2011cb370045063e0c78022803300640114197832e008a10ac44d0045084617d8022832b0654011406f80de008a105c24d0045)))) (q (q (q (ReplayFast.packedGroup 6 0x98c22542c7853a1562161c2a11d7d0b060d9808a857f037c21342bb8386112a158c2390ab10ab60618ed703550aae12182a982ba070c03a42a780ea1fcc14642a380ee0532088c1c3088d029608880a482bf044423e4109822204220abc11102bd01c60888070820f0444083407982ae01e20a7c14f00f1054e0a9807882ab055403c426384c601e204ac09500f102860508078813f027c03c40df81be01e2150c48900f10a7624180788287050c03c414b829601e20a0c14100f104b60968078827704ec03c4145828a01e20a3c14700f105260a48078842f085c03c41b3836601e207ec0fd00f103fe07f807881ab035403c40db81b601e209ec13d00f1021e0438078841f083c03c4091812201e2099c13300f1079627181e4832b08dc15140cd89d2033200dc01b03290a5e1e283a885270f141d7407587ea01d2148c3ed00e90a361f7807485170f8c03a427d87ca01d2134c3a100e9099e1d1807484c7120403a4095812a01d212fc3d900e90286050807484b7172403a42598b9a01d212bc3e100e9095627c8074849b0eec03a4247877201d20aec50500e904060808005120903ee12380fa820b0934082408182ba00143f1403d807a0202103c45b040d073e0e78262849f0014074424b80ea394c03c42438b9e01d211cc075091601e211ac63d0b8213c41e48492813b027403c4233890a01d2116c64d050505460a880788453076c14d42278536011431a86331d0107e631a829a81bb07e406e41df83be329206ec1fb03fa03720f9c67303e60862112c233046e00020ecc3f103b1088e00e82d301f1045603b811480e714ec03984c0844311fc03a421d843a01e210dc557193508362838074840316bc2d5844a83ff360c6c286031ab907d61c28d6a83e7170405e416182c2038a0f2c52d1df501963248064816f02dc12c40c3934a0014061417784fa00140bb414d87e601d208ac14d022a01e20efcd07022633ca0ecc3cd00e907462fd824b1015023e0478074839f05ac35741c99cf63bba0e1c3b700e9070652f8074835b13fc03a410393e2001408141ab89f603da0d3c3270521056610990628037006c0ac41a58036086a0cac01b04a9062e00d81ce830f006c2f2418580360e5a0c1c01b052505f600d863a82ef006c134417580360f520b4c01b0485059e00d8c5e82c7006c1f5416180362f9a0afc01b044d057600d8830824f006c416410b80360892083c01b0441041600d8b688207006c5d041018036256a07dc01b12c103e600d837681ef006c56b40f580362b72077c01b125503a600d8a1081c7006c571406d88d201b2061c01b15b1027e04f80748147028c03a40bd89aa021205cced100e9026e1ff8101094214aa04cc4a9189d02367b880748117076c142408580362b8203ec01b0afa2b0a03cc01b06b101d621e801b15a901c600d822880db05bc161405b80360762029c01b180900ce00d8ab0805b066c0ba81ca8053006c23c40278036267a00fc1e7094d003e01382188003007c029800f0112036406f80a7003600a400080330cf600b41098fbb20160792019c0d901be006c339862d0cb619847a880bb049e065c082826d034a3b4a016c50301d23dbc0844001853618b431a80e30052014c0078089018a006c01684b700660004177403387aa24ac2c582c08003007c029808901c2036406f801b08160002016c29b01c600a400f8053001e022407080d901be006c20583cf05de00060008033041a35e463c802d044100ce61980331a8500060008d5100670794016c1fb12ae3c0c28e805a80530a6c0428029003e014c007808901c2036406f80c50036102c11c802d0c6a18b433d806d00e20884019407181c2036470680f90306065c40585570e1a393c5bf406d879e0f5449584b7058207440c1817c805b187410c807d05be3a8c14e81670442255c12a85f9096605741e782ba8053007c029800f0112038406f801b056208e430e8123005a01f416f8ea3053a059c03889570ce600a2016c08901c2029c0078053003e0ac411c81230432036400d840b0c6a18b48298f650cf63b246ab85030bf207240e58b9b0aae09e4136805b011a090c03682c71d560afc0168dbc80e319ec1138be280b7187402d406d9b3e36ec6ef808b1a6900a611180290ade12fc5138fdd1679016e1728ea30c6603ba019cd791a5a350c0458d50805b1f3c3bf8bad0ede08ac69c402b8baa17b200fc06d014e02240078053005a00cc02d81fd0172038c05d82ef0c6619cc00d837300560c041828103032e17e4386801f1eea09e40d5405b801e00b4053808901be014c03680330c6a038c070801b01d23b442fc82cb01760bbc405819706020c143198f6305e2007c5cd811d0b5e09e42cf81ab0402016c002827d1b1635fc6a38d4d19561634742406d8036014c1bb402d80a6006c1bb801b00da19cc016406d81760d44029800f0112037c062801b00e219ec07482cb032e01b42818f6e80e302241a88053001e037c062801b0cf6084c036c219054215bc46f8223054e075459f8b3d1e1a1eb43d7840f1a36082418384d71661007e5cd801f023a0aa424f807080a7029c044829b00da01d431a80e101be006c243833d032a0d04293852903be096c02981271ec62dfa03ac06d053618cc3168327014e022407080d901be006c05c80990472) (ReplayFast.packedGroup 6 0x1433980bd040e038a032c0bb00a6084c281813702b10096012801709a602ca020c0530ce601fc00280ef0082010e002816f0c6a07ba020c0530082155c03280530082085c120807d03aa00140718667017a01fc10c8069035a010a034c63d000a03bc02981bb0b82092406180830d823a7c07b8f2500d20292041c6bb0d6a10a2021c06500a6010410b824100fa075400280e30cce02ec05e8541010e020c021808f0bd63c5c3d6840f1d3e03dc7928084811f02f4002805301c618f42cd804905ad010e0298041010e08640328217048201f40ea80bd000a038c33380bb0a82030c0bb85f91e4e34f464287ad0086103c74f81db011e03dc06e80010bbe14aa041c21903aa001407186670766091c0e183dd018605dc2fc8de31e4e2fac1fe8de90f5a14340908f3a80cb014c0208217017a0014071863d048201f4333853d00fe03bc27a81a90a8208642aa8065010e020c02480750766070c06181770bf23c9c6418dd303621eba024c0bd0b7e18d402440878432014c10b80bb0a820014237846301ee0ab406180e1010b0b540fd809a8107086405e863d0cce00146668635065207bc0248ce50bfe0d92032c21900f6170423a800d17c2338c0328090808300140718241010a0014120807d03aa014c07180bd0432021c02082330442020a020c05300fe001407780bd0082086404385530352150403d85c117a232a42d680918c664072043c559000e11d40d64085817a18f403e8053056208642e0808506620122042c1d500a60014150829d010703dc15e80c28083001402980e300fe03bc27a807700820ac410c851301060b1c0614083800a014c27b81ef098e144c2e08a8d018603dc07f8e1a808301dc120807d000a014c071807f01de13d40d48041098e13dc0d681ef00da076c07b8001043202fc289859b0185010603b81d50c7a199c02980bb000a156410c80831aca19ac78b80c306a217ac5e182a501ee010c0208cec8107113c27a8053000a1eb43d7840f0d761ad474f81b701ee12f42ad823280ff06a40298503042601fc0e680bb027d0206339805280cf067c0438e1480b71d3c2fd817b01220712029c00501ca021400280f500b603a404180f7022a128c03380ef0d7205ac029808100661a4c0ab8149028e027c04882cd0232071a040c4e3000a2a4c0714053800a03d402d80e9010603dc35c816d02e205ac08a8dfd0eca0434271806701de049c040805301be1a4c01981991e8a3bf410f867d0e2d045608a8085800a019c0778509045a021208ac00501ea016c03380ef0d7205ac08a829a824b030c1ff82be823316741494083800a03d404180cd88d60862041c005019a001402d80e903a603d4298854f0ece103c3b5878d1c66019c07784e301060a6c0ed85a1084a0b2410680a3199a04540b581eb1d3e129c1608263082216fc10c81770c25020e03b800501ea138c298805b0a9e1d9c719840f01d2074c03380ef05361094106811502d607ac74f84a70582020c20885bf0d36086437d82b7040904560ed81c51d9e072c0ab819f03661d52066c1ef0c6a062a033c029035e019c085800501d20334072c1f903dd03360e986e90ece103c0b780cd1a3606cc0628531073204e4076811480f3113c23a82bb08c6030a02fc141020e055c28181cb033e3b3c10c81e300be0a0403c8e1308ea007408c8b9680bf050408381570a063b3c0f181cb2016077413780e5033e150400e8df3086e017c08cc27302c1039605d8219028211d42378157020e06b40e5819f0336065c0d5407982ae041c0d68f5300e9017e68f8d9d1b721bac6d84035848e01d2003c219006a35f402f82291a8a354c0728d5d0366001c6c281191a9610246848001025601e42df85ab0c2a002c3c880c50d520492095c12b0111046601a8118800f08a46a280351afa017c11586d31aa6001c6a5811984de09b403c40e58452017c15980a6806b08a402f80a700be08a408c8d451aa609e41378ca71ad6352c01a86eb0cfe34243698e7d1cde001c1178d8501ca35d208cc22900be022402f82290002360c10c8d810bfe36142b3804b02323a0412a85f903860b5a001c21f0e321c5c5d68e6f0b52000c7c341198232012c0978599075904be02f82290001046602f8229011101e66c08ca703b235f202fc21900f2351402f8cf51b0640fc10c807900be071c0978ca719ea053c6848d830da61b6473e84ab023241246c285ff1b0209bc0b28d4a829f03b4089814e825f086403c805f038e360c6a28cf504f209b481f8d811a961b4c36c85ff1cfa12ac6c2811f0b2e342203cc05f03c2357403c8d8304ee07fa05ac229038d017e02f81dd03e235146c180b5005e3a6c36c84ab0432047c09740b584a606d40ee8d5d1b0607c46a2858f00be02d409584d3194e00d40fa817284a707746ae8d83025e02bc0ff41b583ba35746c181f11a8a017c20589c10db21b74255868b0882361408fd04902330c9c10f405f83ba02d46848d5d023207c46a28d8313821b4c36a8e7d0dee047c6a5805f0692094c6c28d6b05ea0bdc6b38d2f1ae9047e1388d6b03fe06d203cc11f00f107fe3078298825f07fc0978d630c1e362a16dc6030431055605a84d2823304640aa416182c203a216cc1c304c60a3216bc291044e01d216ac3ff02210b3606f842a856306b415842cb8386)) (q (ReplayFast.packedGroup 6 0x332c3168621016100965ed8bd9064e0cac1968cd1199617e41418433087e154c181400999b208dc0008cd7043217fc66d85dd050216dc08e829a800300dc04c8219004a00245ed8bd919aa11d466c860119b616ac13a828919620004044840d1be6334c02584d2804b331c012808f19b60b6c66c40378cbe0a0a012c2290509002666c8009198e00dc10c4009801233540a58ca2801300946608cd903c20864300860b19b6002466b40378c06183466d808f19ad00960d98025011e00ce160829a804b336c0128cd50432180466c402599b600940578cc7050e324c0dc80ab0bfa1bc4350806b00c200ec2058cd3082a00cc66b402599b60a1c09d8145043232640458c93015a1bc4350806b00c200e401d840b1962334c20a8cd90bfe335a004ccb119b2163c047841b192600e46f686d90956002408f8c988013023c20d8c93007233642c78ded0db61a842d580ed015201bc08b802500ca102c167828b0b2a002480e8623006d023e049808f013602be0a18ca2813708640068cc68133155c6514093998e335410c860f19b1023e05780928117326466085f719b5020e03a8dc102ee070c77481aa800b00140694081800a060a03ac00502e901be00283de80d700140654065800a0342030c005019d017e002899a80bb00143f84059800a23ea02ac005120d014e00289ae80a300144d34049800a25ba020c15f02ba090c030814c8067181c10c402d80d610da013c1ad09ee0a4a006c0050019009666a81131a39007e0028026801b0ad4013400b84b60b42002c29b00660104029800500ca06b4005800d017208cc08386350ce6089410480bd0a6a007c2df802d02ce028c0ed81c7004a023a016c00d044a014c0328033008202e4083800b035a028c0ed8203005a071c12e81968087319c635860118dd007e0298065001a00cc02080b9020e002c00f4025817a0e6c1348f810411007e051808a801b08640218033001600940298065035a028c0ed8203050a16c412c801f0092035c314805101220032028c61d04150126021800b00a601940d682af001a070c846401f80ca010c051821900a606b4110800d8066010400280e901ee030c22b823f0831002e006800b008200140d5806f01d10036019804100ca014c05c8107046600140248219001602041cd8635035a02ec07481ef0186075c079853508c6028c0ed821b1a3a343c016823b01ce1b6402a805900ba1c540cb8f11064a33ac35f84e7003d002e040839b0c6a014c03281ad0066010400282210386003405c810701d207bc0e980a303b601d4121825b017a139c00580c50c3e017a005c00b0b350036029821900ca08840408635009200cc020800500a203a407780f7019211bc051809104160044009804b001a10dc6758cf701e2039a040c05300ca06b40408082811f00b4146824d032d020e0618053010606ac0328233043200cc020800508c6076c07481d701e6343c21c8d24810b07740f180008107010400280e900a601940d6806f010308840e1828d04f20a42037c2b30066026406140658c6a020405e80530086019404182090aae076c000853500a608642e0803308ea089428185411c860e6c215842303ba03840918525080204742d6828f00dd020e00280f7010202f400281ef00d3416410c40658086020405e800504320824034905901ed010e0218049806606bc024840b010618d4032408380a600cc02081af020e01240398005043203a45ce80c280e7088410c846f000d01260198041035e041c02980050092086404080bd0066021428b8041035e041c029800508ea001c061847b01ed012605c80f6806718d40298083043a0204104800501de05bc02080e9032200cc07b8499017a139c05f809b047206b4047842d01c618f410c817708aa01cc1d9804900e902fe050809b83b606cc01980530106087400280ef013607bc27b80a5038e029c0c780c501aa18dc00280f70a6e010407480bb03b6014c1d68a7d02d605e4314827b018e0974130801902d1029609e81c68137023c002803301ee11440298083043a03bc02083b502de0e742b980bf0b7e01dc160403380a6020c10e808f013606cc052807d0432116c06f82a1085a010400280e901de17e40bb80e30322340c2ed81e903ce00cc69e863503de406c80c810f02a201dc0e740bf800a03a4077819109e60f4c0db40a580a608640478083043a0104052409b80a608640478083043a010404d807d014b001407480ef086a038a04dc0530542023c2168083043a010400282cd073609a407480ef02ee038c0f785db0d0e00cc3a682d3117e0d4413582be811f014c041821d000a03bc31a808e812306b40e182a6811f020c0208053000a03a406181ef053a05bc04780ed025a04cc77f86c91c661a1c1cd8091152e3b5c07b4091835a0b62047c05309d214d4002804101d2038c33980bd16be1b1c03e8033011e04d41a88a7b0e99023e1698c9504d60942042c041049d020e0298083000a021407b80530562021e10c8467000d021602982190172001c22d8124810708e414e80c30432014c00280e30ce608d405e407f842e1562036c6730179019600280ef03de01b407b4043800a03ba020c0650082014c0028673017a059c31a82090a6a03bc01980430301019610c805304260194034c0530a06419406190630466) (ReplayFast.packedGroup 6 0x5e00180090222092c20385250386036c02582830552057432e80bb0319000e00180488013000c07f8048800f000c0c380db01aa00440d181850bf600640264003800600140d94003801e00240158003000a19cc003821d00a6007c05e802506ba18f484880588013000c05a8005035a028400482290ab204b416582af0be9000e001800501420aac1414003801e00ac003800f000a02d406a81ed0056000c02d812d04520a1432f85930402407200ac057001d004e00780cd000d004607f80110a520a747bf807e80230a7407f804700fd003600680068017199c0224005803e000614d800100c618d4008800f004e004c051800b0a3205dc2fc800503ae007469485570065004e0318673017a18d4007806900a10046000809700c614640318001001e009c139829b03ee00bc00a80170026004428190790ae2082c0bd81a10446015410f8719175a19fc2dc400b84420182000c05900c619cc031800b0b7e02f401280310536003c016831f09ea06b400d802106e2010401c8721006a0ecc25e8065037a0004151403582061d140bb8e30806306b411080348043003c03180bd00160094010803f0062017a010c10700e617e400281d702ee3432005c0630ce6006c0378059017a002c31e8052801702f418f800f00c600b401b8c630f3a1e843c6872900420e1c2f581ad02ee02041108073038602340278065080a002a037c063005a19cc05e8059063e01041c3861b0e4500ee01d80bc80670834019403583860192019c0a31ee500c601880bd0c7e0c6c016802900a60d6c72a803500720164061872302b21d840198220806300c41ad8052806300c405e400d801a1232033c2350431019600682d680c3003404840318062086202dc00d0589015e14a82188097003424b40458a020862021c207043100f61bf82188073225410c4037847a086201aceaf043100ce72d8218805b0ad410c402b88ce0862013c46f043100962e082188043185410c401b843211bc00740198a52006a007c1ab001b0094010829b044a00341598085084e10ac76b840107360474316800f0b7e086405e825b08ea012a007c219053600940068085084e18b42018ed70856008405e800f08ea01842e08011008a340467181130212349a007c29b0c5a0a0c14d8025001a0214213862d017a0894200811d048e10ac133859908063b5c0108027006a17e40bb8037014601e46e9801f1e5a18e2006c219004a0a6c010800d001e00642ba81db034e087c38c8bad04b611d46e489c11b2d006610c8025004200340158043001e0a6c0b182250c5a189c019811d203a100478185e100320a0c01282190042003420580b900ae07f401c402b844a00b414d400f844a0a6c012800f005600b608e81db055d00ae012800f016a0864010800d01b20a6c10a8163044a16cc2da80630ce602f42fc83e71c3606b40168035093a137a00ec1d7000a020400e81770bf2348a012c0250042003410c40258536076c0128085014e0364000840b0c5a00cc031847b046607cc2fc8177005636642c8822b0db21b74255868b007a373410f901d0aea069a01ec5e90ba600f410f402b9b8636546e289c10b1e00aa02bc3270105015619381d0809f046c03e4019803201f2020c32700e900fe120807c807b0c9c14f4039864e03e2019c633053500960318557004a00cc119802100f6086423d817700da007c00684f10b8208c43c58761031201642a5805e8067009423d81770a65009623d8233004a155c0f981770bf23622012c27704f2071a011c06700b500860d980df0169006e1df80fd088d00060128001044217e401280010036155c110867302ee02f400f8059063e35c200dc001004a08cc145827d04520a0400d81a1033e09942b580210aae0712010c1bf1f8e3db414d401b8aae0732000c02500660004014801f0036055c0ce827d04ae072c1cd816b03ca01440bf829a803700a413e82571ee6006c10c825f0736008405e81c502d601040f2826900a10086018805e80370d440d2833300dd000600f804f004a09f41458229006601c400d8327000232946bb8d4300421a52000c03300e20004011854314ee05dc6134001809e009413e828b045200cc01c82b3089e000402c831900bd000603880011ada35046b7838700ca161c34a87210e4601540be86dd0e12064c72e871f048a171200dc03300e2006c01e84330047009413e828b04520a0412f825706160c0418684df0942126c14d803f004500f6027802504fa0a2c1148281006601c410c825f1ad232946bc8d771a8617fc2c38d7b0262341c0ef8057084203ac01e831f1a5a010405e404f804a08a4019801f00e20d44346804f04e501be4e18048809f0d4403781a51c063f9426887cd01120654027826701820a6c19d82ee80df1bfc03a406b8dfe01f2032c1c900b100b6094802c80670094145827d006500960128063850600ee316829a807308a41088038804b08a410c803b0422089c01c81c7014e0a7406d82c302860092030c1f9088500ee0d982b30432113c1cd803b08f619cc05e85c1009705dc11887510f1500ee2cc81f9052d00e60e380a70096055201bc0630211009613f8edf0571002612d80348007042c0034001845233640008cd717b62f6465880091982022410c85ff0c16336c66a80b70a56000c193832d004a))) (q (q (ReplayFast.packedGroup 3 0x5c131401d800a0074281801f004d00760108005004a0a74013821d00da030c02180528037010c278800700361d1c3b086bb003a3adc08280771ee5009e01080fb0202019c0364025800a00042ac8673043a02f407d80670201008600282b1043a016200fc29d000100760c4801e801f003c01e801e80373d7c007401997e2007a00bc465001d004e77a800e80130c7c00f40078056003a001c357003d000600f8001045206cc0018007014a0a12001c65f000e000c10b8282800f003c04380090366000c125801702a6004c003401780060024088824b0a4a070c0d980170166054404a828302b605740e0865d00c9) (ReplayFast.packedGroup 2 0xac40f9850302ee006a003c015002e00a40ce8005041e001c0098f89050618ac02e80230535001e0038005041e0032009c01302d6001404e81c4802f00540c381f9002e0f6a00ac049000a027c106820f1e95000600e8001005200543b281ed00a602040bb88be8003007411680bd0c5600a40288001000a)) (q (ReplayFast.packedGroup 1 0xe029800500c6000410b806d00120044125800300d6017c00780c28007000c005400180b200040028007043a418c14e80c3000a0874831829d00da) (ReplayFast.packedGroup 0 0x530006012401d80190001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25884 : (runProg 6 (evenMask 217) (s25884,get4 s25884 0) p25884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h26 h30 h64 h78 h84 h87 h92 h120 h122 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u122 Z3185 122) 126) 128)
  have u118 := (R u128 (R u126 (R u122 Z3195 122) 126) 128)
  have u110 := (R u128 (R u126 (R u122 Z3196 122) 126) 128)
  have good : Claims4 f s25884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4198 u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z764,(R (R (R Z5208 u22 22) u23 23) u87 87),Z764,Z764⟩,⟨(R u109 Z1924 109),Z6148,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2843⟩,⟨⟨(R Z165 u20 20),Z4592,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5461 u22 22),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2082,(R Z6660 u118 118),Z2082,Z2082⟩,Z3319⟩,⟨⟨Z341,(R Z4910 u78 78),Z341,Z341⟩,⟨Z1397,(R (R (R Z5571 u23 23) u87 87) u127 127),Z1397,Z1397⟩,⟨(R u107 Z2274 107),Z7022,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3557⟩,⟨⟨Z505,(R (R Z5069 u78 78) u120 120),Z505,Z505⟩,⟨(R u30 Z1627 30),Z5711,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2517 113),(R Z7383 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4370 u23 23) u26 26) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z824 u78 78),(R (R (R Z5234 u23 23) u87 87) u127 127),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1982,(R (R Z6278 u16 16) u118 118),Z1982,Z1982⟩,(R u126 (R u122 Z2973 122) 126)⟩,⟨⟨(R u84 Z186 84),(R Z4733 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1122,(R (R (R Z5513 u23 23) u26 26) u87 87),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3378⟩,⟨⟨Z372,(R Z4961 u22 22),Z372,Z372⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5595 u26 26),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 Z2319 109),(R Z7148 u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3614⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1768,(R Z5773 u127 127),Z1768,Z1768⟩,⟨(R u49 Z2576 49),(R Z7464 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4398 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z5265,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2032,Z6352,Z2032,Z2032⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z239 65),(R Z4806 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1239 84),(R (R (R Z5531 u23 23) u87 87) u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u43 Z2225 43),(R Z6808 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3454⟩,⟨⟨Z393,(R Z4981 u26 26),Z393,Z393⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z5618 u26 26),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7297 u16 16) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3672⟩,⟨⟨Z593,(R Z5130 u78 78),Z593,Z593⟩,⟨(R u107 Z1830 107),Z5840,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2645,Z7664,Z2645,Z2645⟩,(R Z4000 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4476,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z972 84),(R (R (R Z5423 u22 22) u23 23) u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2058,Z6452,Z2058,Z2058⟩,(R u128 (R u122 Z3090 122) 128)⟩,⟨⟨Z292,(R Z4829 u26 26),Z292,Z292⟩,⟨Z1304,(R (R Z5548 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R u65 Z437 65),(R Z5020 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1585,Z5665,Z1585,Z1585⟩,⟨(R u49 Z2495 49),(R (R Z7339 u16 16) u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3735⟩,⟨⟨(R u109 Z663 109),(R (R Z5153 u78 78) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z7812 u118 118),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4206,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z774,(R (R Z5221 u22 22) u127 127),Z774,Z774⟩,⟨Z1939,Z6182,Z1939,Z1939⟩,Z2850⟩,⟨⟨(R u84 Z173 84),(R Z4620 u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5477 u22 22) u120 120),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2090,(R Z6676 u118 118),Z2090,Z2090⟩,Z3325⟩,⟨⟨(R Z349 u87 87),(R (R Z4917 u78 78) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1401,(R (R (R Z5576 u23 23) u87 87) u127 127),Z1401,Z1401⟩,⟨(R u107 Z2278 107),(R Z7062 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3572⟩,⟨⟨Z509,(R (R Z5090 u22 22) u78 78),Z509,Z509⟩,⟨Z1659,Z5744,Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z7389 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4378 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z829 u78 78),(R Z5238 u26 26),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1994 u110 110) u118 118),Z6296,(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,(R u122 Z2982 122)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u94 94),(R (R (R (R Z5517 u23 23) u26 26) u87 87) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2178 u58 58),(R Z6774 u16 16),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3397⟩,⟨⟨(R Z379 u16 16),(R (R Z4968 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1467 30),(R Z5601 u26 26),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2326 109),Z7160,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1778,(R (R Z5785 u120 120) u127 127),Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R Z7483 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4403 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z922 84),Z5277,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2046,(R Z6410 u92 92),Z2046,Z2046⟩,(R u107 Z3045 107)⟩,⟨⟨Z262,(R (R Z4814 u23 23) u87 87),Z262,Z262⟩,⟨Z1254,(R (R Z5535 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u107 Z2229 107),Z6823,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3462⟩,⟨⟨Z397,(R (R Z4990 u26 26) u127 127),Z397,Z397⟩,⟨(R u30 (R (R Z1540 u22 22) u26 26) 30),(R Z5629 u26 26),(R u30 (R (R Z1540 u22 22) u26 26) 30),(R u30 (R (R Z1540 u22 22) u26 26) 30)⟩,⟨(R Z2456 u64 64),(R Z7308 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3684⟩,⟨⟨(R Z614 u92 92),(R (R Z5134 u78 78) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1847,(R (R Z5859 u120 120) u127 127),Z1847,Z1847⟩,⟨(R u84 Z2664 84),(R Z7674 u118 118),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4500 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1018 84),(R (R (R (R Z5427 u22 22) u23 23) u87 87) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2062,Z6472,Z2062,Z2062⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R Z4837 u26 26) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u122 Z1342 122),(R (R Z5554 u23 23) u87 87),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2246 43),(R Z6885 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3517⟩,⟨⟨Z455,(R Z5046 u127 127),Z455,Z455⟩,⟨Z1599,(R Z5671 u127 127),Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3760⟩,⟨⟨(R u30 Z691 30),(R Z5166 u78 78),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1879,Z6020,Z1879,Z1879⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7837 u118 118),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R (R Z5225 u23 23) u87 87),Z809,Z809⟩,⟨Z1962,(R Z6236 u16 16),Z1962,Z1962⟩,Z2859⟩,⟨⟨Z178,(R Z4648 u127 127),Z178,Z178⟩,⟨(R Z1068 u23 23),(R (R Z5498 u22 22) u127 127),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2098 u120 120),(R Z6715 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3337⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨(R Z1408 u92 92),(R (R (R Z5581 u23 23) u87 87) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2301 45),Z7079,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3582⟩,⟨⟨(R u43 Z519 43),(R (R Z5096 u22 22) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5757 u120 120),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2532 49),Z7412,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4383 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5244 u26 26),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2017,(R Z6312 u92 92),Z2017,Z2017⟩,(R u126 (R u122 Z2989 122) 126)⟩,⟨⟨(R u65 Z221 65),(R Z4761 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R Z5522 u23 23) u87 87),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u43 Z2212 43),(R Z6783 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3432⟩,⟨⟨Z383,(R (R Z4972 u23 23) u87 87),Z383,Z383⟩,⟨Z1480,(R Z5608 u26 26),Z1480,Z1480⟩,⟨(R u45 Z2333 45),(R (R Z7184 u16 16) u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3639⟩,⟨⟨Z573,(R (R Z5115 u26 26) u78 78),Z573,Z573⟩,⟨Z1782,Z5796,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z7540,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4409 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z5304,Z936,Z936⟩,⟨Z2050,Z6422,Z2050,Z2050⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R Z272 u22 22),(R (R Z4820 u23 23) u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1279 u26 26),(R (R Z5539 u23 23) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),(R Z6840 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3467⟩,⟨⟨Z402,Z5007,Z402,Z402⟩,⟨Z1572,(R Z5644 u26 26),Z1572,Z1572⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7324 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3710⟩,⟨⟨Z618,(R Z5139 u78 78),Z618,Z618⟩,⟨Z1858,(R Z5966 u16 16),Z1858,Z1858⟩,⟨(R Z2675 u120 120),(R Z7682 u118 118),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(R (R Z4066 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4562,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),(R Z5443 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2066,Z6484,Z2066,Z2066⟩,Z3237⟩,⟨⟨Z305,(R Z4872 u120 120),Z305,Z305⟩,⟨Z1360,(R (R Z5561 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u43 Z2250 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3524⟩,⟨⟨Z477,(R (R Z5060 u26 26) u78 78),Z477,Z477⟩,⟨(R Z1619 u87 87),(R Z5686 u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2509 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3764⟩,⟨⟨(R Z747 u16 16),(R (R Z5177 u78 78) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1886,Z6056,Z1886,Z1886⟩,(R Z2810 u23 23),(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4250 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,(R (R Z5229 u23 23) u87 87),Z813,Z813⟩,⟨Z1967,(R (R Z6256 u16 16) u92 92),Z1967,Z1967⟩,(R u49 Z2908 49)⟩,⟨⟨Z182,(R Z4692 u127 127),Z182,Z182⟩,⟨(R Z1089 u87 87),(R (R (R Z5509 u23 23) u26 26) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6738 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3353⟩,⟨⟨Z359,(R (R (R Z4952 u22 22) u23 23) u87 87),Z359,Z359⟩,⟨Z1419,(R Z5588 u26 26),Z1419,Z1419⟩,⟨(R u45 Z2309 45),Z7101,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3601⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5764 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7431,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4390 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5252,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2022,Z6332,Z2022,Z2022⟩,(R u122 Z2996 122)⟩,⟨⟨(R u65 Z231 65),(R (R Z4770 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5526 u23 23) u87 87),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u43 Z2221 43),Z6795,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3437⟩,⟨⟨Z388,(R (R Z4976 u23 23) u87 87),Z388,Z388⟩,⟨Z1506,(R Z5612 u26 26),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7275,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3654⟩,⟨⟨(R Z588 u16 16),(R (R Z5124 u26 26) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5806 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),Z7606,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4420 u23 23) u87 87) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),(R (R (R Z5419 u22 22) u23 23) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2054,(R Z6434 u118 118),Z2054,Z2054⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z283,(R (R (R Z4825 u23 23) u87 87) u127 127),Z283,Z283⟩,⟨Z1292,(R (R Z5544 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u107 Z2238 107),(R (R Z6844 u92 92) u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3493⟩,⟨⟨Z406,Z5013,Z406,Z406⟩,⟨Z1578,Z5653,Z1578,Z1578⟩,⟨(R Z2483 u110 110),(R (R Z7333 u16 16) u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3719⟩,⟨⟨(R u45 Z634 45),(R Z5145 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1864,(R Z5990 u92 92),Z1864,Z1864⟩,⟨(R u49 Z2694 49),Z7803,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨Z154,(R Z4574 u120 120),Z154,Z154⟩,⟨(R u84 Z1034 84),(R (R Z5453 u22 22) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2076,(R Z6614 u118 118),Z2076,Z2076⟩,(R u128 Z3309 128)⟩,⟨⟨Z330,(R Z4904 u78 78),Z330,Z330⟩,⟨Z1368,(R (R Z5566 u23 23) u87 87),Z1368,Z1368⟩,⟨(R u107 Z2270 107),Z6976,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3547⟩,⟨⟨Z495,(R Z5064 u78 78),Z495,Z495⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5697 u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2513 113),(R (R Z7373 u16 16) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3800⟩,⟨⟨Z751,(R (R Z5183 u78 78) u120 120),Z751,Z751⟩,⟨Z1890,Z6112,Z1890,Z1890⟩,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4174 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4200 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,(R Z5210 u22 22),Z767,Z767⟩,⟨(R u109 Z1925 109),(R Z6156 u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2844⟩,⟨⟨(R Z166 u20 20),Z4600,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5472 u22 22) u127 127),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2084,Z6661,Z2084,Z2084⟩,Z3320⟩,⟨⟨Z344,(R Z4913 u78 78),Z344,Z344⟩,⟨Z1398,(R (R Z5572 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u107 Z2275 107),Z7024,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3559⟩,⟨⟨(R Z506 u78 78),(R Z5070 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1630,Z5712,Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R (R Z7384 u16 16) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4372 u23 23) u26 26) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z825 u78 78),(R Z5235 u26 26),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1990 u110 110) u118 118),(R (R Z6280 u16 16) u118 118),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,(R u122 Z2975 122)⟩,⟨⟨(R u84 Z187 84),(R (R Z4737 u23 23) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,(R (R (R Z5514 u23 23) u26 26) u87 87),Z1124,Z1124⟩,⟨Z2155,(R (R Z6769 u16 16) u92 92),Z2155,Z2155⟩,Z3382⟩,⟨⟨(R Z375 u16 16),(R (R Z4962 u22 22) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5597 u26 26) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 Z2321 109),Z7149,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3616⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1770,(R Z5775 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z7465,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4400 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z5267 u127 127),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2035,Z6356,Z2035,Z2035⟩,(R u43 Z3019 43)⟩,⟨⟨Z244,(R Z4808 u22 22),Z244,Z244⟩,⟨Z1241,(R (R Z5532 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2226 107),Z6812,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3455⟩,⟨⟨Z394,(R Z4984 u26 26),Z394,Z394⟩,⟨(R (R Z1517 u94 94) u125 125),(R (R Z5621 u26 26) u120 120),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3675⟩,⟨⟨Z602,(R Z5131 u78 78),Z602,Z602⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R Z2651 u20 20),(R Z7669 u118 118),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4480,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R (R (R Z5424 u22 22) u23 23) u87 87),Z982,Z982⟩,⟨Z2059,(R Z6456 u92 92),Z2059,Z2059⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z294 u78 78),(R Z4830 u26 26),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1305,(R (R (R Z5550 u23 23) u87 87) u127 127),Z1305,Z1305⟩,⟨(R u43 Z2243 43),Z6869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3501⟩,⟨⟨(R u65 Z440 65),Z5029,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1588,Z5666,Z1588,Z1588⟩,⟨(R u49 Z2496 49),(R Z7340 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3756⟩,⟨⟨(R u109 Z664 109),(R (R Z5156 u78 78) u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1875,Z6007,Z1875,Z1875⟩,⟨(R Z2755 u62 62),Z7820,(R Z2755 u62 62),(R Z2755 u62 62)⟩,(R (R (R Z4135 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4208,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z775,(R (R (R Z5222 u23 23) u26 26) u87 87),Z775,Z775⟩,⟨Z1943,Z6188,Z1943,Z1943⟩,Z2852⟩,⟨⟨(R u84 Z175 84),(R Z4636 u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5489 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2093,Z6677,Z2093,Z2093⟩,Z3328⟩,⟨⟨(R Z350 u87 87),(R (R Z4920 u78 78) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1403,(R (R (R Z5577 u23 23) u87 87) u120 120),Z1403,Z1403⟩,⟨Z2294,(R Z7063 u16 16),Z2294,Z2294⟩,Z3575⟩,⟨⟨(R Z510 u78 78),(R (R Z5091 u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u128 Z1660 128),(R Z5747 u120 120),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2526 49),(R (R Z7392 u16 16) u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4380 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5239 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1995 u110 110) u118 118),Z6298,(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,(R u126 (R u122 Z2984 122) 126)⟩,⟨⟨(R u1 Z200 1),(R Z4757 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1143 u94 94) u118 118),(R (R (R Z5518 u23 23) u26 26) u87 87),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u122 Z2195 122),(R Z6776 u16 16),(R u122 Z2195 122),(R u122 Z2195 122)⟩,Z3399⟩,⟨⟨Z380,(R (R Z4969 u23 23) u87 87),Z380,Z380⟩,⟨(R u30 Z1468 30),(R (R Z5604 u26 26) u120 120),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R Z7178 u16 16) u92 92),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1779,Z5789,Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z7490,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4404 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z923 84),Z5278,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2047,(R Z6412 u92 92),Z2047,Z2047⟩,(R Z3047 u127 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z4815 u23 23) u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1275 u26 26),(R (R Z5536 u23 23) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2230 107),(R Z6829 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3463⟩,⟨⟨Z399,Z4991,Z399,Z399⟩,⟨(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62),(R (R Z5634 u26 26) u120 120),(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62),(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62)⟩,⟨(R Z2457 u16 16),(R Z7314 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3688⟩,⟨⟨(R Z615 u92 92),(R Z5135 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1850,(R Z5861 u127 127),Z1850,Z1850⟩,⟨(R u84 Z2669 84),Z7675,(R u84 Z2669 84),(R u84 Z2669 84)⟩,(R Z4036 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4512 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2063,(R Z6478 u118 118),Z2063,Z2063⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z299 u78 78),(R Z4855 u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u122 Z1343 122),(R (R (R Z5555 u23 23) u87 87) u120 120),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u43 Z2247 43),Z6895,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3519⟩,⟨⟨Z459,Z5048,Z459,Z459⟩,⟨Z1601,Z5673,Z1601,Z1601⟩,⟨(R u113 Z2506 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3761⟩,⟨⟨(R Z693 u16 16),(R (R Z5168 u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1882,(R Z6040 u16 16),Z1882,Z1882⟩,⟨Z2787,(R Z7843 u118 118),Z2787,Z2787⟩,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,(R (R Z5226 u23 23) u87 87),Z810,Z810⟩,⟨Z1964,(R Z6242 u16 16),Z1964,Z1964⟩,(R Z2861 u64 64)⟩,⟨⟨(R u84 Z179 84),Z4676,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,(R Z5500 u22 22),Z1076,Z1076⟩,⟨(R Z2099 u120 120),(R Z6721 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3341⟩,⟨⟨Z354,Z4931,Z354,Z354⟩,⟨(R Z1409 u92 92),(R (R (R (R Z5583 u23 23) u87 87) u120 120) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2306 45),(R Z7085 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3583⟩,⟨⟨(R u43 Z522 43),(R (R Z5097 u22 22) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5761,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7419 u118 118),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4384 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5246 u26 26) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2018,Z6318,Z2018,Z2018⟩,(R u126 (R u122 Z2990 122) 126)⟩,⟨⟨(R u65 Z225 65),(R (R Z4764 u78 78) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R (R Z5523 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2213 43),Z6787,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3433⟩,⟨⟨Z384,(R (R Z4973 u23 23) u87 87),Z384,Z384⟩,⟨Z1481,(R Z5609 u26 26),Z1481,Z1481⟩,⟨(R u45 Z2334 45),(R Z7185 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3641⟩,⟨⟨Z579,(R (R Z5116 u26 26) u78 78),Z579,Z579⟩,⟨Z1784,(R Z5798 u120 120),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z7542 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3885⟩⟩,⟨⟨⟨Z87,(R (R Z4411 u23 23) u87 87),Z87,Z87⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z5309 u120 120) u127 127),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z2051,Z6426,Z2051,Z2051⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R Z273 u22 22),(R (R Z4821 u23 23) u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1281,(R (R (R Z5541 u23 23) u87 87) u127 127),Z1281,Z1281⟩,⟨(R u107 Z2235 107),(R Z6841 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3488⟩,⟨⟨Z403,Z5009,Z403,Z403⟩,⟨Z1573,(R (R Z5647 u26 26) u120 120),Z1573,Z1573⟩,⟨(R u128 Z2478 128),(R Z7326 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3712⟩,⟨⟨(R u45 Z622 45),(R Z5140 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1859,Z5972,Z1859,Z1859⟩,⟨Z2681,(R Z7756 u92 92),Z2681,Z2681⟩,(R (R Z4068 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1027 84),(R Z5449 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2067,Z6504,Z2067,Z2067⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z309,Z4876,Z309,Z309⟩,⟨Z1361,(R (R (R Z5562 u23 23) u87 87) u120 120),Z1361,Z1361⟩,⟨(R u43 Z2251 43),(R Z6924 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3525⟩,⟨⟨(R Z484 u26 26),(R Z5061 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5687,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),(R Z7370 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩,⟨⟨(R Z748 u16 16),(R (R Z5179 u78 78) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1887,Z6070,Z1887,Z1887⟩,(R (R Z2834 u120 120) u127 127),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4252 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z820,(R (R Z5230 u23 23) u87 87),Z820,Z820⟩,⟨Z1969,(R Z6264 u16 16),Z1969,Z1969⟩,(R u49 Z2911 49)⟩,⟨⟨(R u84 Z183 84),(R Z4696 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1090 u87 87),(R (R (R Z5510 u23 23) u26 26) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6742,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3357⟩,⟨⟨Z360,(R Z4954 u22 22),Z360,Z360⟩,⟨Z1420,(R Z5589 u26 26),Z1420,Z1420⟩,⟨(R u45 Z2310 45),Z7112,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3602⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1731,(R Z5767 u127 127),Z1731,Z1731⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7440 u118 118),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4392 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,(R Z5257 u127 127),Z883,Z883⟩,⟨Z2025,(R Z6336 u118 118),Z2025,Z2025⟩,Z2999⟩,⟨⟨(R u65 Z232 65),(R Z4771 u26 26),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z5527 u23 23) u87 87),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨(R u43 Z2222 43),Z6800,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3439⟩,⟨⟨Z389,(R (R (R Z4978 u23 23) u87 87) u127 127),Z389,Z389⟩,⟨Z1509,(R (R Z5613 u26 26) u120 120),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7278,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3656⟩,⟨⟨Z589,(R (R (R Z5126 u26 26) u78 78) u127 127),Z589,Z589⟩,⟨(R u107 Z1819 107),(R Z5811 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z7607,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z3994 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4436 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z962 u23 23),(R (R (R Z5420 u22 22) u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2055,(R Z6436 u118 118),Z2055,Z2055⟩,(R u128 (R u122 Z3079 122) 128)⟩,⟨⟨Z285,(R Z4826 u26 26),Z285,Z285⟩,⟨Z1293,(R (R Z5545 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u107 Z2239 107),(R Z6845 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3495⟩,⟨⟨(R u1 Z414 1),Z5014,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1579,Z5654,Z1579,Z1579⟩,⟨(R u49 Z2490 49),(R Z7335 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3721⟩,⟨⟨(R u109 Z657 109),(R (R Z5147 u78 78) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1866,(R Z5992 u92 92),Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R Z7804 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨Z159,(R Z4576 u120 120),Z159,Z159⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5457 u22 22),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2077,(R Z6616 u118 118),Z2077,Z2077⟩,(R u128 (R (R Z3315 u120 120) u127 127) 128)⟩,⟨⟨Z331,(R (R (R Z4907 u23 23) u78 78) u87 87),Z331,Z331⟩,⟨Z1384,(R (R Z5567 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u107 Z2271 107),(R Z6995 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3550⟩,⟨⟨Z499,(R Z5065 u78 78),Z499,Z499⟩,⟨(R (R Z1624 u87 87) u127 127),Z5699,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),(R Z7374 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3810⟩,⟨⟨Z752,(R (R Z5187 u78 78) u120 120),Z752,Z752⟩,⟨(R u45 Z1892 45),Z6118,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z4176 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4202 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,(R Z5211 u22 22),Z772,Z772⟩,⟨(R u109 Z1930 109),Z6160,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2846⟩,⟨⟨(R Z167 u20 20),(R Z4608 u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z5474 u22 22),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2086,Z6662,Z2086,Z2086⟩,Z3322⟩,⟨⟨(R Z347 u87 87),(R Z4914 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1399,(R (R (R Z5573 u23 23) u87 87) u120 120),Z1399,Z1399⟩,⟨(R u107 Z2276 107),(R Z7056 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3560⟩,⟨⟨(R Z507 u78 78),(R (R Z5072 u78 78) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1636 30),(R Z5713 u120 120),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2521 113),(R Z7385 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4374 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z826 u78 78),(R Z5236 u26 26),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1991 u110 110),(R Z6282 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u126 (R u122 Z2978 122) 126)⟩,⟨⟨Z189,(R Z4738 u26 26),Z189,Z189⟩,⟨Z1127,(R (R (R Z5515 u23 23) u26 26) u87 87),Z1127,Z1127⟩,⟨(R Z2176 u58 58),(R Z6771 u16 16),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3392⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4966 u23 23) u26 26) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5598 u26 26),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 Z2322 109),Z7152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3617⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1772,(R Z5778 u127 127),Z1772,Z1772⟩,⟨(R u49 Z2588 49),(R Z7475 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4401 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z920 84),Z5271,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2043,Z6402,Z2043,Z2043⟩,(R u107 Z3035 107)⟩,⟨⟨Z247,(R (R Z4812 u22 22) u127 127),Z247,Z247⟩,⟨(R u84 Z1244 84),(R (R Z5533 u23 23) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u107 Z2227 107),(R Z6814 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3458⟩,⟨⟨Z395,(R (R Z4987 u26 26) u120 120),Z395,Z395⟩,⟨(R Z1518 u125 125),(R Z5622 u26 26),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3680⟩,⟨⟨(R Z612 u92 92),(R Z5132 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1837,(R Z5856 u127 127),Z1837,Z1837⟩,⟨(R Z2652 u20 20),Z7670,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4484,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u87 87),(R (R (R Z5425 u22 22) u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2060,Z6464,Z2060,Z2060⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z295 u78 78),(R Z4831 u26 26),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1306,(R (R Z5552 u23 23) u87 87),Z1306,Z1306⟩,⟨(R u43 Z2244 43),(R Z6870 u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3503⟩,⟨⟨(R u65 Z446 65),Z5042,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,Z5667,Z1591,Z1591⟩,⟨(R u49 Z2499 49),(R Z7345 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3758⟩,⟨⟨(R Z665 u78 78),(R Z5157 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7833 u118 118),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z776,(R (R Z5223 u23 23) u87 87),Z776,Z776⟩,⟨Z1955,(R Z6220 u118 118),Z1955,Z1955⟩,Z2853⟩,⟨⟨Z176,Z4638,Z176,Z176⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5493 u22 22) u127 127),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2096 u120 120),Z6680,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3333⟩,⟨⟨(R Z351 u87 87),(R (R Z4923 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1404,(R (R Z5578 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R Z7065 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3578⟩,⟨⟨(R Z511 u78 78),(R (R Z5093 u22 22) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u128 Z1661 128),(R Z5751 u127 127),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2528 49),Z7398,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4381 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5240 u26 26),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1996,Z6300,Z1996,Z1996⟩,(R u126 (R u122 Z2985 122) 126)⟩,⟨⟨(R u1 Z206 1),(R Z4759 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u127 127),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u122 Z2201 122),Z6779,(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3412⟩,⟨⟨Z381,(R (R Z4970 u23 23) u87 87),Z381,Z381⟩,⟨(R u30 Z1471 30),(R Z5605 u26 26),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2330 45),(R Z7180 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3633⟩,⟨⟨Z559,(R (R (R Z5112 u23 23) u78 78) u87 87),Z559,Z559⟩,⟨Z1780,(R Z5792 u120 120),Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7491 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4406 u23 23) u87 87) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z5284 u127 127),Z926,Z926⟩,⟨Z2048,Z6418,Z2048,Z2048⟩,Z3052⟩,⟨⟨(R Z270 u22 22),(R (R Z4816 u23 23) u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1276 u26 26),(R (R Z5537 u23 23) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2232 107),Z6833,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3464⟩,⟨⟨Z400,Z4996,Z400,Z400⟩,⟨(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62),(R Z5635 u26 26),(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62),(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7317 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3707⟩,⟨⟨(R Z616 u92 92),(R (R Z5137 u78 78) u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1853,(R Z5863 u120 120),Z1853,Z1853⟩,⟨(R u84 Z2670 84),(R Z7678 u118 118),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4556,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1021 84),(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2064,(R Z6480 u118 118),Z2064,Z2064⟩,(R Z3235 u64 64)⟩,⟨⟨Z300,Z4868,Z300,Z300⟩,⟨(R u122 Z1353 122),(R (R (R Z5558 u23 23) u87 87) u127 127),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u43 Z2248 43),(R Z6901 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3521⟩,⟨⟨Z466,(R (R Z5058 u22 22) u78 78),Z466,Z466⟩,⟨Z1604,(R Z5676 u120 120),Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3762⟩,⟨⟨Z724,(R Z5172 u78 78),Z724,Z724⟩,⟨Z1884,Z6044,Z1884,Z1884⟩,Z2792,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z5227 u23 23) u87 87),Z811,Z811⟩,⟨Z1965,(R Z6248 u16 16),Z1965,Z1965⟩,(R Z2865 u64 64)⟩,⟨⟨Z180,(R Z4680 u120 120),Z180,Z180⟩,⟨Z1077,(R (R Z5502 u22 22) u127 127),Z1077,Z1077⟩,⟨(R Z2100 u120 120),Z6725,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3351⟩,⟨⟨Z356,Z4932,Z356,Z356⟩,⟨(R Z1410 u92 92),(R (R (R Z5585 u23 23) u87 87) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2307 45),Z7089,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3585⟩,⟨⟨(R u43 Z525 43),(R (R Z5099 u22 22) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5762,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z7427,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4386 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5247,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2020,Z6320,Z2020,Z2020⟩,(R u126 (R u122 Z2991 122) 126)⟩,⟨⟨(R u65 Z226 65),(R Z4765 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,(R (R Z5524 u23 23) u87 87),Z1221,Z1221⟩,⟨(R u43 Z2214 43),(R Z6789 u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3434⟩,⟨⟨Z386,(R (R Z4974 u23 23) u87 87),Z386,Z386⟩,⟨Z1503,(R Z5610 u26 26),Z1503,Z1503⟩,⟨(R u45 Z2336 45),Z7267,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3652⟩,⟨⟨Z581,(R (R Z5117 u26 26) u78 78),Z581,Z581⟩,⟨(R u43 Z1789 43),(R Z5803 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7543,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3886⟩⟩,⟨⟨⟨Z88,(R (R Z4412 u23 23) u87 87),Z88,Z88⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5311 u127 127),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z2052,Z6430,Z2052,Z2052⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z276,(R (R (R Z4822 u23 23) u87 87) u120 120),Z276,Z276⟩,⟨Z1283,(R (R Z5542 u23 23) u87 87),Z1283,Z1283⟩,⟨(R u107 Z2236 107),(R Z6842 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3489⟩,⟨⟨Z404,(R Z5011 u127 127),Z404,Z404⟩,⟨Z1575,(R (R (R Z5649 u26 26) u120 120) u127 127),Z1575,Z1575⟩,⟨(R u128 Z2480 128),(R Z7327 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3715⟩,⟨⟨(R u45 Z628 45),(R Z5143 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1862,Z5978,Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z7797,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4084⟩⟩,⟨⟨⟨Z139,Z4570,Z139,Z139⟩,⟨(R u84 Z1028 84),(R (R Z5450 u22 22) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2068,(R Z6540 u92 92),Z2068,Z2068⟩,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨(R Z326 u23 23),(R Z4879 u120 120),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1362,(R (R Z5563 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u43 Z2252 43),(R Z6926 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3545⟩,⟨⟨Z488,(R Z5062 u78 78),Z488,Z488⟩,⟨(R Z1621 u127 127),(R Z5692 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2511 113),(R Z7371 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3794⟩,⟨⟨(R Z749 u16 16),(R Z5180 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1888,Z6072,Z1888,Z1888⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4314 u22 22) u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,(R (R (R Z5231 u23 23) u87 87) u120 120),Z821,Z821⟩,⟨Z1973,(R Z6266 u16 16),Z1973,Z1973⟩,(R u122 (R u113 Z2928 113) 122)⟩,⟨⟨(R u84 Z184 84),(R Z4708 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1091 u87 87),(R (R (R Z5511 u23 23) u26 26) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6745,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3372⟩,⟨⟨Z363,(R Z4955 u22 22),Z363,Z363⟩,⟨Z1423,(R Z5590 u26 26),Z1423,Z1423⟩,⟨(R u45 Z2311 45),(R Z7131 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3606⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1742,Z5768,Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z7462,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4394 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z5258,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z2026,Z6340,Z2026,Z2026⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R (R Z5528 u23 23) u87 87) u120 120),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨(R u43 Z2223 43),(R Z6802 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3451⟩,⟨⟨Z390,(R Z4979 u26 26),Z390,Z390⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5614 u26 26),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7280,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3660⟩,⟨⟨(R Z590 u16 16),(R Z5127 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5819 u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z7609,Z2626,Z2626⟩,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4456 u26 26) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z970 84),(R (R (R Z5421 u22 22) u23 23) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2056,Z6438,Z2056,Z2056⟩,(R u128 Z3083 128)⟩,⟨⟨Z286,(R Z4827 u26 26),Z286,Z286⟩,⟨Z1301,(R (R Z5546 u23 23) u87 87),Z1301,Z1301⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3496⟩,⟨⟨(R u1 Z420 1),Z5015,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1582,Z5660,Z1582,Z1582⟩,⟨(R u49 Z2491 49),(R Z7337 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3724⟩,⟨⟨(R u109 Z659 109),(R Z5150 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1867,Z5998,Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z7805,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4586 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z5458 u22 22),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2079,Z6620,Z2079,Z2079⟩,Z3317⟩,⟨⟨Z333,(R (R Z4908 u26 26) u78 78),Z333,Z333⟩,⟨Z1385,(R (R (R Z5568 u23 23) u87 87) u120 120),Z1385,Z1385⟩,⟨(R u107 Z2272 107),(R (R Z6997 u92 92) u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3553⟩,⟨⟨Z500,(R Z5067 u78 78),Z500,Z500⟩,⟨Z1625,(R Z5706 u127 127),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z7377 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3811⟩,⟨⟨Z753,(R (R (R Z5189 u78 78) u120 120) u127 127),Z753,Z753⟩,⟨(R u45 Z1904 45),Z6124,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2839 u87 87) u127 127),(R (R Z4186 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4204 u26 26),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z773,(R Z5219 u22 22),Z773,Z773⟩,⟨(R u109 Z1931 109),(R Z6170 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2847⟩,⟨⟨Z172,(R Z4618 u127 127),Z172,Z172⟩,⟨Z1042,(R Z5476 u22 22),Z1042,Z1042⟩,⟨Z2088,Z6664,Z2088,Z2088⟩,Z3324⟩,⟨⟨Z348,(R Z4916 u78 78),Z348,Z348⟩,⟨Z1400,(R (R Z5574 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u107 Z2277 107),(R Z7060 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3561⟩,⟨⟨(R Z508 u78 78),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5737 u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7388 u16 16) u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4376 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z827 u78 78),(R Z5237 u26 26),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1993 u110 110) u118 118),(R Z6284 u16 16),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,(R u126 (R u122 Z2979 122) 126)⟩,⟨⟨Z194,(R Z4751 u78 78),Z194,Z194⟩,⟨Z1133,(R (R (R Z5516 u23 23) u26 26) u87 87),Z1133,Z1133⟩,⟨Z2177,(R Z6773 u16 16),Z2177,Z2177⟩,Z3395⟩,⟨⟨(R Z378 u16 16),(R (R Z4967 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1466,(R Z5599 u26 26),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z7158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3618⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1775,(R Z5782 u127 127),Z1775,Z1775⟩,⟨(R u49 Z2590 49),Z7476,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4402 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z921 84),Z5272,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2044,Z6406,Z2044,Z2044⟩,(R u107 Z3041 107)⟩,⟨⟨Z258,(R (R (R Z4813 u23 23) u26 26) u87 87),Z258,Z258⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5534 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2228 107),(R Z6819 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3460⟩,⟨⟨Z396,(R Z4988 u26 26),Z396,Z396⟩,⟨(R u30 Z1522 30),(R (R Z5624 u26 26) u127 127),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2435,(R Z7304 u16 16),Z2435,Z2435⟩,Z3683⟩,⟨⟨Z613,(R Z5133 u78 78),Z613,Z613⟩,⟨Z1840,(R Z5857 u120 120),Z1840,Z1840⟩,⟨(R u84 Z2663 84),Z7673,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4492,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2061,Z6470,Z2061,Z2061⟩,(R u45 Z3121 45)⟩,⟨⟨Z296,(R (R Z4834 u26 26) u120 120),Z296,Z296⟩,⟨Z1341,(R (R Z5553 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u43 Z2245 43),Z6871,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3505⟩,⟨⟨(R u65 Z449 65),Z5044,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1597 u23 23),(R Z5668 u120 120),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u49 Z2502 49),(R Z7347 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3759⟩,⟨⟨(R u30 Z688 30),(R Z5162 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1877,(R Z6016 u118 118),Z1877,Z1877⟩,⟨(R Z2757 u22 22),Z7834,(R Z2757 u22 22),(R Z2757 u22 22)⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R (R Z5224 u23 23) u87 87),Z808,Z808⟩,⟨Z1960,(R Z6234 u16 16),Z1960,Z1960⟩,Z2856⟩,⟨⟨(R u84 Z177 84),Z4640,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1067 u22 22),(R Z5494 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2097,(R Z6692 u118 118),Z2097,Z2097⟩,Z3335⟩,⟨⟨(R Z352 u87 87),(R Z4924 u26 26),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1407 u92 92),(R (R (R Z5580 u23 23) u87 87) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2300 45),Z7076,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3581⟩,⟨⟨Z512,(R (R Z5095 u22 22) u78 78),Z512,Z512⟩,⟨(R u128 Z1671 128),Z5754,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u49 Z2529 49),Z7400,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R Z4382 u23 23) u87 87),Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5243 u26 26) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2006,Z6304,Z2006,Z2006⟩,(R u122 Z2988 122)⟩,⟨⟨(R u1 Z213 1),(R Z4760 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z5521 u23 23) u87 87),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R Z2203 u110 110),Z6782,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3417⟩,⟨⟨Z382,(R (R Z4971 u23 23) u87 87),Z382,Z382⟩,⟨(R u30 Z1475 30),(R (R Z5607 u26 26) u127 127),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2331 45),(R Z7182 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3637⟩,⟨⟨Z565,(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),Z565,Z565⟩,⟨Z1781,Z5793,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7528 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4408 u23 23) u87 87) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R Z5297 u127 127),Z934,Z934⟩,⟨Z2049,Z6420,Z2049,Z2049⟩,Z3061⟩,⟨⟨(R Z271 u22 22),(R (R Z4817 u23 23) u87 87),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1278 u26 26),(R (R (R Z5538 u23 23) u87 87) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2233 107),(R Z6835 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3465⟩,⟨⟨Z401,(R Z5001 u127 127),Z401,Z401⟩,⟨(R (R u30 (R (R Z1545 u22 22) u26 26) 30) u62 62),(R (R Z5642 u26 26) u127 127),(R (R u30 (R (R Z1545 u22 22) u26 26) 30) u62 62),(R (R u30 (R (R Z1545 u22 22) u26 26) 30) u62 62)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7321 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3708⟩,⟨⟨(R Z617 u92 92),(R Z5138 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1856,(R Z5867 u127 127),Z1856,Z1856⟩,⟨(R u84 Z2674 84),Z7679,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4560,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1022 84),(R (R Z5435 u22 22) u26 26),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2065,Z6482,Z2065,Z2065⟩,(R Z3236 u64 64)⟩,⟨⟨Z302,Z4869,Z302,Z302⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5560 u23 23) u87 87),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z6920 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3522⟩,⟨⟨Z472,(R (R (R Z5059 u23 23) u78 78) u87 87),Z472,Z472⟩,⟨Z1610,(R Z5679 u127 127),Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3763⟩,⟨⟨(R Z746 u16 16),(R (R Z5174 u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,Z2795,(R Z4162 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4240 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,(R (R Z5228 u23 23) u87 87),Z812,Z812⟩,⟨Z1966,(R (R Z6253 u16 16) u92 92),Z1966,Z1966⟩,(R Z2866 u64 64)⟩,⟨⟨(R u84 Z181 84),(R Z4690 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1078,(R (R Z5507 u22 22) u127 127),Z1078,Z1078⟩,⟨(R Z2101 u120 120),(R Z6732 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3352⟩,⟨⟨Z357,(R Z4936 u127 127),Z357,Z357⟩,⟨(R Z1411 u92 92),(R Z5587 u26 26),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2308 45),Z7092,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3598⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5101 u22 22) u78 78) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5763,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7428,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4388 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5251,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2021,Z6328,Z2021,Z2021⟩,(R u122 Z2992 122)⟩,⟨⟨(R u65 Z227 65),(R (R Z4767 u78 78) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R Z5525 u23 23) u87 87),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨(R u43 Z2216 43),Z6793,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3436⟩,⟨⟨Z387,(R (R (R Z4975 u23 23) u87 87) u120 120),Z387,Z387⟩,⟨Z1504,(R Z5611 u26 26),Z1504,Z1504⟩,⟨(R u45 Z2338 45),(R Z7268 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3653⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5123 u26 26) u78 78) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1815 107),Z5804,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z7584 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4418 u23 23) u87 87) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R (R (R Z5418 u22 22) u23 23) u26 26) u87 87),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2053,Z6432,Z2053,Z2053⟩,(R Z3077 u64 64)⟩,⟨⟨Z277,(R (R Z4823 u23 23) u87 87),Z277,Z277⟩,⟨Z1286,(R (R Z5543 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u107 Z2237 107),(R Z6843 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3491⟩,⟨⟨Z405,Z5012,Z405,Z405⟩,⟨Z1576,(R (R Z5651 u26 26) u127 127),Z1576,Z1576⟩,⟨(R u128 Z2481 128),(R Z7332 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3716⟩,⟨⟨(R u45 Z631 45),(R (R Z5144 u78 78) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1863,Z5984,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R Z7799 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4088⟩⟩,⟨⟨⟨Z141,Z4572,Z141,Z141⟩,⟨(R u84 Z1031 84),(R Z5451 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2069,(R Z6560 u92 92),Z2069,Z2069⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z328,(R Z4885 u120 120),Z328,Z328⟩,⟨Z1365,(R (R (R Z5565 u23 23) u87 87) u127 127),Z1365,Z1365⟩,⟨(R u107 Z2269 107),Z6940,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3546⟩,⟨⟨Z489,(R Z5063 u78 78),Z489,Z489⟩,⟨(R (R Z1622 u87 87) u127 127),Z5695,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),(R Z7372 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3795⟩,⟨⟨Z750,(R (R Z5182 u78 78) u127 127),Z750,Z750⟩,⟨Z1889,(R Z6108 u16 16),Z1889,Z1889⟩,(R (R Z2836 u87 87) u120 120),(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,(R (R Z5232 u23 23) u87 87),Z822,Z822⟩,⟨Z1976,(R Z6268 u16 16),Z1976,Z1976⟩,(R u113 Z2934 113)⟩,⟨⟨Z185,(R (R Z4720 u120 120) u127 127),Z185,Z185⟩,⟨(R Z1094 u87 87),(R (R (R Z5512 u23 23) u26 26) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3375⟩,⟨⟨Z365,(R Z4960 u22 22),Z365,Z365⟩,⟨Z1432,(R Z5591 u26 26),Z1432,Z1432⟩,⟨(R u45 Z2312 45),Z7146,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3613⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,(R Z5770 u120 120),Z1754,Z1754⟩,⟨Z2575,Z7463,Z2575,Z2575⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4396 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z5263,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z2028,Z6350,Z2028,Z2028⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z237 65),(R Z4804 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1238 84),(R (R Z5529 u23 23) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2224 43),Z6807,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3452⟩,⟨⟨Z392,(R Z4980 u26 26),Z392,Z392⟩,⟨(R (R Z1515 u94 94) u125 125),(R (R Z5616 u26 26) u127 127),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3671⟩,⟨⟨Z592,(R Z5128 u78 78),Z592,Z592⟩,⟨(R u107 Z1828 107),(R Z5839 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z7644 u92 92),Z2628,Z2628⟩,(R Z3998 u26 26)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4468 u26 26) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z971 84),(R (R (R Z5422 u22 22) u23 23) u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2057,Z6440,Z2057,Z2057⟩,(R u128 (R u122 Z3089 122) 128)⟩,⟨⟨Z289,(R Z4828 u26 26),Z289,Z289⟩,⟨Z1302,(R (R (R Z5547 u23 23) u87 87) u120 120),Z1302,Z1302⟩,⟨(R u107 Z2241 107),Z6860,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3498⟩,⟨⟨(R u65 Z434 65),(R Z5017 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1584,(R Z5662 u127 127),Z1584,Z1584⟩,⟨(R u49 Z2492 49),(R Z7338 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3733⟩,⟨⟨(R u109 Z660 109),(R Z5151 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1870,Z6005,Z1870,Z1870⟩,⟨(R u113 Z2726 113),(R Z7808 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4588 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1038 84),(R Z5459 u22 22),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2080,(R Z6640 u118 118),Z2080,Z2080⟩,Z3318⟩,⟨⟨Z335,(R Z4909 u78 78),Z335,Z335⟩,⟨Z1386,(R (R Z5569 u23 23) u87 87),Z1386,Z1386⟩,⟨(R u107 Z2273 107),(R Z6998 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3555⟩,⟨⟨Z501,(R Z5068 u78 78),Z501,Z501⟩,⟨(R u30 Z1626 30),Z5710,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2516 113),(R Z7380 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3813⟩,⟨⟨Z758,(R (R Z5191 u78 78) u127 127),Z758,Z758⟩,⟨(R u109 Z1918 109),Z6140,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2841,(R (R Z4188 u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25884 ok25884)
