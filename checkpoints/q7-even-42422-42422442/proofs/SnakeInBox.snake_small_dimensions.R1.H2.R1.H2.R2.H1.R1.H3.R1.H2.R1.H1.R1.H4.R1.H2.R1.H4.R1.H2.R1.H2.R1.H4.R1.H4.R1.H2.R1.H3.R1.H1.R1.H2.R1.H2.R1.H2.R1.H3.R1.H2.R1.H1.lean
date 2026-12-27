import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s33677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 8707908145663846449220) (lf 57349)) (node (lf 35737416622121) (lf 112163608428616) (lf 35737416622121) (lf 35737416622121)) (node (lf 100948774286038799349235726) (lf 7600977402648716738632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 828759092217905172) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1417349) (lf 14227767331) (lf 1417349) (lf 1417349)) (node (lf 101717107957927) (lf 8855274911780210950174) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 1004403882979688484) (lf 2023635) (lf 2023635)) (node (lf 136355885383892) (lf 8707691955289546227748) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 95119098552453) (lf 107214866972730) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244535) (lf 1008898683830009896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 639585917903945736) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 1071950177185005610) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111747322053) (lf 954863184882860086) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388457) (lf 8707745983091911983112) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 97861904072754) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1153055660998295662) (lf 1335443)) (node (lf 132504104607917) (lf 123159127523406) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 9371954907919625748556) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 1098979471933243412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 927828394254614662) (lf 1597564) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 122606955495466) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 1062939679261327396) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005875298439) (lf 1144024269602144328) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638307647519) (lf 100063880069166) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258149) (lf 6272640657369000624136) (lf 7047258149) (lf 7047258149)) (node (lf 9445881518900173848766) (lf 9003083058147849257002) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1053944578863022218) (lf 116559775957036) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503843527) (lf 9150485882748046737466) (lf 15503843527) (lf 15503843527)) (node (lf 7449960491) (lf 765690006005432334) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 855785089639366712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 139654083887216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 1080987064193646688) (lf 696403) (lf 696403)) (node (lf 141303419363505) (lf 140753863868436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546503) (lf 1144006675268616232) (lf 10671546503) (lf 10671546503)) (node (lf 1116998273120780456) (lf 774711497971826728) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056415) (lf 140752455073840) (lf 2056415) (lf 2056415)) (node (lf 136905641238745) (lf 801731997163995174) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112241161) (lf 1117015865977405536) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019871287689398) (lf 105561438289966) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9003074085041038983332) (lf 6789194527430081380360) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 1071953475719888944) (lf 3219847) (lf 3219847))) (node (node (lf 130303739125925) (lf 1015854) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258756) (lf 9372062984415078187066) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792429645) (lf 1044913185855340558) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408207) (lf 1098982770468175932) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110512261111941) (lf 1597486) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852204053) (lf 900806791724908574) (lf 7852204053) (lf 7852204053)) (node (lf 729159) (lf 1071979316391034894) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 792723698397610020) (lf 16846315699) (lf 16846315699))) (node (node (lf 12819095695) (lf 10939760686) (lf 12819095695) (lf 12819095695)) (node (lf 104466155454634) (lf 8265006128515753967656) (lf 104466155454634) (lf 104466155454634)) (node (lf 1827023) (lf 17180549180) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 792726998274670634) (lf 8389615675) (lf 8389615675))) (node (node (lf 97318121824393) (lf 100066161770526) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575601) (lf 1080987063388209198) (lf 12953575601) (lf 12953575601)) (node (lf 66528037642313) (lf 8560117987306438590472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 140749300170800) (lf 3522847) (lf 3522847))) (node (node (lf 34637770743847) (lf 113262180548666) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162635) (lf 8855365002464456196160) (lf 59928820162635) (lf 59928820162635)) (node (lf 1067481769849749676) (lf 1153051256509267982) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3375457) (lf 1099008059235991612) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1071984262045827152) (lf 1106053)) (node (lf 62126769446959) (lf 131954818023496) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405532717255) (lf 927851482723237960) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 1062946276330831892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 7379562407478526738462) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023623) (lf 1044957720103157796) (lf 2023623) (lf 2023623)) (node (lf 8121147495) (lf 882795691481989156) (lf 8121147495) (lf 8121147495))) (node (node (lf 1026915284316102818) (lf 954870336271843392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356211759) (lf 864785690750468140) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 74772159561736) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 9002866885365735079978) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (node (lf 125907571875973) (lf 9371954895824997842998) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803241) (lf 140746615816200) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 8707718984583891894322) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 131954281685164) (lf 139651802185806) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965263) (lf 8855446074954330406990) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 5369200660) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219401) (lf 107212987285534) (lf 5436219401) (lf 5436219401)) (node (lf 8120639543) (lf 927828392979054622) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 116010288382000) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 8781713118765142343716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322021408760414342) (lf 1117004870861127756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96111964126363120197550110) (lf 918836583665713198) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7852564549) (lf 7010510420318724866056) (lf 7852564549) (lf 7852564549)) (node (lf 141304358969537) (lf 828759092486406192) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 59926672416811) (lf 11543740460) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 918836586887086138) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 792711603769704462) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1062950674377605176) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 7852204083) (lf 756691601904173086) (lf 7852204083) (lf 7852204083)) (node (lf 1990867) (lf 1144050653250683000) (lf 1990867) (lf 1990867)) (node (lf 141303419314353) (lf 747687703466000420) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080595987) (lf 1116999921515298860) (lf 2080595987) (lf 2080595987)) (node (lf 136352328261800) (lf 927833887449923624) (lf 136352328261800) (lf 136352328261800)) (node (lf 137453853360330) (lf 1062972119954849848) (lf 137453853360330) (lf 137453853360330)) (node (lf 141303956185273) (lf 855775192826740774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338833158153) (lf 1117024662070427760) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 1117002666804314158) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 792708306576998408) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8707718983484380266544) (lf 3350935) (lf 3350935))) (node (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (node (lf 1044953874296258696) (lf 7822320312737077985344) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016382146554406048989228) (lf 140747018305550) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539279) (lf 1062957271447273532) (lf 3539279) (lf 3539279)))) (node (node (node (lf 109962438189190) (lf 13087719478) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852040213) (lf 86869740470302) (lf 7852040213) (lf 7852040213)) (node (lf 679959) (lf 116009885581332) (lf 679959) (lf 679959)) (node (lf 68727597867109) (lf 8560081973902582349860) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15101075615) (lf 918841538581725238) (lf 15101075615) (lf 15101075615)) (node (lf 1126004372998078634) (lf 8265042157312772997160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738600517712) (lf 140750239719486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816699) (lf 9002803834970951778346) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716705222821) (lf 112160789856286) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 1117024657037197358) (lf 141300197695665) (lf 141300197695665)) (node (lf 108807456308923179341512744) (lf 882780298319200264) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 8781713125362212110384) (lf 3309861) (lf 3309861))) (node (node (lf 61027123585067) (lf 136351925076026) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249052440094493458500) (lf 8855392024062220468288) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856897103) (lf 801730896981164052) (lf 62129856897103) (lf 62129856897103)) (node (lf 3490145) (lf 140753863868476) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 140753326932048) (lf 1597573)) (node (lf 7583703085) (lf 113263388508236) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770998051014) (lf 1080973870054113352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080995317913796814) (lf 97860561813524) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43433863667727) (lf 16107462768) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841239) (lf 8855301933377975222302) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 140752454975524) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1071946878650122276) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 107215269625920) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 8265060173910305767468) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925283) (lf 6567779555349635563528) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 1153029268155433002) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 90068884478223274941366282) (lf 139649252048936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 7527136375461634375738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063144) (lf 78070694445070) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522871) (lf 1153052358436831282) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 102816619585683) (lf 14228095060) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192781) (lf 9372062995410194464846) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 134148203708436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 1080971123556745246) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 8855446048566051340318) (lf 8120705081) (lf 8120705081)) (node (lf 761883) (lf 122607358312496) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 765703200144965670) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31338833174565) (lf 113260637421646) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117051) (lf 1144016568389681198) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241477) (lf 6789167505832317108232) (lf 15638241477) (lf 15638241477)) (node (lf 141303956250817) (lf 8707691961886615994416) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 33538393350181) (lf 12885426222) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 8265096210403906191418) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 1153018271159943182) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 8707908139066776682552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (node (lf 3422855189) (lf 9150341752166807830558) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632900) (lf 950360685572194312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837104) (lf 765702100633337892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 34636696870935) (lf 102265520603182) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064487979) (lf 92367298609192) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820749) (lf 14965932092) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812360888) (lf 1062940778772791334) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57728186064937) (lf 136350381604984) (lf 57728186064937) (lf 57728186064937)) (node (lf 11806208975238779568176) (lf 1008918473160097838) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 6789203534629336137736) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 882802289357127728) (lf 3408145) (lf 3408145))) (node (node (lf 34637904994347) (lf 123157516910646) (lf 34637904994347) (lf 34637904994347)) (node (lf 7181295691) (lf 900825486912454720) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823949) (lf 1153025967741452302) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424597) (lf 129749620490300) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1171595) (lf 13087752250) (lf 1171595) (lf 1171595)) (node (lf 34638441930803) (lf 8264961087021922041886) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 129756532932628) (lf 974871) (lf 974871)) (node (lf 8389566549) (lf 6789203550022498926628) (lf 8389566549) (lf 8389566549))) (node (node (lf 319523) (lf 107214598537270) (lf 319523) (lf 319523)) (node (lf 4094124077) (lf 8855355982071061905448) (lf 4094124077) (lf 4094124077)) (node (lf 17248821465) (lf 1062977069569114216) (lf 17248821465) (lf 17248821465)) (node (lf 68727329366077) (lf 1153019372550635562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128105521160357) (lf 131951999451166) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 7084387493895012302902) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 1071931485487333384) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 1153052358302613552) (lf 3227943) (lf 3227943))) (node (node (lf 61026049777679) (lf 112163071557696) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 1008911877969543232) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856700463) (lf 1062939679260966932) (lf 62129856700463) (lf 62129856700463)) (node (lf 3195235) (lf 1044939574134571070) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1153051262549065832) (lf 1597575)) (node (lf 7583834161) (lf 136353133035596) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 8265069198701746569292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 101159096746004) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 16644333688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925158) (lf 8265042151815214858270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1004399485335765034) (lf 6510288969) (lf 6510288969)) (node (lf 16712130743) (lf 8707718976887310499876) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811084653856798556166) (lf 1008916280780783688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 837769590141796398) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 738665111048454152) (lf 1876069) (lf 1876069)) (node (lf 140204310388927) (lf 8707908131370195288106) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 837764100167843978) (lf 105564659515436) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302198343) (lf 9150449853951027707962) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052578913616040) (lf 8707601871202370748430) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506491) (lf 1062950674377441336) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 837769598262853778) (lf 15033401440) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 9371954912317672259668) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 17180524564) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 92369915854888) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 9372026940224896368670) (lf 136902151184567) (lf 136902151184567)) (node (lf 614427) (lf 1062972119417978928) (lf 614427) (lf 614427)) (node (lf 136905775456441) (lf 7010555472807673069606) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866551) (lf 954868679756480558) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676901) (lf 765686708812726280) (lf 15906676901) (lf 15906676901)) (node (lf 1157564758855778496) (lf 882802288551755824) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 97318390292645) (lf 14227767342) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 9371954898024021098554) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478797) (lf 1153022669206519822) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424585) (lf 1153055657374416952) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (node (lf 4094107669) (lf 9371720695450234617886) (lf 4094107669) (lf 4094107669)) (node (lf 118761551708356) (lf 1062965519663857672) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577896691) (lf 8707628904894762926116) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777367054) (lf 112163272884270) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 7379562412976084877352) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 129757338239036) (lf 778319) (lf 778319)) (node (lf 9445854496202495295672) (lf 6789194546121779052586) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101716168335525) (lf 139651063988348) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187618913452080) (lf 113258019799086) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9076870068535266164902) (lf 828737102253850632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 1044931877553176624) (lf 3408159) (lf 3408159))) (node (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 9150503900445091135552) (lf 13893197963) (lf 13893197963)) (node (lf 1080994218402152652) (lf 1071934784022380558) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359067) (lf 1062977062656868412) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624270987) (lf 13690830883) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 7084387480700872769566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 1004396186398179364) (lf 1777863) (lf 1777863)) (node (lf 136355885498596) (lf 1153019372147982372) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 9371873823335123632168) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 140753327874156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050138345532) (lf 882798990016872490) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128104984289417) (lf 94569274638376) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 855758701360300040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195179) (lf 8707691962986127622194) (lf 3195179) (lf 3195179))) (node (node (lf 91277957943850287122137102) (lf 131954281152576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129756131049668) (lf 9372026958916594040896) (lf 129756131049668) (lf 129756131049668)) (node (lf 110620845065368920025317422) (lf 792726996127137812) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3211625) (lf 1153055657777070142) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 9003074065242245660740) (lf 90117)) (node (lf 3288719401) (lf 113263120072776) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 8265060189303468556360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 96761050169364) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1679493) (lf 14227767363) (lf 1679493) (lf 1679493)) (node (lf 135802102669491) (lf 9150422816960100646942) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728663) (lf 116009483075620) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 9002839860469435924516) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 1144021520219095098) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244527) (lf 9371954888128416448552) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876131) (lf 639585919246123016) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 1098971775351881770) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907840344261) (lf 9371900852629469298742) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899561) (lf 1044909887320621064) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178801) (lf 1062947375842558002) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 132504104607913) (lf 131955220676686) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465225) (lf 1080976069077368908) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 140749836845076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288457225) (lf 17046986878) (lf 3288457225) (lf 3288457225)) (node (lf 1515577) (lf 918821193724297246) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 1062965521945559082) (lf 16711885013) (lf 16711885013)) (node (lf 16577781943) (lf 140748494864420) (lf 16577781943) (lf 16577781943))) (node (node (lf 819747502366670982) (lf 1008918477656555596) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216672815) (lf 1144014369366392878) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852630117) (lf 6494001586253917896712) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 6789203556619568693296) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 900822188377571386) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 7010528438015769264142) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 9002866893062316474424) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 4094107699) (lf 16644014200) (lf 4094107699) (lf 4094107699)) (node (lf 942163) (lf 9372026976508780085344) (lf 942163) (lf 942163)) (node (lf 141303419347177) (lf 6494001601647080685604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282224791) (lf 1144021519011135528) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 837761893560336424) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728715) (lf 950363986925699122) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 828753594928267302) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31339370061861) (lf 123156242071648) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019871287689374) (lf 1144019866924613678) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7449944167) (lf 792708305234821128) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 1098975073886765104) (lf 3227907) (lf 3227907))) (node (node (lf 15906218155) (lf 17046683694) (lf 15906218155) (lf 15906218155)) (node (lf 972888033719779464) (lf 1144016568390221882) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792429613) (lf 1062927584633257998) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440975) (lf 140750239547452) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92368171745412) (lf 12214255651) (lf 92368171745412) (lf 92368171745412)) (node (lf 4093943829) (lf 918821190502826014) (lf 4093943829) (lf 4093943829)) (node (lf 974937) (lf 140747018493966) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 7010555471708161441828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552427150) (lf 13087244334) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 137451705688242) (lf 8855301938875533361192) (lf 137451705688242) (lf 137451705688242)) (node (lf 2089183) (lf 17181597756) (lf 2089183) (lf 2089183)) (node (lf 8523833403) (lf 8560081977201117233194) (lf 8523833403) (lf 8523833403))) (node (node (lf 128104984289447) (lf 102265185058846) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 1117015860944044078) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642281) (lf 8707691939896383438856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 8707908134668730171440) (lf 3178789) (lf 3178789))) (node (node (lf 25841409253391) (lf 116560715481146) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 9150512907644345892928) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994217999302828) (lf 1153052356020912142) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408225) (lf 140753326932028) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 140753058463824) (lf 1138821)) (node (lf 7583703087) (lf 136352864600136) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 9371900862525073948744) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 1098975073886666772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3154370575) (lf 15033172035) (lf 3154370575) (lf 3154370575)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 1062965521542905892) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 90165322678308) (lf 8121147447) (lf 8121147447))) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 927836086473179180) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515)) (node (lf 141304358985975) (lf 1153025969620500522) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 32438747504683) (lf 123156577386536) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377247941) (lf 9372062982216054931510) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789159081) (lf 8707908112678497615880) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408183) (lf 1153025970157371442) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 131954281685160) (lf 123159530176596) (lf 131954281685160) (lf 131954281685160)) (node (lf 53331750395977) (lf 9150593980134220103758) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 127550328635412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 149538950479886) (lf 878304192522305566) (lf 149538950479886) (lf 149538950479886)) (node (lf 35737953558569) (lf 9371873817837565493278) (lf 35737953558569) (lf 35737953558569)) (node (lf 1117015867454554312) (lf 122607358148656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 13872496543863466164312) (lf 1153051257985663012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1035927981061849222) (lf 112161125793868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 96114251527134608856891438) (lf 1008908577555300398) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6778560549) (lf 747672310303211528) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904033) (lf 7010591507102250238000) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 33538124898341) (lf 139649520484396) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 9371864826031473524794) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 7010555459613533536270) (lf 16846282987) (lf 16846282987)) (node (lf 3522881) (lf 1071957873766563896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 4094058533) (lf 6862945487022662680606) (lf 4094058533) (lf 4094058533)) (node (lf 1728659) (lf 1004392885984198664) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 8560036937906308562980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2080595979) (lf 1144021519279570988) (lf 2080595979) (lf 2080595979)) (node (lf 1531963) (lf 1008898681950552104) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 116011227922492) (lf 6510321749) (lf 6510321749)) (node (lf 141303956054201) (lf 882796790993616934) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 57728185999397) (lf 131952335093872) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356260921) (lf 109959484866606) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 8781505959779352690736) (lf 3514795) (lf 3514795))) (node (node (lf 15906218149) (lf 112162400469046) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874296242312) (lf 8265042170506912530496) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873101) (lf 855761999895183374) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293521) (lf 1071964470836232252) (lf 3293521) (lf 3293521)))) (node (node (node (lf 109962438189188) (lf 12482723875) (lf 109962438189188) (lf 109962438189188)) (node (lf 11363716799950966112292) (lf 1144001175226794014) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 778263) (lf 122607894986772) (lf 778263) (lf 778263)) (node (lf 68727597867093) (lf 8707655926492527198244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843393) (lf 1008906383028650038) (lf 1843393) (lf 1843393)) (node (lf 4362575931) (lf 9371846801737359360040) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457348696) (lf 1062965523690389572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846315707) (lf 1153018273038991402) (lf 16846315707) (lf 16846315707))) (node (node (lf 97318121808009) (lf 113260301500446) (lf 97318121808009) (lf 97318121808009)) (node (lf 17248559289) (lf 131949717749806) (lf 17248559289) (lf 17248559289)) (node (lf 108807751456828358694338600) (lf 74772159889416) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 9003074054247129382960) (lf 3326245) (lf 3326245))) (node (node (lf 61026049810447) (lf 12483264570) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124497688531386436) (lf 9150539929242110165056) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856897071) (lf 828752495148040212) (lf 62129856897071) (lf 62129856897071)) (node (lf 3514795) (lf 882809985938522174) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 140753461166160) (lf 1138823)) (node (lf 4362477609) (lf 116561923440716) (lf 4362477609) (lf 4362477609)) (node (lf 999912930287337614) (lf 1117002667073142856) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1144046262788374734) (lf 97861903990804) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124955787) (lf 16107044931) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322675) (lf 9150449838557864919070) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 1004399485067329574) (lf 6510288981) (lf 6510288981)) (node (lf 16712130803) (lf 1098968476816998436) (lf 16712130803) (lf 16712130803))) (node (node (lf 30239724216359) (lf 1144019866924613667) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956063) (lf 8855355984270085161004) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 6789140484234552836104) (lf 1990851) (lf 1990851)) (node (lf 141304358953151) (lf 1044928579018293290) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 90068884532266470469812234) (lf 11543101484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 7822284280641524072506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 6272631653468280750094) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 1153055656971763762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 133603213631667) (lf 139652204838996) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 1144027563506499662) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 17180360724) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 115460667523219) (lf 89620801880094) (lf 115460667523219) (lf 115460667523219)) (node (lf 8120639529) (lf 9150593953745941037086) (lf 8120639529) (lf 8120639529)) (node (lf 680011) (lf 1044951123838697520) (lf 680011) (lf 680011)) (node (lf 141303956300021) (lf 8707628905994274553894) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 22542605918217) (lf 113262784905294) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117047) (lf 900825483422728238) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241445) (lf 765686707470549000) (lf 15638241445) (lf 15638241445)) (node (lf 141303419248833) (lf 8781478938181588418608) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 59926672416805) (lf 13422362670) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 954865383906115642) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 828740400788733966) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 8781713129760258621496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (node (lf 7852154917) (lf 756691607138664478) (lf 7852154917) (lf 7852154917)) (node (lf 102762089264516544363790356) (lf 1004403881100640264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731804336) (lf 7010528450110397169700) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10551960965571011592206) (lf 107214866432046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576115755) (lf 1144006672784932904) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 127557509644348) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302812229816) (lf 1071947978161750054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727649128457) (lf 136352529088632) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047702584) (lf 1080976068271767598) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 801715504489578504) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 8560172052492199690288) (lf 3457297) (lf 3457297))) (node (node (lf 26941189349391) (lf 131953610063926) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893214411) (lf 9371846814931498893376) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823917) (lf 882783597659455502) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490133) (lf 130849266335804) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1400971) (lf 12886237248) (lf 1400971) (lf 1400971)) (node (lf 34638441930791) (lf 9150404802561591132190) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038938879508502) (lf 17181696020) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320661) (lf 801730897652367396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 352291) (lf 1144021519950659638) (lf 352291) (lf 352291)) (node (lf 8389107771) (lf 9371864816135868874792) (lf 8389107771) (lf 8389107771)) (node (lf 140752589668568) (lf 1099008065611399276) (lf 140752589668568) (lf 140752589668568)) (node (lf 14020088513050675347548) (lf 828755793951522858) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447385737) (lf 136350046027806) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 7822257256844736544822) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 1098953083654209544) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309863) (lf 1153055656837546032) (lf 3309863) (lf 3309863))) (node (node (lf 61027123585039) (lf 113262583201856) (lf 61027123585039) (lf 61027123585039)) (node (lf 13758980293) (lf 9371954901322555981888) (lf 13758980293) (lf 13758980293)) (node (lf 69826438094895) (lf 1098968476816801812) (lf 69826438094895) (lf 69826438094895)) (node (lf 3228003) (lf 140750239694910) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1153052362060709992) (lf 1204363)) (node (lf 91882494649641645491191848) (lf 13691224140) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 44535523156041) (lf 8855365009061525962828) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 855785088431357972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 16643981379) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925142) (lf 8855337962174994251806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 950357389318963242) (lf 8120967257) (lf 8120967257)) (node (lf 17114783987) (lf 882795692287361060) (lf 17114783987) (lf 17114783987))) (node (node (lf 88859811120682653817520134) (lf 1080973874818842696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576082975) (lf 864791188308672558) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106334) (lf 8781713122063677227050) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1053944578930204834) (lf 109962706092076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893181639) (lf 864793391358541882) (lf 13893181639) (lf 13893181639)) (node (lf 7449976939) (lf 747675607495917582) (lf 7449976939) (lf 7449976939)) (node (lf 3211583) (lf 1071957873766400056) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 1089973376620322978) (lf 139653010145376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965257) (lf 1117009264142909524) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107185) (lf 1099005860212703252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691241495) (lf 837761900606865448) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297257) (lf 1116979577328959518) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007643) (lf 1098994319367241776) (lf 1007643) (lf 1007643)) (node (lf 141303956283625) (lf 792724799251415078) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57727649128487) (lf 116561319788628) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866527) (lf 1008911876090232878) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 8560054936911655288840) (lf 16443547845) (lf 16443547845)) (node (lf 1157564758318907584) (lf 96762392444976) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11879686315) (lf 15033172014) (lf 11879686315) (lf 11879686315)) (node (lf 119310502109321) (lf 1080966173472718906) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 855761998687207438) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391821) (lf 104458973855804) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899282953) (lf 11544059948) (lf 4899282953) (lf 4899282953)) (node (lf 7852236857) (lf 819741997224280094) (lf 7852236857) (lf 7852236857)) (node (lf 134154915848402) (lf 950360685974847502) (lf 134154915848402) (lf 134154915848402)) (node (lf 16846332147) (lf 8781415881189735350308) (lf 16846332147) (lf 16846332147))) (node (node (lf 86441664369572064459407374) (lf 116561319460910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610995) (lf 7527136365566029725736) (lf 138001528610995) (lf 138001528610995)) (node (lf 1040479) (lf 130856044576828) (lf 1040479) (lf 1040479)) (node (lf 2056315) (lf 792726996932493354) (lf 2056315) (lf 2056315))) (node (node (lf 92919941079177) (lf 92369580261406) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691389105) (lf 1008922871206674478) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 7010591485112017682440) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1062946276331094064) (lf 3440927) (lf 3440927))) (node (node (lf 61026184060967) (lf 105565599039546) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634004080183119200394) (lf 918839885421969472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152620) (lf 1098956382189256718) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391835) (lf 1071984262045827132) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624500363) (lf 13690830915) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 7527109338470707314718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 950356289404665892) (lf 2023641) (lf 2023641)) (node (lf 136355885498580) (lf 828752495416639524) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1466531) (lf 1080971125435793466) (lf 1466531) (lf 1466531)) (node (lf 68723839311917) (lf 8855392010868080934952) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 140753462091886) (lf 1892581) (lf 1892581)) (node (lf 114852565098911132447113276) (lf 93463857561642) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128105521160329) (lf 11274666024) (lf 128105521160329) (lf 128105521160329)) (node (lf 46734412161093) (lf 9371810780636921724982) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608430249) (lf 8560145008904202862600) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244331) (lf 9002839868166017318962) (lf 3244331) (lf 3244331))) (node (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1116998269026631744) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 93462515236884) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3228009) (lf 1062957271447371844) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 1153055658179723332) (lf 90119)) (node (lf 62125695688745) (lf 116561655005256) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929432590) (lf 8855355999663247949896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 855780690384781332) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1679533) (lf 14228676692) (lf 1679533) (lf 1679533)) (node (lf 105015777091751) (lf 837756400431480862) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827015) (lf 122606552842276) (lf 1827015) (lf 1827015)) (node (lf 8121147507) (lf 1153022670682914852) (lf 8121147507) (lf 8121147507))) (node (node (lf 125905424130181) (lf 900827140743299136) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244511) (lf 9372026945722454507560) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 8559928836122088685576) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 140748897353770) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8560118009301034123400) (lf 112161460944936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125908377215173) (lf 9150593966940080570422) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 1062924286098538504) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244337) (lf 1098976173398392882) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995944616) (lf 136353267253326) (lf 105564995944616) (lf 105564995944616)) (node (lf 62128917192783) (lf 1144026463994871884) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 104457765879828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435940873) (lf 17047249022) (lf 5435940873) (lf 5435940873)) (node (lf 4362543159) (lf 9371864810638310735902) (lf 4362543159) (lf 4362543159)) (node (lf 15101272265) (lf 140752455024682) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363702) (lf 8707908128071660404772) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1035927981128999074) (lf 1008918479804039244) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216672799) (lf 864793387331960878) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693637) (lf 6789149491433807593480) (lf 7315693637) (lf 7315693637)) (node (lf 141304358969585) (lf 801737494722134064) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 26941055131685) (lf 131952938975276) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 765690007347609614) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 8707746009480191049784) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 3825623077) (lf 139654620758136) (lf 3825623077) (lf 3825623077)) (node (lf 1745107) (lf 1117015861212676192) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 6789149506826970382372) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 107213926809644) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 864783491727212584) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056403) (lf 116010825252920) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 828753596270444582) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26940786647049) (lf 123158389555296) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019871287656606) (lf 1008916274136809518) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047274535) (lf 7010555456314998652936) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 140749300006960) (lf 3252619) (lf 3252619))) (node (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (node (lf 1044945627757707400) (lf 7527172407557188288576) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 1071934784022216718) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457359) (lf 107757508788284) (lf 3457359) (lf 3457359)))) (node (node (node (lf 109960357789828) (lf 12215148598) (lf 109960357789828) (lf 109960357789828)) (node (lf 7852236837) (lf 1008893184392413214) (lf 7852236837) (lf 7852236837)) (node (lf 729111) (lf 116009482878996) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 7231916400593078714404) (lf 2007157) (lf 2007157))) (node (node (lf 1581215) (lf 139651063988270) (lf 1581215) (lf 1581215)) (node (lf 137451705688234) (lf 864783495753891880) (lf 137451705688234) (lf 137451705688234)) (node (lf 1826975) (lf 17180647484) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 8707655929791062081578) (lf 17114816755) (lf 17114816755))) (node (node (lf 101716168335497) (lf 105563719991326) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559295) (lf 123153624596526) (lf 17248559295) (lf 17248559295)) (node (lf 66527500509225) (lf 8781478916191355863048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 8781695110963702595632) (lf 3195173) (lf 3195173))) (node (node (lf 61026049810471) (lf 123157785346106) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 927847084676726848) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1153055654555844622) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 1099009158747635772) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1071986461069115472) (lf 1204357)) (node (lf 3288703017) (lf 13422788680) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 8855446071655795523656) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 140749299908628) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301854223) (lf 15033983072) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669479) (lf 7600923336363444011038) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 1062972118612672548) (lf 2023575) (lf 2023575)) (node (lf 7986896951) (lf 1044925280483246116) (lf 7986896951) (lf 7986896951))) (node (node (lf 1026913085091496068) (lf 1080971125838446656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956087) (lf 8264979109117012951084) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 6272631650169745866760) (lf 1990891) (lf 1990891)) (node (lf 141304358985967) (lf 882798990822244394) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 90067113590792198824411146) (lf 136350717116456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172896167502018) (lf 1144014369366966326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835670185) (lf 1153051256106614792) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424567) (lf 140749434388530) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9371954909019137376334) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 129749620326420) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1225023082331226120) (lf 918841536971112478) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 66524816023607) (lf 9150539910550412492830) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 950367285326413872) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 1153052357497307172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1384489) (lf 112163273277516) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 1116994970222805038) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 828759093828583472) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 59926403964965) (lf 12214255662) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 8265069188806141919290) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 792711605111881742) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1098979471933440056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 4094058517) (lf 7600815249972386922526) (lf 4094058517) (lf 4094058517)) (node (lf 1744981) (lf 950356287525617672) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 6494019616045590200356) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3959676955) (lf 100066497314862) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399027) (lf 1080956277062221864) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321741) (lf 116011630624828) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 91264834306086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727112224777) (lf 131954482577520) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260913) (lf 1144024264971190318) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 9002866888664269963312) (lf 3293449) (lf 3293449))) (node (node (lf 1062946280693907620) (lf 113261912113206) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1663051) (lf 8855337980866691924032) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 8781505941087655018510) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375445) (lf 140750642249788) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2885804043) (lf 12483584058) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950966112276) (lf 6863008537417445982238) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 974919) (lf 14160461844) (lf 974919) (lf 974919)) (node (lf 8389599349) (lf 8781442902787499622436) (lf 8389599349) (lf 8389599349))) (node (node (lf 15033958558) (lf 1008913531129298998) (lf 15033958558) (lf 15033958558)) (node (lf 35738222026797) (lf 7600977385056530694184) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401457348688) (lf 134154579509328) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16846250171) (lf 801734196187250730) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104984289445) (lf 116558836432926) (lf 128104984289445) (lf 128104984289445)) (node (lf 17248559281) (lf 1144050653250650158) (lf 17248559281) (lf 17248559281)) (node (lf 108807751488355205487591464) (lf 1044909887320457224) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 1153051258790969392) (lf 3162407) (lf 3162407))) (node (node (lf 34637770711055) (lf 139650460008506) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802504266) (lf 954868682440998976) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574799) (lf 90163980304404) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539297) (lf 8560172060188781084734) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 140753863868496) (lf 1204359)) (node (lf 62126769446953) (lf 123158993305676) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071978770998050958) (lf 9372062992111659581512) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1144046262788341966) (lf 1098976173398310932) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113810124955783) (lf 16107724912) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617327796375) (lf 864777998195752990) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 1004403883113906214) (lf 5973385289) (lf 5973385289)) (node (lf 17114800375) (lf 140748494700580) (lf 17114800375) (lf 17114800375))) (node (node (lf 88858040197222780681601030) (lf 1144019866924638272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 8855446056262632734764) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990819) (lf 738665109706276872) (lf 1990819) (lf 1990819)) (node (lf 141304358887615) (lf 1062942977796210730) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815948431499) (lf 100067101294636) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670172895966150788) (lf 8265006138411358617658) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150634525732254580904) (lf 738668408241160206) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 855785088431390776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 133602945163411) (lf 131956428636256) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965261) (lf 9150593983432754987092) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 1098982770468175892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5704425491) (lf 107212987924510) (lf 5704425491) (lf 5704425491)) (node (lf 66524816023593) (lf 1008893186271871006) (lf 66524816023593) (lf 66524816023593)) (node (lf 679963) (lf 1044957720908464176) (lf 679963) (lf 679963)) (node (lf 136905775554793) (lf 6789194543922755797030) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117023) (lf 918839882200645678) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443613413) (lf 7010528434717234380808) (lf 16443613413) (lf 16443613413)) (node (lf 1157564758855909600) (lf 9002839867066505691184) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 59927477755949) (lf 13690830894) (lf 59927477755949) (lf 59927477755949)) (node (lf 110514274869385) (lf 8855446063959214129210) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 7010591488410552565774) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 9003074058645175894072) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (node (lf 7852154901) (lf 774706000413687838) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632852) (lf 116007604027400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011597586608) (lf 765702101975515172) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10551960982613777399830) (lf 107215269134382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550665754) (lf 8264961092519480180776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 127558314950716) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 140748628918310) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728185999369) (lf 1144050657881211000) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702576) (lf 1008919572671741998) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781927) (lf 801715505831755784) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 8707746005082144538672) (lf 3522833) (lf 3522833))) (node (node (lf 61026184060971) (lf 136351656640566) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 1044913185855504398) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424599) (lf 134148203872316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1663115) (lf 13087801408) (lf 1663115) (lf 1663115)) (node (lf 34638307680295) (lf 819742001921966110) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 1004393987374891044) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 801730898994544676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351843) (lf 918841538850160698) (lf 1351843) (lf 1351843)) (node (lf 68723570860077) (lf 8265069178910537269288) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 1099008066416705644) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 8707691958588081111082) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101716705222793) (lf 10604216350) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 8264979114614571089974) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 140746615652360) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326247) (lf 828760191998033970) (lf 3326247) (lf 3326247))) (node (node (lf 91277957943850287122169894) (lf 116561118134336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480331) (lf 9150666030031676768320) (lf 15906480331) (lf 15906480331)) (node (lf 110621361578709332567834702) (lf 140748494503956) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3309923) (lf 9003083069142965534782) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1153055660595642472) (lf 1335435)) (node (lf 106114751766697) (lf 139651667968076) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412365) (lf 8855446073854818779212) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 101160438923284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113260302033034) (lf 16644595832) (lf 113260302033034) (lf 113260302033034)) (node (lf 9076626847213796245654) (lf 9150485867354883948574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 950360687853895722) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 8560172045895129923620) (lf 16577880247) (lf 16577880247))) (node (node (lf 100616656707719) (lf 1117002671837872200) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705583) (lf 954863182198259758) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 9003074050948594499626) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1053936882281627786) (lf 112161729380396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503794375) (lf 9371810782835944980538) (lf 15503794375) (lf 15503794375)) (node (lf 7315742795) (lf 7010510423617259749390) (lf 7315742795) (lf 7315742795)) (node (lf 3244351) (lf 1098979471933276216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 1089971177395601554) (lf 136355548954736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7584096337) (lf 1144030862041382996) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 1099008059235991572) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 864783498371137576) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184553) (lf 9372062969021915398174) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608356753915930) (lf 1099000916437008432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956283609) (lf 8560081975002093977638) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31338833174537) (lf 1144030866671910996) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 1080969471201902638) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547813) (lf 8707628889501600137224) (lf 16443547813) (lf 16443547813)) (node (lf 9482770504547611443392) (lf 1044931877553012784) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 130304007577771) (lf 16107044910) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595131529) (lf 9372026955618059157562) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 882783596854083598) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490125) (lf 1062953972912341052) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152082650513412) (lf 13087637548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825508373) (lf 837756396002197534) (lf 3825508373) (lf 3825508373)) (node (lf 134154714497220) (lf 1004403881503293454) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443662515) (lf 1153014974101405732) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 131954482479150) (lf 10671546511) (lf 10671546511)) (node (lf 138001528610987) (lf 7600923341861002149928) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 134154579509308) (lf 778271) (lf 778271)) (node (lf 8523849851) (lf 7010555475006696325162) (lf 8523849851) (lf 8523849851))) (node (node (lf 128104447402149) (lf 94568603549726) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575609) (lf 1117009263874179118) (lf 12953575609) (lf 12953575609)) (node (lf 66528037642343) (lf 7231952413996934955016) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 1071953475720052784) (lf 3473695) (lf 3473695))) (node (node (lf 61027123601455) (lf 109963645616186) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 140747018469390) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490139) (lf 140753058463804) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1417355) (lf 13691805772) (lf 1417355) (lf 1417355)) (node (lf 93696104730989123407757334) (lf 7822257243650597011486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 1004399484933111844) (lf 1777815) (lf 1777815)) (node (lf 1117027414004498644) (lf 828752496758816804) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6778363941) (lf 1116999922454822970) (lf 6778363941) (lf 6778363941)) (node (lf 8389107757) (lf 8855446054063609479208) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 6272532570977943535624) (lf 1925349) (lf 1925349)) (node (lf 14020088509751603462204) (lf 1044928579018129450) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803301) (lf 1153025967338799112) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 1153022671622438962) (lf 3326251) (lf 3326251))) (node (node (lf 35737416622125) (lf 12885917760) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 9372062987713613070400) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332299202606) (lf 1062942977795899412) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3309929) (lf 1098986069003206724) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 1062977062656868432) (lf 77978150488493595035746308)) (node (lf 4362477615) (lf 123158724870216) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644899552838074382) (lf 8855365006862502707272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 96762392346644) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112161729888388) (lf 15033172003) (lf 112161729888388) (lf 112161729888388)) (node (lf 105015777091735) (lf 9371783745845017919518) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023647) (lf 116009483239460) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 855774093315112996) (lf 8523817079) (lf 8523817079))) (node (node (lf 774711505958748292) (lf 918841539252813888) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956091) (lf 1116985074887098408) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 828737101985120264) (lf 1990887) (lf 1990887)) (node (lf 14093884494345342271550) (lf 8707718980185845383210) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8560118009301034107016) (lf 113260972589096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 1008906380411404342) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803273) (lf 1098953083654373384) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 140749434224690) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 131953275011240) (lf 13825441870) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510223439) (lf 8265096221399022469198) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 107756703416340) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219407) (lf 878296495940796446) (lf 5436219407) (lf 5436219407)) (node (lf 3825655849) (lf 9150512888952648220702) (lf 3825655849) (lf 3825655849)) (node (lf 16711950553) (lf 1004403883784994864) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1153049058962374692) (lf 2039929) (lf 2039929))) (node (node (lf 1035920284480454790) (lf 1080976073842098252) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216607263) (lf 900822184887795758) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693605) (lf 747672308961034248) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 7010564485504485965872) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 33538393350187) (lf 136350985551916) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 8855355991966666555450) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 8707628892800135020558) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1044936275599687736) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 3825623061) (lf 17046683772) (lf 3825623061) (lf 3825623061)) (node (lf 1728707) (lf 9372063005305799114848) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 747687702123823140) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 819742003734659206) (lf 878301994438541356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1116998273120780456) (lf 918826688060964904) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056395) (lf 1044957721445335096) (lf 2056395) (lf 2056395)) (node (lf 141303956185305) (lf 8560118003799113007142) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57727649128485) (lf 1144037463741677664) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019321196298398) (lf 1080973869248479278) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7449927719) (lf 7231916385199915925512) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 855780691592855600) (lf 3293443) (lf 3293443))) (node (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 7600959383852160712768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630630956) (lf 1098956382189092878) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490127) (lf 1044942872669356092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 900812293645844612) (lf 12214362166) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236821) (lf 1116979577059917854) (lf 7852236821) (lf 7852236821)) (node (lf 680007) (lf 122606552645652) (lf 680007) (lf 680007)) (node (lf 68727597867123) (lf 792723699739787300) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1843359) (lf 837769597188259894) (lf 1843359) (lf 1843359)) (node (lf 137451504287914) (lf 7527172394363048755240) (lf 137451504287914) (lf 137451504287914)) (node (lf 1843297) (lf 17181696060) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 8781442906086034505770) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104447402121) (lf 109961766567966) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953526449) (lf 1144037459110920238) (lf 12953526449) (lf 12953526449)) (node (lf 108807751488355205487820840) (lf 1153022668803866632) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 1153049059767681072) (lf 3227941) (lf 3227941))) (node (node (lf 34637770743823) (lf 131953878499386) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 9371873836529263165504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929839) (lf 765702099425329172) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473761) (lf 140753461166140) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1099008059235991632) (lf 1335429)) (node (lf 4362477613) (lf 139651399532616) (lf 4362477613) (lf 4362477613)) (node (lf 131405532684431) (lf 9371954905720602493000) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374758) (lf 828760191729549332) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5301985295) (lf 16107044899) (lf 5301985295) (lf 5301985295)) (node (lf 105015642841255) (lf 7822284265248361283614) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 140751649669156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 1062939679261163556) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026915284114751620) (lf 1116999922857476160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356146207) (lf 7527172396562072010796) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 6493992579054663139336) (lf 1925315) (lf 1925315)) (node (lf 141304358985919) (lf 8560172049193664806954) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 90068884532267570048622626) (lf 11275305000) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7822338331541218279556) (lf 7379562422871689527354) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579048063176) (lf 1153055654153191432) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 1153051258925187122) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (node (lf 5436448841) (lf 1117005965608026190) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992464) (lf 130849266171924) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 149538950479880) (lf 1008913529518686238) (lf 149538950479880) (lf 149538950479880)) (node (lf 4362543145) (lf 954849990743326750) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 116010288545840) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 1153055656032239652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786663461) (lf 1144026468625399884) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 102262903357486) (lf 106115691405471) (lf 106115691405471)) (node (lf 16443580645) (lf 6494019600652427411464) (lf 16443580645) (lf 16443580645)) (node (lf 141303956250849) (lf 8560118009296671146032) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 59927477723179) (lf 12482723886) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874249) (lf 9150512904345811009594) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 9002803819577788989454) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 140749837041720) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 7852236851) (lf 8264898036627138740254) (lf 7852236851) (lf 7852236851)) (node (lf 64327135043605) (lf 1004399483054063624) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 6789167521225479897124) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302559) (lf 107214597963822) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 1116985074618056744) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389402717) (lf 14160625724) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360920) (lf 1044926379994873894) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31339370061833) (lf 1144046259834699888) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356228145) (lf 927853678659469358) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257831) (lf 1153018270757289992) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 1153025970023153712) (lf 3375377) (lf 3375377))) (node (node (lf 26941189349415) (lf 116560447045686) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 9150485886046581620800) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 9002866869972572291086) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391829) (lf 127550328799292) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 14965768212) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 1153018272636338212) (lf 8121131093) (lf 8121131093))) (node (node (lf 303139) (lf 100066497888310) (lf 303139) (lf 303139)) (node (lf 68723839311931) (lf 8265060171711282511912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1585320401457315920) (lf 17181696080) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1144052310303654074) (lf 8707664936990316838954) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716168319113) (lf 123155906297886) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231119024) (lf 139646433460270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 108807751488355205353373736) (lf 1062924286098374664) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211559) (lf 9003083061446384140336) (lf 3211559) (lf 3211559))) (node (node (lf 61027123585063) (lf 109964048269376) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285802504260) (lf 8855446067257749012544) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826572574767) (lf 90165322481684) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162467) (lf 1153029269497610302) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 8781713156148537688168) (lf 1335431)) (node (lf 7583703081) (lf 131955086458956) (lf 7583703081) (lf 7583703081)) (node (lf 1071978770998018190) (lf 1144024264971616328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144045712696983758) (lf 140749434142740) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86871016292486) (lf 16643981347) (lf 86871016292486) (lf 86871016292486)) (node (lf 7010591510958326464662) (lf 9371810767442782191646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 122606687060006) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 855774094523088932) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811120685952419553314) (lf 1144021520621748288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148511) (lf 9371954890327439704108) (lf 34638576148511) (lf 34638576148511)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578824383) (lf 140748897517610) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 129205167038635) (lf 102266124582956) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630279) (lf 8855301948771138011194) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 738668409583337486) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440955) (lf 101160438956088) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 133603213598867) (lf 136354475212896) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192777) (lf 1008922873085821012) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 129749620490260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704425477) (lf 1144021518340046878) (lf 5704425477) (lf 5704425477)) (node (lf 106115288719529) (lf 9371954882630858309662) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007691) (lf 1062965522348212272) (lf 1007691) (lf 1007691)) (node (lf 141303956299961) (lf 792724797909237798) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 31339370061863) (lf 1080980471888609364) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309471) (lf 927847081589604398) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 7231889363602151653384) (lf 15906676933) (lf 15906676933)) (node (lf 1157564758855909568) (lf 855780690384879664) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 59927477723173) (lf 13825065006) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 1008908579434659898) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 828740402130911246) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 1153051259327840312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094107685) (lf 7600833264370896437278) (lf 4094107685) (lf 4094107685)) (node (lf 1098997070630109380) (lf 122604673794056) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 111830139851395719213236274) (lf 8560054952304818077732) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960982613777399822) (lf 109964249595950) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558541550600218) (lf 8264979106917989695528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 129756532932668) (lf 794719) (lf 794719)) (node (lf 9445854497302006923448) (lf 140748629082150) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97318121824421) (lf 139648916504700) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047669808) (lf 1117005965339246638) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 1153029268558086192) (lf 3359007) (lf 3359007))) (node (node (lf 34637904994343) (lf 12214829110) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 8855355995265201438784) (lf 15772278987) (lf 15772278987)) (node (lf 130307497500845) (lf 1062927584633421838) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473751) (lf 17180524604) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 9371765731446508404766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827033) (lf 950352990869733412) (lf 1827033) (lf 1827033)) (node (lf 1117027414004498644) (lf 9002812838871671652388) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 8855364989270316662824) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 140753327775852) (lf 876647) (lf 876647)) (node (lf 14020088513050675216444) (lf 855777391849996330) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128105521225897) (lf 139648580960286) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 9371783759039157452854) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 7231979435594699227144) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162411) (lf 828760193340211250) (lf 3162411) (lf 3162411))) (node (node (lf 91277957880799342247591950) (lf 123158187999296) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906480325) (lf 1080969472007602240) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332567834670) (lf 91263491948564) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3178857) (lf 1153052359242137662) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597579) (lf 3359091) (lf 1153055660864077932) (lf 1597579)) (node (lf 132503030833321) (lf 116562057658446) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465229) (lf 1008918475039309900) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946225) (lf 1062950674377408532) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113260302033030) (lf 1335420) (lf 113260302033030) (lf 113260302033030)) (node (lf 9076653869361651826838) (lf 9371846796239801221150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 116009885728810) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 1044925280483409956) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005875314855) (lf 109964250021960) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 1008906378532012078) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258181) (lf 9002749773083725561864) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 1153051258388316202) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8633913990596238000266) (lf 113261241024556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 8265042167208377647162) (lf 13490512007) (lf 13490512007)) (node (lf 7315742763) (lf 747675608838094862) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 140749836877880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 1089973376418857106) (lf 16107143280) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 101553901350691461298487368) (lf 9150666047623862812768) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192074417) (lf 140753326931988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 92369916493864) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 1144001175227432990) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 140751649767472) (lf 1827019) (lf 1827019)) (node (lf 141303956283577) (lf 1153018272770555942) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 57728185999399) (lf 1080987068958376032) (lf 57728185999399) (lf 57728185999399)) (node (lf 864796144299327646) (lf 1116998268757737518) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369543845) (lf 1153014972222357512) (lf 15369543845) (lf 15369543845)) (node (lf 1157561459784024256) (lf 1062946276330930224) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 11611234469) (lf 16643981358) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 1116994970491748410) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722466349) (lf 78070694772750) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 1071961172301299772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261111943) (lf 1335342) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852204069) (lf 864777994169073694) (lf 7852204069) (lf 7852204069)) (node (lf 729171) (lf 116008006680590) (lf 729171) (lf 729171)) (node (lf 16577880243) (lf 6789194542823244169252) (lf 16577880243) (lf 16577880243))) (node (node (lf 12819095703) (lf 136352529055790) (lf 12819095703) (lf 12819095703)) (node (lf 138001260109995) (lf 7822284270745919422504) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 134155384815676) (lf 1843423) (lf 1843423)) (node (lf 8389615731) (lf 7231916403891613597738) (lf 8389615731) (lf 8389615731))) (node (node (lf 101716705222823) (lf 10603577374) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744825) (lf 116556554731566) (lf 141300197744825) (lf 141300197744825)) (node (lf 66528037642341) (lf 828737103596027912) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 1098975073886928944) (lf 3490079) (lf 3490079))) (node (node (lf 61026184060943) (lf 112162668904506) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388921925) (lf 8265069192104676802624) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218401956012) (lf 9003056021156922195982) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3318163) (lf 1071986461069115452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1679499) (lf 13826023502) (lf 1679499) (lf 1679499)) (node (lf 105015777091763) (lf 8264979101420431556638) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 950360687451242532) (lf 1728711) (lf 1728711)) (node (lf 134706416615636) (lf 8560118002699601379364) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88255274378863047984037892) (lf 102265521143866) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 6789041405042750504968) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 1062942977796046890) (lf 2089087) (lf 2089087))) (node (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943859833552900) (lf 918834387863830582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388489) (lf 882780299124572168) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359023) (lf 855781789896507442) (lf 3359023) (lf 3359023))) (node (node (lf 3288719405) (lf 139650862661696) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 1144019866925105216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 801737494051029012) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342697) (lf 140750642348100) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p33677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c16a879510721d6406a512d87360f22895d05b0ded44a641c8836a24f137418280cd01a909b6117826ca24b1bdc82d902a8fa320ac3e8512389b61b748868703106e20e4423512181aa11c4381511f8dd21a54271872906621c7288ec6f709d6416e82d8836a2371a5427185710a2e1b9c2ff871aa233111433a905f0a2d445e3f5875ea22b1fa43f5882ca2270d4c888c757221f21143d0510d8dba1bda885c4a30da503fe01880fea213128422c510787021162828c3d920a1441603990808aab155c2aa848ea20716bc30751018dd243fe350871c980f03dc2ab8c06a1fb14442828049024d43ee2968590a1f316a403981c3033d045e1398547022d43062a790c0a1ef12a424750998aa616bc84c812aa1eb169486b50f38b52066a878c50d0bb543be2d081eb00da0642876c54f02c63422875c079081643a604b90e7809a123a83ac47908f641d2872c06d03c6064208bc0ef026207bc08b50e380ee0672870c1770455437e07d865d0479437607d866104791ed63ef87b4a1b71db43b150d981f613fc11e50d787ea132286ac39d0791434e1f984c8a1a306ec0cf45c78c36171a867c39f004906360e9806d0319171e2cd85c6831b03bc0d2818ca19b18642ec50c98a5e4322865c6190b21432632e86c30cf1431e250848ea18b18dc2c94c0780aa04a236cc105180d1b46368847b0db11fee41187faa187168c2ed50c1809e04aa85fc3dd214942f638b860ea1771dec3a28d44a173208c402439586e60fdc1ca452986e214a4227837e821b03d408650b389f2200441887ee821b14cc086509d81ea04326c3c051091d35561b983949a5715242c84d09809e049a404c123024a004c28281a08b3314f4084c0f5021104162cc8d09020a03d40df8d39101235548598d5f1ad60b2c1678d7904fe08ec32e909d1b0d20260df8d391a1204141688d6a8e931d24404476d90621db2684c0f11a5642e40ac90b48b33166468450b981e642ac69c410781ea041a855c1bf2155041e0d18106820b04143b88d871ad642761338d08a12303d401e853f02191dc607a853d007204323a2c7450ee104160828d551ad6093468443a586ea01442078551074904160828d08a10f167c0c7507f8bb21de62d285a70991048628b80250242145c01286a30e83031414f4105825a42446a481051a7216640d181c1020635ac6c2825904ce357c6c3815902e219746958d830a8a146c314874105b235e40eb834d04361e143a287fb0ace1a9c33c47418cba03d411d82bb0cf11666843810e820b42446a480f50ef204140d48d8500724272082c74104de1de48428d8704c2357c0b88d83031242440ac85991a9203d408784ff020a41fc11e83dd0036021a087c0f50072043a842c0f50a7a1974087800d04791de608190850ef2357a85bc65d0cf11de66b582671b0e197433c86bf1b111d060c4812d212242dc0d190851abe05640b88d2b0b32360c2a281170ede1d043bc818f0b3e072c6c250b7a16e42146af50b7831204b48488d4901ea05640b88d2b0b32360c2a281170ede1d043bc8039021e14e46c2859f0352063a848c1c5212242d66af90b3a10a3422858c76f215f20cc3bc509b82ae03d4857810b09f613f484d50af8012002c0938505033942b60e290ab81ea041e01c8106a15316a40ce50a78c8e176a584c0f5021d2b065848223158142961b9803d0a7e0e42851c7150e7942861b9803d0a7e0e4a84fc0f50a6604223bbc8310eed427629c810ea137049c84cc0130339425e250845aa12b208c3d950938cba08fa848c03902d2423e07a8106a11b03d401e853f0215422e402876790461d9a844c5b300f6067a843c53d1b0e099c6b5508584b235aa3f9c7450fe613e2841c077210316bc0ce507f8a3214e46c2859f0c52063c2e485e38eee20c440045df8bbe13f42f14d4581e6010c0f181188e9f1d3c04fc8450ead027604e8013013d301e68c8d6b04c63422600cd451802301420f8c06980310d42148c00a0fb3f5c1a58ff29a8b10ec2178423183534a6694901c9a6b01042a281189a53407c30d90209a4334a46908d2f03ae34d2694cd451a5207446914d4583c2073c6a2507b80f6132283cc65d0a5e19da83bc47708ea01e4264507589be13c438d84c7082116666958d49039e34e22cbc59909f6165a839c219040e26f2838c4df088a127c247506f827604bc68d505789be415a829c4e120a541b61dc83b3091d41ae2d78610a0d316c40ce4fb1a0d218b43158fb0a0d33cbc3138f30a0cf417c306506585ce0f2e37686eb0a2d0f161e584790789418e07a853f021d4186045905ca0bf16b42d584c8a0bb257c047896a8adf1f8c2b6c8390f9d13d62b784f50ad9416e41c87e28f8f03d407b81828e971d2c3e3446b88e211ac381505989c20e6c82bc3d30825415626f90538736105a828c39b09be104a827c6e90e3d413626f84f2a0970f4c1fc50498dd2198411f50479a46350409f8d4a8c2b16bc0d046138c2a141430950458d420d0a821c4dd019a1b8c06b90418e0640fe3af87eb109940f624786a30a2d40ee0ce85b10b66132281cc5430b4217e281bc0bd01c540d6081858502fd40ce297858ea0630ac41758352a05f08bc13d502d8c4218747ec502b89ae124c26584eaa05327ec15289d4a04f02ec06a502580ea1322811c0ef01fd) (ReplayFast.packedGroup 6 0x418a414c31f2085208e13391ca9043135c8ac40ff8a5603fa40fc4e522b9202607c88088b8f146c2e3481b81f243ca408c0f921a1202e07890e4900703e484c47ff827241ba3f5c1411a691c0e079908681af137406b411581e20452277c4d709dd04660788118832303cc0c8419381e6064a0c7c0f3031d0df61b8837c86ff0dc41bf440189b2100222ac44108a91146220845089db135c27644db89b61c0a06dc4dd01b5034e26e80d281b3137406c470589b61c12380c4db0e011c2626d8708880f1364203440589b210121ffc4d907fd100e26c8402897b1fac25e40079046001a3ecc8330fb11ec641987b08ecb20cc3b247f59066200a3a9c81b0ea51d0e41587428fe320ac414478790561e1a3eac8390fa91eee41c87ba8fbb21143ee47d7908a1f5a3c9c8450f251dfe422877e8f3f1e7c40847df8f3e1ffa3dbc79f0f6d1f2e3ef87ca8e9b1f7c3a644f9906213e23f7c8311015195e41086568fbb207c32b44f98fde13e23edc7f509f11f663f884f8897b1f7425e47d78fb212f23eac7db097911ce3eb84728e871f5423940078e86001a8d1c6e3019a468a8f0c545023703c408d51df8176035626e80d489d3135c27451dd85b2066c2868199003608fa1c0c4a107011c1e26d8706a21311148844529805e14a2860c0f7218143be07990eea1c703e48714d0981ee3422882c0f92209424e07d9092a0d7154c835506981f241a2827c4e3209d412607d90488c2b03e430a438d86e60e321c9c3730725198e22486628167112c059410b81ea042a094c0f7025104ae07b812a833303e40cc412781ee049a092c0f70249048e07b812288bb111422e4459888a11621edc37707b50e3e1b9838e87230dcc1c8441389c2104a0d0c0f90341066e07c819a833f03e40cf419d81f2067220ac4e1082910462708410882f138420b441989c21062391c4e30e451c6e271871a8e3f138c38f4d19820a346211fc0fb047d090607d8240847b03ec11e423981f608e211dc0fb04751c76271871c8e43138c39051db866e468287cc0f921f143b607b90eca11303e4844509b8372426a81bc4e5206d038e27280e29f4b3ed42278fa4a3b310c42dd9010a3af034c25c8400a3ab161c3674825904a1aba8e9c03300c547462978677239f141c2c851cd89c20e6c24751cb84c209a473d51c98f2a1d628e3c3b7091d42e62ad83c08f6742e43d947bd8fd61ef28e2c7ad107d13ae26b84eaa387443c1ab51c18f420d523dcc82b0f71210e42284db10861c0a8dfc6e309b60c643478702a29345242328463208146f6225848ea377126c371831f229143fe272833d21fd114e2208452a32b13748ca51b98986123a8dbc2b506ad46d634a86d2a3671d6c3c6827c8e8f001c3ef8746a10303e4840502789ba0c94813510189c644028b5c4dd0642409a3e9c39b22d51eb63f587d28eab1eb43aa47bf908a1efa8d8c4db0d0e46c2854c0f9215146c62f786330e0e46be89b8812a2831b3c8a0911a870311141c05107888a441a8d6c7ed0f560d6240cc81b1031420e350908308b546ae3d08356a08f3af40aa9046a35301641e451a7822609f23c0c81b0f01444e26e9112906f1abc14cc299106d459626e8207011645941aa5031a062466c8d2d1290f45420e3748339210646828d1c31f2083136c82051a189ca030c071519f87a613228cec2ef0dc219b488e47e989361fa28bcc4d7099e1b748bc47cf89a61f3a14cc839104d0a5e14b848d05311f3e36e86870882125c33587cea3371b84336914a87630ec43555041a08203528ccc4410cd611528cbc2ef06a5440619c9100a32b0354888d11106ad464e88783548f9f11543e787d310721fac4138847107e1aac38091918c361bca8c7c56d104d447626b849b099e447284bc445212d463613d878b85aa1e2c3cac8390f29462e220837b08a1462601980868f1321143c44825a26e20928c3c69b0d3e145a8c2d14306ad460e25d913289e7137c25284f28f571eb43d547e9a0561fa43f5882d230319bc357517f840e0d5a8bec84b0f8b206c3e2517b8cda1aba817c68b055240ba8bcc703227213aa841d08305c9453e26d8327229d45de22484c8a2eb153c2c943b188da0ec28acc499087213a23abc7a10f5221143f587570fd2456406a47618f5a1d828b9c2651cf11e36415878ca2e316ec80f516f8d2e1a4c28b512186a61b8c06687a1108a4482889d11301a945b63d087a9108a1fac3ab87e901aa12c42755131861a44c489a510fa21e210a8b5c607082145368a68756a2d31b9c3728516a283112437286628ebf1d7c8a08354a2cf07ac7a0445b89c61ba419d872288af111422d43818702115a8b2c7a9222e035a8b1c52d0bb545862228456a2bf1fac3f4515d818201ae1cf848e80d301a4004806aa23715f488d50c58a9214b4862515b897a10043ed88390f81456623284eaa2af08bc7c3515584120d5a8a9c6e105de1bda8a8c5ff0c06145a892c2f92249453e2f78704a293136c8a4514d908a1f82890c4db2241452e17986f6a29313ac3f0884522431d5c42191208f231eb43c85147a05645161a991438fd245063f587a8a27f0be4886513d8952161c36b513b8dba40ac89991398fc244de4228842a26b136c347830d0e0544ce26d868f064a1c0a898c843108a1e841a9512f819a1b8426e80bb045e)) (q (ReplayFast.packedGroup 6 0x4b1e8c187e0a58b01248e94b0f886610e4587529f806e355226bc377099112ae94f84d7095626844d189a9134e26ac265866b0d0e1b743e7d02b223a1f8c3f2856d0fe2115412c86ae8957266407284ab0f9e0ccc35089a512ba1cb48808721132e181c4cf8993013a023418d8dd0a57b0adc111836e8f9f03944d089a312ba265405d902b0f9e1f8226bc99901ca4a7c25589a1134626a44d2895d09961cc426b89ab2276265481592b305721a643f6899725861d54196899b06de264c21c81fb0446022c4bc91b580b602b226bc73109961a5488f8997019a1b8426b92bd236a2654254833313361c8421c88210bca181c3f0899f0f7e0e64046840489af138c26584d708821d6404f87d50fc20f349608821084e266c3e9899ea5871cc489e52ab864e4aaa960c4cb09d14ab63038410a377181c39044ab933203ac25547cf813e4ae44c944ab93461f3c8dd84ab133203944d089a912ba132c81587e10fc644dc89492ad223e265c95fc67122954af689d925b1356447c4cb523f8a9245a28ddc7cf253e266407292bd0d4e266c4d089a912ba10dc9038561099640ac33591bb133a1f843f187e5013e1efc89b91290fe21ac495386ab135611c491f899f07a64afc8cd8996a57f138c37484c90cf6096466e52bd933203944d089a912ba269c81587e1013e44dc95691b590ba216c3948695223e265c92d899506660ae438e8721236a1b5c37386e50a9214bc28b52bb863a48da95cc3212557022c06c529da2d21c6a8efc317019a1f8404f91de9c1b16cc03d819c8f9f268c4cc84d7253e383495584a9253a26844d489ab134e19ac36e87cf0d0e447412c87e8a56b19b4953529d9332039423e847b134226a44ae902b0fc2027c3bf929d06660a7c08889930116082c95a8997019a4ade18d80d6a53b4a744cc52b58dd20b9439181890bca07da813c78f0f1a445c4249026a567033418f86e322914ac634386ae8b0b15ec2c28516a55f14d42d18516a5574aac4d051b58e5246d2955c9a913324a7c70689a320564a7c072895d0fc244dc95592ad935643cc4c952ab89a619c481587e32252452c4cb929d065a15b422a87e1013e10f430c86a1223e1ba44d3867b0e460b9495592ad01a602e4238829f0fd241ac12c8cdd23994ab625d86f704b23eb294ec4d30ce240ac3f191292296265c4ca913b253a26ac88f89a6a2971b848a5529d85524a72955c08b13254aa637482e2a54f1b7434386f30d56186c3805257811a495c20152a58b1a1b5a951c08d01a54a8619991690e3943d61ea90f507f14a7e4d08493134538364d08e0d06d60d9c353867b0cde0a8c7b9821712f20adc4d1929da0561f943f886af0d162652706ce0d134e18642ef836b06ce0af44bc82171eda26a42dd899c9c1b269c15e897906d60d9c10b8f450106383484782631cdd1ede3db876aa537162436852998c16182428b52978a6e0e428f1c0bb23c5480e0469202a31f11448c786aaa52b1b843eb525da4ba034a949c52f20664a462838678a51f14ec1c6482d905a4a368af84eaa517196c33c52898dd21c8a943c2a90d5d4a1624483c8a5070e6c2085281896e0fb2925c5bb24960f9a93fc83f24fb457c276527b8c0e1c6a93cc03b071d49de01d853b072549d604680d6a4e70e6488d44538996124c215837b08a547ce8f98454a4e3013c095523f873248fa937c3390e450ec602d8565076149b639286950dad49ae8a684e8a4d31a5438d52678466198a932c68f23d1498e2c18516a4c314fc6aa525f8f8a1f9a92ec46f0801496e18b80cd23bd4966202840308de495e25c80d2a4ab0c5c8175253809205fa928c03b0721493e8e286f2a43f487c425474780e2021a2cec59d0e8d49361f6924b896e1bca924c0c30d420cf414d5247806e0192922c6a1067a1c8a921c58d0b060e428f1c0cd23c549060228064a47f023481d523d867648ee374871ca4731f143ae406b809a01aa91bc5ef0e0948d636e8700a46711c4357523187f200ec1c9522f896e1c0285cc379217148b625d84daa45740940435183813e44dc813d183204d48a624f904ca44f145c912c3d70c021042911c59b0a3615a4910c5c90fea1fe290fc7c50805487636e86870e01486e16f84c8a433022c19380d9207e136a90bc5070ced485603b90808f871d6c3e1903aa3f70c948fd9132a42700cc043801300c94846371920f8d0e136a906d05f081a0f6a905c39b082548262f8808f1bb1481e1bd91f4a40b1a1c8bc520387321002900c7d90ff147fe29a85daa3fb0f542645063818a418a8fdc84d23f3445c06c51f7894e1cbc82651f5899619ac815856f8ade11428f9c56d0fc613aa3c4c789205d47c6202917d0e09114e229856d0fc613a23a5c74b103947be05e8024a3db0bfc8f5c68723d31b7426d51e78b7618c28f2c53b07211a061e984108cf71a0427f867aa3c71b8c18b9040a3af12e420051cb8a42408a8ddc4cb0cd645b6274856f08a9457605e80b28fb7154c09547478e8e1f6a8acc6a10e391d0608e8740a24b027c3f084eea2370f3c1ff51198bde0c8c38350f38dba453a872c5310719434634c86d4a13300dc22c5087818a41be025848ea0c702fc01250438ce6446281dc4d923ad34d62679124908b135c8b6475789ae1d5a41cc0f9207520ce06691ba90631c9488d482b8072) (q (ReplayFast.packedGroup 6 0x9e40968c7d190204dc0a78c7515f2312a64ac12d025e050c0a28c9515f2314a649c12d04f2324c57c8c4ea76f01240934b058092048a57cc0490a9e049a569c4e109c62c1456984e109c62be2582c5ef0bda2b22566c4e109c62c1456685f315ed2be62f88af8a3c71a3c8f153b58c46086a9d9c4cf25654ec6189830d060e29b257cc5ef15f14ebe27184df0e754eb626592b2a7570c9418c8a78a75301049ca53a7862e2e729d2c161274701249d0c553024d4e7e020811aa73b16840c8539b8c464e662a18568a72f010c0f893958a8e04629c9c6192705173e2e78516a72301c404c538f80ee18529c6c427087a2bda960c49325813fd62b48f6f8fbe1dd2790c6190c25331e2a98d0884f309e46638ca7028e3202784c31b019a4492644c25904ba3a4a13cc279196a052c63e42798286054464441d183a23d3477481e91edd07460e88ff503aa3c220e8c1d103ba3c8213bc27908e209da9c5c147029a35029c4c02920454e1e02a804f0825422e84585c89c1f4e1c70782631ce14e1e126824b1bd544960468427224a035a9c2c5f30e093dde1cc8421080138769c28e1d1cfa09447bb5385a70a384c12e8e74a70b09141238deea707168c2ec4e379c6e3a8412e8fa8a70318141d08410a6ff0f4c2e8838b07f14df61de8531006e0e4a9bdc52d0a6a1b3a9bcc499084213a23adc4990eb54dde24c84eea5771b8c95d532f809e4cba1ffc4250bda4dd4380846308da13a492f83fea6eb212c42687c522be0ffc23084e8a6e701cc0d05371806e14c41de83909f4f3ea479686291f4d4dbe51b936d855227429b5c8190fcd4d4e1d3858e9a4707844684d0b9a46051c09d81531a15348e9a9814d026a348a9a9d3531a1d4da69b48efd1d1a069479e5369a6d2069c0d88e56a6d339a40d58ee2a6cf07840c75365893610c497b5363826a04ec73053618c6e43ea9afc0170032461a9aed35d26be3a640da8e86a6bf06c40d98fbca6bb398c7a481b71e6d4d6e1688f0aa2db124c8b653598eaa1fb29abc06f05894d562d7819aa6a70504721535182d6423a3c7c78f14e54d3e15489aca69b14e4084534b8aa649c29a4c54b0d494d1e4f4866d13d54d16219843d142d4d0e24d84eaa683100c99fc4ad09d14cf638f87210d3e45a299ac48b017a030499a8412a67713342745339899a10c42745337812a4cd60498024a40348042b4533381ee03d40c053318a12143c308532f82561a7c2a98722a08302ec345849b064a4104963d2c709d54cb6250912c8eb7133c27444b38eba1f143ad84dd011a0e643a184b308014cae32e93298a6a19e2993c23b0cc2197c38e53258cf214ec22c53238b160f22990c20b1e9d4c7e1ec8024a20f1284883531d8b4e0f6a98dc4a107914c660598024a5fb00ec22c447388021f1423952cda30e1c8292ac03925f947ce37086f6a3df01c404d513b886a4b32897c6e906621cb438e4dcf8ad22dce3ef876a8d1b131c1fc406f86d6373c3468b7300de19bc15e82b7054619ec072912f0fd23fa434582f3138944be4eb89eb04da25d26e7c36b06ba2dcc037868d056e0a8c6e787e8a05f02ec95c89c09b9f1a0c91d92f49707143433e4b7386ba2dca3c8d1bf0f2240ba5b9c2bd0cf603ac03793010d1a0adc151836b146219b426784eb1fd21f9417987f10d5e1a0c3458b830e3a1ba45b9406f857a01bc517489b8d1e45e23c5c2f3225d01be34682bd056e01bc33d89d5148619c41ae836b01ca25cc89d8a450dd24aa438e869b047a005400d89730f1626fa44bc4cb23e501be15e82b705462754072806e8f1f08bc541468d81d60af43468a368f1b1edc1be44bd819a0bcc37084bc8d1b03ac15e82b71456274433780e512de09b44f2867b06ba0dac3468a3b0dd24aa438e869b047a005400d896f13761e2e04b83211b9d1e1e4eb822f13d51bee20e8691879e100a346c3251ff109b613680b724b5167606091ee897b08bc18b878b04d909ee2dd86e10df109b605d925484d708bc18b82f31efd02de88b878e80df1104981889b112e27a44b98a43045e033418b84dd09a619c437082f305aa1e5c3cc87930f0e1e3488b84bd106a09b4135827704f6036c37d80b7016a1a34348806f0086149c2ce53178cda1b84179911ca62b133c41b53138dce1c8a988c5c50df14c3e3458687171920de3368836a61b06940d981b11dfd4c2e0d581ad1e7d4c2629e8b08a603126c9805307895e13aa982d13909d14c0e05d8972a603125c51552ff8a9a152c24740f381e6069407f5173835606c47754f939f264bfc8b98f86a5ff093c1298e949f273abc7c98fe89087210c27452fd8a72072c58452fb89d61f943f8917aa38b47148864dcf8116373a412c66d0dba209426d4b838d0e1a2c5c152f9a2be13a297bc6af222a13a297ac6870d162762979c6870d162e22978c2e320d20b82977c1c32151410625884af20813e4e1258f92a5db065c28b47918f22213a817c319205d09b6179826ca5d719bc3368a30906f20dc8cd52e9887a13b2973c38722114b9623c904ca5c74a7c1e052e18e92172296fc2b90d324b0a421c8430fc14b7633586aea5b712a42c383c0a5b30e0c2e883f8a5af44a43ac52d5846619fa969c00b00c94b462f78706a59f017c01252cd8b760fb2255c99901d612aa965c6e3063a136a964c0730339) (ReplayFast.packedGroup 6 0x1ba48278689099217fc30383daa8c327b4a30831b138550d6a1a8f18a8fb19aca33546193da51844e1547b93da11045235479a8b226baa3bc08b03fe02aaa3ac9d913ae1f3e33587cea8e70cc491d5471a8b226b2342c68528d703944fc545b8cde15ba3e7c6dd0d0e126c26687cea6271b7442152998fe21ac2342c68513f11ac6345928687c744a42b684d5092e19ac22883e30d6115be215837b0ade13a2342c68512e136de29e86788d0b1a1451a4893a7064c4c2ec488f888a138c41c4685947e1a14a3547e9906a0c7c89b91ea8d13138c374907b05c91a1626a849b09d61f8404f83dd268a1a14520868728b51a1626a849b09d61f8c894919b13ce0cb435092890bca4aa411986e905ca138c336889511221f843df83dd268a519c4d289bd01161a4451192990a321a14a36940f037e365c6db825d1b211a1626a849b09d61f84045866d1126223c3f287f10fc615b404f86a70cf628b48cc86850976034c23886af04b23f52342c4d5093613ac3f1856d2332481c33687ed0eaa1f943f89129223a1bcc12c85b90fd21ab405586890d0a080c900546f89aa466aa36c36b2201110626a849b09d611043ee866b0fc644a43f084dd09aa033437087d707c70f8c379546b947e517426a849b09d61f943f889d30d1645eaa34c0490255519e89487bb09aa17149265465a51619e411982e2a8c7429422e5461819a517e04580d685af062c16b545d8552274aa2dc9bd28b30c9c045884328af12ec06b429985f219b4a1f82990d594ec65068a03136616ec048874a96ef0c2c1828b769f634ec47d88a86a8ab03341779164a8a70be41a9911328a31e8c25d944fa252513617c866d0ded470e18891c323d51e9e045843504120c3c1ab87a70ea602aaa25d1a50de91d2e2f8944b0e9618c2a25c5f10d2151268d28354a88f00240058096a88b1294896511181160c3c88880d8a887084c1078978a8830f3c04680d324721002967d1a506b14a0625792808b0b1614252839b07820f2401b92cea87f19b4a1ec5bb0de950ee18391c3282550e604f913701ae12ec907518f893a13441bd866f231d50de35582990de53e262ba858122d13e0e735930b1dc9369e336866f17d936666e18d990356369a777ceef1e0e3e241688fbc9ddf3e0c77f82cd1ddd3e0e16982cf1f0550d677a86a91e3950ce1ba8447091d50c627e85050b2950be3219255030d50b607d80f705393ec61828fb0a8570f241e194298a623552a13c045284b00cc03351819e2e3e341688fd698bb125c8c04c5b98ba316c2475423908e1e5416a46b1888213443ea46ad8d5a118c35851238d0e135433682f922455086383917d0d214a560669294a7cb0c1c17793e4970713f45c1541f8d0e0c4c891541d8d421a6c11e53e58d0e134433591229f630c041838a769f4f3ec47d3427b89aa09ea903c499240d47ee05d91fa9a6b19c469a5165861e45929d5c2bd27c92b4e18693aa959b2b4c5664c75864e31d29c5c14b271544663479118a2db132c8b64c8984c23222985c1a526154ae69808a2ea3eb02ec95c47dd892647d2221c4430fb9195e2218656a8371b7489a541982c24b129b0c54926c14d4601a9350a82f01dc0cc47d389c61f4a07fc0ef01fd505624f8458a8271b8c183920ea7db1b7418991488f330b543cc8795222e211c9f6475f8ebe035a98fc417082a0e8c98f54118e5a0dba38fc69f0d3645a48a8871ea18f1114863540f888a5036264920d80f248329fcc3730a2614049fc4f77879e3ddaa05c695091d5026177827aa80f0c0c18088cea80b3c547ad81a71fa1500e337866d127550061088f3ea7ff44a488653fd86e60ddc1fc53fb893e45829fcc67922c14fde37784c8a7eb133c3ad87e32252466a804d0071eb2187c80453f38c1e10629f8c16b02154fbe44e856110ed4f569b2894f0be623729b2c5f10bda2392685c4cd26c91ffe68593d50ffe392c0a28d2ca7db03349f5c31f27d3136c9f3c47101a94f96111858903094f8e9b981cca4eb0c7c93a53d786ee0dd495653d59a16352c73481331d794b6e1b9837525b5498e0b6909e98df128c22c4c6b81860a7a633cc6718de095c635481180e62042927c72524d1479e9c185d90b4a1c6a22ac4d3249e115264cc43523cd2c2e2bc92628b5715242d585168dfb084458546f58dea12bc37e4b0b8b7a18c252bc4e109ca2c2c52b808f14a92c2e046808b161531f63b0884f0e0931e663e8c99194206c463c4c99834e4f5a63eccab18fa06ac64c4cb98012004c0434c8da7aa32340d881b71971323663e81b519190e5601d853707294f865ea842f1795329665281ab19cd238647088e30a2d2aa60478aa8a7bf33e467381b7192133260db8cc8a7bb03ec07c82e6a5df01cc97753db8cc6145a3f5c0f10fd54f665b98566a7af069464253d599b232ac0d98c84a7a701cc0cc53d1a35a40aa9e7c54f02494f3627280eca797162439d53c98a6605cc9e3c03502154f0e0b393c294f70c1c53d50fb8a9e43ea1ffc3cf0dba0ffa87dc64321f54e9e9d38a96a78b0c7c5b853c38a9e012409453c18b3e06429dfcb41277b2ffc2f98be48bc7178c87753bb8bda2d629dcc5530249329e0278122973b0c9c5ce4c95811a2cda649c59b0b9131d618983251635312e1fe903884f309e46258c95194e04c40a48c929897)))) (q (q (ReplayFast.packedGroup 6 0x6ec4434e1f8a7600ec6aa444381d6110a149c2930522123a221c349019e0ec42dd844307ba4a1c7bc8e1f1fc60d9c7b685bb1c7e1a9c1268f8f280219b480f5401a16e14bc80c862d20214dbe10589baa5eb1a843904fb78392177a7bcc4430692033c1d885bb250e0f7470f8e3f1fc609647db4e1f888a1a9c44792fb0bb219e42d385a508ae1fa623b84c888870dac35392870e6a0d2406783b106ca0db427185bb088a0f74353844325ea3de437492a90d12132404083771c3e03ec353936f05661a8411887e913153de635383dd25ea16ec4f282f31f7a0c6c4dd4e1f9f32387c353866d049a098c7da8f791d024c9632e8db6a5eb4bec2ec86e725e94bee29a853708b94bd644786792706115c23d8722911f13fc28685d8888711142ef84430dd21a2444782e48887268c2219400a52b0bcc4f252878692033c30c80eb076149ee26e9294a31f0e7c1e44e3b8646257a674c26d13d52c3620e933a911714e4584488780e6021a41dc6870936133497d4825832a0b923f4c74100491106220831f064e2caa220c44117711f46343882488870bcc58643b18762110c4b74785862a2992221c44307621a143e887848faf425ca3147d18fae28ec3e88a388faf1cb419887b90c0e26ec04e832120c237423e8c0bb0d161f3e36e921913751ef67828eeb036239723c2c9e5097a28e2221c3b1088625ba2e0d3511d29110e1d889d1088628e222ac08b1051110e26a84dd0d0a110c51d83330e5a1a848f687210e3a279430386db137603348cd8a21063620d41e78ce90fad110e33684d51116221c34286a70d0e1b743f489e5065a4bd494382a30566262c11187bd0cf628ac3e7858b0fa220ec121825908aa466471a8e0b1c7617042dc87cd064e086c89b84430f0a1c042a187f2907749ec7e047d185fa17147188fe124aa32223e7c4d50dba1a1c3368a07231e0dec2ad84510f9a1f4489b883b0e021bcc2db94848f7b0cb495e822307ba4bd435387cf0f7a5164040947a8f7b281c21786dd0d0e19b426a83dd1346484c17e85c5285e4434a1b8d6f107e0eb43de83eea5eb1a9c24e93010f9e281a943c687104a49ee19389ba961b0bf45864fad89c20e6c863482da64a115a3e7d09722120e147d6444186362d9a1d8c4cd09360ec4345844105521f3c4b3842b09d21f943f886af0cda25d23e7c49b099a20b43578c5d0cca1f3a220c3b10936133421984e9088219b43f287f10d16126c94343e98f760fa23e7d09712d91ee6198904e8883126c266843309d21f8404f902e87631a1422087cf12c225d424d84cd12ce10ac27487e50f721fc43f1912924f625dc343945b12da0f74353866d28ce466c35786ab076225744b182a30ab6256c1109459240f061c01992529107098c75147cf8d0a110497a87cf141a220c266849b085613a43f0809f28fa126ca3083330e5a1a844f587211382181c560cf09144d220e266842b23da126c4418a468f9f1a14220866d25ea126c2669207085613a43f087e30fca027c89487f10f72466c3e794670762265c4bf8221056e5044a3a868728f11f3e24d84cd0d0a481c21584e90fca1ee43f887e322521f8489b866d0f9e51fc34391790dba443435786ab064e1bcc38082fd0566156c2db948504422b02a42c5e50c9d51fe8f683dd0d4e519c1d889ab1322088404082b728b251ee92985811f5a494422e5459a14a040c7d6845ca4a7494c0c352078936133421984e90fc21f8c04f9129233627748f68a0f0d0e51644d947cf8f9e2834a2d8a308f9f126c26684eb0fc21f8c04f91292336481c8f687cf0856516c519868728b226e23e7ca0f0f9e2812903c9e3240e277297ac9c925ea275aa2dc49b099a516a97ac49b099a10ac27487e322521f8404f83dd0cda452c90389c5139e1114a3f92f4888311044b0897524f625dc24d86a70cda1f3c4b6909722120e142668fad0866258c27492f9a0b6452a93dc49b099a0ccc39686a123da1c844ba89630c0e19b48a5896b107e107497c4881a0c647323f4c66d0fd2452a419c72d24f5110626686a70882220484b910906e60e147d6947b106551f6343849b099a13ac95987e10866027ca3c4ff98fc2027ca3048338d4e27ac33c88331ff2291aa3dc6650d4e19e47fc849b09d61f843f19137225251d495991eb064e26baa3ad14b13d93fe634e85150a0e1cb49504fad865a5192440c44111023eb4266849b09d61f8404f84331ff21a1c95994789ff328c4353866f0cf6291c4f583330e5a3fe4900c31b13813eb624d84cd23da291c21988838d0e13a43f0809f28b22702440c6a70cf62204336849b099a13ac3f191292336278c3e7843328f6519c199872d132e4af4110897f135e080c7b948818d4e19ec8f6866d074e126c26684eb0fc21f8c3f2913722521fc47d686870dba44343e786af0d561bcc380888311020acc12185b90b82150c22192009f5b133424d84eb0fc615b45198433233219b47ea8259202a0dac7d65471811a28a28f6c72d2201110626683dd0882425c8848385088a126c27587e322521f8489b89d70d4e466c33c928b138a1974a3f82e323da2762220c6a726ae273c22089d6a5eb276497a9470888310cc266849b09d61f8ca3e844128ea26544e294838e5a0cc4110836ea8230ccca0854818b9a145a929d25300c951fe271872d0662) (ReplayFast.packedGroup 6 0x220426a86a70cf60be4a0f8fd5083e28a240ac6a705f252b466e8f9d1f8202e41618289239911ce189881488ab19b41f1944b249a11cc8d4845508ce1a9ca5b54c38dd21a2417294bb8b660f6aa5bc44509be1ba426484a507ba115c943902507b51156a2583e308aa0ac4a618a40a8a3081c055544b87c60be41f184d508ce52d492680cf283e28a4046841f276302746df524d8cda119c91486a7094a4fe4973844507c6220439b84a5056249349d885bb112252dca5680bb13a54ec692682f928954936187830b249a530c4e9524d894a217ca5b51a9a352279a8e1c207135d36e61e584c891030f8c26a94bf05620be4a0f89c3061e4594a288352853316ec1cd84a507ba1a9c15892cf053219ec2ad862d201e4b8c29b83c088cf0f8c4408db908aa283c8e18a03083e119c4ee924d141208649d8524d8e5644044d989c92223081c15680bb222136e6336842f0d4e0be433d8fd488d30b0c6dc4467811a0f3c26a84dd019a0c1437080d708ce1d6423487d4a4071fc491951c3a3522824a5f8455141d46a610c82b1259d42e689487bb09aa4932440c3dd2995212618789bc902f081c8e14815861e270a239c4d508e515862f2928888e70c1481844558626448a1f1c9fd08aa27e42dd884913fa11544fc8473102e27d425285bb086a135426e839b1362022c10583e30ac21eec1f645618ea2205405691a90c690f8e25c84b70ac20f8c2f288151931205e4fe845513f216ec40b884993e602343a589b0902f27f422a89f908e64b9c22284a50b7610d426a887310ea137c35392290e6e52dc4e3881713b61ba426489b1079a022c10591f50eb21d743dd875307ce02b41bc805929ad205e8cd92d724b515861e683cf250627ca239c9fd08aa27e44f78561093a16ec21a84d50cda26c4045820b0c6a204c40a8817013e44a43f886f30d5612ec23880d288ab26c44fe8473296a27fc36e8687094a11544ed84d501160c9c90c91fb23d6119423789c7108e2124425884d0ada1fc43e2911701ae12e463189f3073622044fa866b08a242e4355488187ba2202631c41f08012206353888088e711cc4fe44db885e0f3c901447393de10bc24e845513b6137406789b10116136c4ff872b297e44044f9809d138e0f3c1cc8c630d1602ec23944db93de127426a83dd0d0e1b7419384db108e15b4a6594bb13e9115622a94b513fe1a1c414915b811626c222ac9ef085e1b8406684d509ba033c4d8808b08aa27fc39594bf13e602741e7839918c6456aa6ecf2903763bcaa6dc49f08ad32ee66e8cbb036a33caa6cc46d2235535e252839b07850fa61f48750a19f0dd486754d5a2521bd2a69c537039953463dd912924991d2e21a820b0e95533e1bc83eaa99b0c845a151a98ab646a2440c4a527f24b9c22284df282a425c1c29287251619e49ee90250992196444054cb893e4bf4a4254c98e564402971c39b094a4b8ca2254c78a6e14b41e054c580fa418aa61c219259f0be496754c1a89e209a967d2cf287d52fe3958607297b41d482654bb8cd6462a233c4dd08cd5106350871a88cf0f3c046841f2882034c23387d50eb152e618d8b42a96f1a8426f91cd0736418c82683d909921c3420854b58e5613ca9fdc3790cca4feaa59c58b0c9d52c60d28e94a0f741ec41c54ab8d160ab43574215a9562d8410a8acaa95708041048afca897512c1a9469f8d3e1c8aa52d4a513a202ec0e889f706164db4a568a38a94b52940e889f70d4e28e426a866d05f2507c51d84e306721a8488086e925121cfc2ff860713760c3ca55867b1f8152be1039110a95b1354a2954ab87ba1114a54c4c900ea0f6aa53c7bf080d52960e894a503a2529c18783051655529ea538b94a94b28e426a94a4a94f0c6c59d54a5a94a27da948c4fb2521529681889e4910322041ed4e0f9c1e39ec7ba82511c31528e09583a10aa61062a2cc4fb28b14fde289850f06ee4fda2c7c5010a12163a860c17d2182061a9f9c50906ea143c1bb93f2a943140c2858590a93f01c404b949d8012021aa4dc071292552661bd8b9ea92f06f42ef5495838a4d42a49c045012d524614f82970d3a08fa0e8c0eb03a1498601e9260a91f0e3c1c690a5006e14c40c3548d89fa14142c841d183a228e2a45c071012d522627e84ff0ddd4bee22e909725f64942a43d25300be061a8d8c5612361048e091812500a61552a42c49f08ae4794a0a4fab8c3e3eaaa3fc07b034151f60d88eaaa8f716a40cf4e8384963a0aa3cc327064a2c7a1f7c0fb046204821f5c3eb095a0fba22ac68708a93df61268f7c9e473ca41268f22a8eb11ec23e829ca363082c8d85469a8b614dc26486ed0bb1466624b91989f671ba41724fa99e623ecc3128fa8a8c7022c10580aaa8b714dc2d385d8a8b314142ec50198de24062a1bc47b08fa0a6aa17c65b0ddd4a1e27e850d0cf13ed604684009e6b223c9944443808a018a0e8c0eb0692033c1d885bb088607441b5866d203e3fa4720826324aa3aba0e8c44303a219b471ecfb91c8209647f441d188860d2406783b1250e0f741b2836d03a216ec3368fb51c7a09647f04daf8416022c3a080971b5d382e7ce82631d0507463368f350bbe382c0e08539270607444dd5401852e0a7c05f823e9c1732249b78e0a9e6b19b49b78f349f1f05fca34818688871a9c221867a9ef3)) (q (ReplayFast.packedGroup 6 0x514c3f187e522521fc48cd951508cd19a667489d687a302b406786a70e5a302424d91ed0d420ccc38e86db07a219b488e82fd05e602144cb43d1a3da27ac56083d08ccf07fc21c93108c6713841e99381209617442e5917687a31cb419986a10e4217948dd8931011a4802056c49b015a0f4452089bd01160c9c96787e1102a13aa1e8c0ad09361a9c273843d09de1f843f187e5226e44a43f883d1099e1cd4319866d0d624a9c4ec4633899e126c21e84ef0fca1fc43f191290fc244dc95a866d229621244f68991065a0adc1b7821d29f626aa1e8c43d093613bc3f083d10bd34b3c4e043d1815a291a069cfd70de24042056c49b09ce199c374833105ca02b4a2987e50fe2034c334866d0d62274c892926e83ef0f440fb44018ad20df4195c7b10ff1034e24d80ad28a61f943f886670692139c33680d306561ac4a6889ca86570cac37484e30cda10f41a484e7220249bc1b6940f080253444da44018416022c6d6432b8cda4644353867b09361ba419894530fca1fc4336877f087a1f9c40c82e506921a84880926f06da179437e84ab032a212481780cf136a36bc4c240d38936199c3748331015a514c3f287f10fc21efc3f1866d0efe10f4894809f099e0b2c27186ff06921a9c92b84450c6613241e683d30d62219c43189cd011a17a420184010656034a92bc49b28a61f8c336912906920214a7d84aaa323126ca2987e1013e40bc835c9cb23ea26d2817c34909ce53423bfc2a306d61abc341871c81a7034c23684bb232118ce95482330dd249bc35082e509c6111426483d320d60a7c23e882c83ef109c92b40ad8cce126c51f843d09de1f843f687e7013e1dfc3aa8819205e1ba419882e503124404937836b06da17944e0820b011618cc0fb80ad0ab6158c0888059030a263a817d02f13ad4a660469258a24b021488247f38936514c94c87e48cd30d2406786688f3b022c59746698762285a333c49b2a7e10f427787e10fc6027c8948667256e54f44e04667893610f427787ed0eaa518c4d745e9811617c492c43d188de1012195c08d099e126c21e84ef0fca1fc43f191290fc21efc23784710176100420284b9096e0f442f4912523220cac33386690fe61e728c8d1910d5554fe4f3849b137a28fc95b914d28a554f6267919aa56f033495b537f87a64a0a99fc75d013e1f143f0933f08014d06270938122ed4a8621384cd09d21f8404f87bf254136e69bf8db8a2ef145c1e59176a5b312c427452ad8d420ccc39052a1879e023492e51bb8d4246ec5ac52019266033490080d698134ab4244953d106524ce3ae809f0f8a1f849a0493186661a8439086070c061c742638427126624c421c92a125b23022a9ec4c70c0e105495693810fa64f5c390805106c2025c3288653003a17447c48594a55b0f4c95652b781164adaa9dc3d30fa554e611880b2967b17cc59e55378742123a38fc71f0e3954d629b8d5485670acc4c0526f8d4249baa99c7a922be4ddaa98c79f0ee954be22c91e508ad54b60e88aeea51b4a343d447f58fea2032a87c49b2a1d54ae05d830b01b1543e3d087a9226e457ca874b1986162c62100c20106ad2dde1898b76aa534dac3194a0183a22802a93c1392751549607d80f905c1548e1879154a53319b494c51a781760c848d355218a6e14d48b051b38cda1ac28b5c0bb064245ac08991b28f931f243b080d2aa3f2e6c18d8b40aa3b2f4c1938b32aa3714142ed54d1899e126c06783b10b7610c427494d10fc5546628885daa9f70bf4a7d551785ea1be2a8ac2a91389119e336919b08ce1aba873c05121cd544e324873ea5bb01140124497892e4b72925c4d52495544605d89d6aa1f4c1c9075195861602ec8ca550d811a2d62a85c4d30cd6454a58cc30f163154261c5845ca9ab53543f155078f560d52a82c555024d540e10c8354aa030beca7fc20f06a953f6a2a89bca9f716f437a54f9809e025a939c41b24e553de8398354a9eb126ca2954f385d62edaa78c47f099153be3a29394a9db134c8a954eb85de1b84a2486f6a9d308241aa475f843202343af54e7a286514aa72c67b29c7131c945838b0a6a0fe2a70c4b7095a5132a29c4cf09d54bde267923389364bda889c2f90cda0ac41a987a50fe248cca2984b1222548ce2329232a9bf0c141878b2ea503171494089b6a407119490154d38c0e4932424c2b310914f1619293c4a9870deca5b4c63879e318aa1fc2f9287d52de24b84d108a152b6a6184c896ab2d843038b54962f083c58b54a584322d82a25c1bf110d50e610382131595507e0d1922aa623022c05552cf81160c9ca1c524d8d420ce494451a98a6e0e3261bd10505c926de26a82fb26211e9e26a915288d319b43378c368533022c14c43e388e2036214cc08d136d07460e894a507c60a642348a3f05621e9c4e04dc781162702440c1cd0b6e0fb240ac4b1095e035c81f920e88d30f8c14c86a7056220544f58881019e52fc3958a2722020274046846891030a641f182b1148e22044e04a23a14a534c1c848818626081c045835728721e8240ac0cd05d611568b289c0853319b422a83e311020a6440a48498ac61ab240ac6a70cf60ac40679073013a4b3c17c8a23011a371a14cc3e305620a62233c68b13890a661f186a71102119c25284550cf60a644248814910311541f18467296a) (q (ReplayFast.packedGroup 6 0x44cc4ee4baf819a44dc04f86e327d5220e6dc82790ada220c9d68baf0fc240ac5174baf813e2ebc95b92b316d92ebe5df8bc10dba0fbc5964883a20e15b4505843904f22ebc06784e701da4804a71808508ae020c23c94ff244a1bbc330888306d63872900c4450e692ebe13c856d175e109c90087e1013e27a4066927514892ebe5d78c31276630ba91cc08d01162d5a881c5532205443604f935d07dd3ed60468427221a13bc25884ad08c2035c91c8fb4a6ef01dca7c47c988ca1f229aec08b28ad4d1e25884ec8f9302343e4840283ef0234213910d09da0bfc3f08723013e1efc2f281f6a67f181c8dd530785f20d5244bc49304b2096c44b52cf84324ba417c92bdaa0e1fb295ad18318e549be0b1822aa3f34df401b83930a761b52899c43926ed44c61578358a21b109c27692570fc140ee04591fa96470c2c1878b229cc7109c92b4e3798ea53345bd4c61884e023424c882107321f8499f87bf207509e613c84e7019e51440764acd84662c2a52bc5890dad09e627380cf04f221161a480ec8957027c89b87050e0e12ec9f3446b86261e843d48845226e457c983846a87a31b7417c82a5226109e613c83d088cf0bf49a343efa26e027c193846b25550e2e8af92e884f3119c042827909560e2c5188a3f205610f44e087ed0eaa51da1c5c4cf07161f8c89483ef1466290433894fa87df1b7417e910d0df219c42de8a2c871740ac95a84ec84f3020c0428db9088a441c637931129fe0dcc1fb83f3071619cc13c83ef148e26ac52085bd05fa10f47e843ef9c6e26a495e8a3f13ae084444183251cc509e6041807f010a0cb415c86992a4a4bc4831823107de0a7c01286ed023a013c2648931044e323413c8a57159a318271bce37110644cc8fc4e37899e0d941b5836d1c6e0c94963935d0932266a71bc9d3132a47e42de8e369b7315b46dc8a429cc70d941b5836d1e6e3cac12b8e629b7315b452286dd24de1f8489b92ce98e71f842764667a3ea4534276446788ce02140418c73095636e417e8a310926132c81587ed0eaa199c52392c713ad199e39882b90d32270489e8667141936e63988e331b723a54134825d04a23fa4a6c8f871fc619742e8867e9b734c248478fe9057a09847cf4c73810602142338731220e31bc1b98883257a31cc2138db8a57b10e45064c73810a020c39888830946441c89991f9065a0ae434c92bd2a4a1b5c2b88c72a2671b7426792c722661264426911723ea26ca8fcc4391391119e2b68a450ada290c2678085134e0bf42338a2f205619c49ff87e288cf290c44c889d08ce28948fc89beaa2b097471955098a6a19faa6cd50906ce0daca6c8f44aa133e7c73d836d03663ca2a7fd3092a122c22a78c6dd0df131ce2228083211e31bc1b983f307160f2c2648c9118e6098c67351f9864e47e2441ce391fae220c1339309202953660d98e94a9a3112c224823c9107220c7eb42ab85560d5a9c2c725220147e636e938523f22134232945fa2be514a8fcd385109a02448fc54518662021415a53ad899e132c61d53478b7a1be2988c4a308ad49f693e884ca59f26fc522914f14794ad621e8a2ca4df480421e8a3ca4bb006400f8375012e104a92bc7bf013e02348ebc0d901ae11bc8eb520189da133c52151bb89c20f4ca788680a33f1074a6c51998552271a7c6c2431f1946461878305165145ee0459450a0d715fc83551258072512a859d04113692dc618d8b70856b1ba427182e520f64414240928884030ad41004c9581163252835c5730a2d41061879112a05f0c3ca2f4fe185da3f8226bc44709ad3f860fe83549e87133c37c4dc78c0e19a261ed453205630f26dcc8a308ce28a26d7c2f91fad33a62138bc6986f10e421e8bcc9667022c5994c099fc23c0c0d48f4296330bc45cd4ac1899e4432498c085186d21ee303873e90f310f4277486f89ce03b2435c4cf28a6219e82d86f890c70c1458c482988961124120481584523dca357c6e10b7a545a2f4c2ed29fd15b605683d189ce033c07643b1856245ea056c4e7019e0d24056861907620f442b68a1b09ce0d2406783b110f221ec343849b099e514c36e87e10fc61f948af913722521fc4380866d223a1bcc35786ab05fa17a23eec9af275a26e22b6c3d1015a15b434384e70692033c30c83b109361f7418f882922f2371a3eec68709361a9c4f5886b10de133ca2986dd268e1f843f187e522be447489b91290fe20bf438086f30d5e1aac2f4c51b0b36090c2a185c90cae42ca2b6c0ad07a21f7440a856d146240ac2f487e08adb0f44343849b099e514c36e91790fc61f94193856d0fe219b488e86af04b246644dc4815865a5494343849b102a0c9c96791790fc2228427784671093109c513481593821b74336911d05fa02144c947dda0821a1c24d89d722f20c9c4d6477f8b160f02334c3d308290f462738349019e02b430c83b109360f4450e8a1b28a61f8404f906b23da277c95b89b488cf111427083d3270236e21e8c49b07a2291ca2987e10cda119c2228669223a0bf404289aa8cd31b6c3348a290e6b13848cf4669884e02343df809f097612dc92e4467948e19b424d94530fc644a43538a330cf61f741bc808513560bf437a85b7209628a42138fd487a302b4271872d07a2119c374833128e60b94240808520f5119e24d8669099e) (ReplayFast.packedGroup 6 0x449cab7c46528a547268e4956eab2312a48e6558f89520f2214bc0fb01ee0a5a9bec51f26f95636374833b05c900162a385a103ca0012a91c76d0eee351427b880a9e1b121423c848b08fe4bfc0bc83b70b25375608c8f6f0acd374e6e98dd49d371a1c3834dd39a060eb46e94d399e1a0eb469c469f875a3a6a092c12527721a7a255c5ef0956548aac5c56d03a1562629685d8ab0f559c32555859fce3c140f28ed4aacb0bbcab253cba2164f2c36a551b8dba0bec8c9920e9fc30c0c7f0544d85d60be454252038a8a46362cf90ba96d32fd41058b3e906f082c52f4797840e2da23c4c6e10cda0be4158822f0d161e5c258944d106e20d423287888f2f1a2c16a918d24061e5aa01c1d117e92b8ea218999041a08445715271a4e20602557d4032b092ab603c809a8cdf19bc55d8671155919be336866f155d218e431951b14da0c0c52d551b86020c2452e51ff89f6546a6d3cb8323fd2fae6d38bfb0ce22faaac2c9390ce2254aac1c66d0cde2d7aac0cb2514be0c5c58d4c5d8d0e317263ecc7d01b155fe16e907aa1ef164c2c8869921ed40b6abf902d1f9e186c7e8557f9fa63f6c3138fdea61755fc986930b1db555fe7308e8f035239428abcf9f1d2a04c476a501d85e6455a80cc63f2acd382e80c901c9bd73fa43548fdc904737ac4118e0a9ce30994738557d849e3a0aabdd57b0492097c739557b9cf6094c7ba55798c024a0aabbc0e1013955d6014939f21b6408aab9c1db0bf1487e2f9808f243e1c0288dc7bf226e446c2368700a8bf517c41f5571a0b64cea3ccc6e3019a0c7c3cc5423845e508c8df556f8dc20bd416b52378dba48da902c49b240955b624c928da51a0d52ab5c2ef06060d4a255c4ab0f4147f68fe8516aad30154093556790621b9492752f98d164be2ab2c20906060d52916c449091d11ae3d0846b0eae44dc231922caac73f8c74a81ad1e09470618984ab238155862e88516aabf14b436850bba176202aaaec6950e41184e38a8612aaa3153c68451c78a620e4a7c2c3e507560df2094c47d051604a20c9c59f0325301e1df91c68253301c0948053091d39de1de95509c2b004c005806684ab09547c2955d04ca092c70a4255aabe39dc74982551ce539de12682671ced557e6f48ded049e37caaaecf851c22094c7184f8584d2098c1288f84aab7004c0058062aab318746494e27aab200b40188e26aab337b40178e88aaaf0a349e15555877e01a20c8c7750efa001608c80050321554e3039187253955462988594aa9f01148f751ab8626220c10391aaaa9b09fc11c4e79aa9a553c6fa824d1cf1553e131824b1c2d553674a8e3304a23e1aaa5cd75075a3f32aa4c01f0022021aaa3c01d001e021aaa2c53b24a1550e29786b50cf123b600a801b013522be47c88ed1282251425e88ae9a1719b468552f78cda4bdaaa0c43324d602ae9ac80aaaa7f0cec91d904f091a48540715517907e457c9604f67aa2e3d9c3108f60aa2f1894311900aaa0f197411d54fb8a3615141d786270ad1538e28f87eb29b30df4a66c7b10edd51fe03b81a0a8ef109c92c545b80b610bc08254578dd2116c90a82e49ef716c40cf4e839d0639dc7c282571ef53a0e7418e93048a3e72741c2431d05514627284d6a813502489c9412a813126c27753ff8f7e44dc201519fa26e1efc2f9919f0e014fd6253904ca7db16a42d282e4a7d7104420a83a3012d4f9e33f8c6f0cf14ece01a810ca68f010c0ec8118a5a3397c73f813b1c894a661a482b1205109f6347827ca4eb16c40cd526b899a10cc276522f9c823ee412e8eaea2ab1114224867e8f930c4496847098612455225dc43324d647d2201c405080611b49174471884e49d43f093470f9111be06c80d708de11c425c84bb080e45f43844e63884e398c49987e125314eb6374871aa6fb0eb41be535d85b218529abc1c11115388611c823b002a141c0954e19a4fa446261bcc37179610ec5f74deb9c3238841328deaa62b0c348c9941aa32f0c048cb51ad843246b497450e38b52438a97cc49b26294b6603f808525e145b6338916ca533036406b846525b149d63df809f253146d610991b492671d7449987c508c210123e4c4ed09de12b43e45259899e13b292bc08d013e1efc92b82ff0e42179492c526786362cfa596c30f165944362138fb5a4ae1f847da4ff9802e007404b46af899e1aba7d8d35705852dde5bb8fb09b731a7493343f187e2516a5c0c5b328fd10de21b93f49467133c9f644b3884612ca3eec4d528110fbe13c83ef0fba2e046dc8a41087a44345198ff9205548061ea85b4a21b0e043328a47099e4be42764e1d899e4be4a294db9a566133c265910714612e063ee8279170230f65078ff922652e069598baf099e1f848998a0c8fbb09e43ee89ed04f2441c4f18b8120552f0632e867e97031f844d78883864e44323eec27907de27b413c8bc10fc244dc4f389eb21e626ba1f7c883019e139c07683ef0fc240ac3ee8db9220e4b7c5c0846508c6468c5194b81a056514c5c091e3187936e63ee83ef0fc244cc70e92b3099e28323eec3ef0fc240ac13c8bc1220e278a1f7c279013e0fbc5d7946087df09e46dc89eb13da1b741f787dc9b73033c27380ed11061cc48838db9175e283c52382f308723f5a70ed133141d36e613c89eb13da1b741f789ae9783))))) (q (q (q (ReplayFast.packedGroup 6 0x44743f186650cd644a41e386af126d10962c7842509ca53b4165844727ed163e437858f0841109621084250b1f00444464425804621d443f8425233a23c2212c427093613bc3f687ab2b2e22821e3c4a122c100461b9801106ea006425283c710b1008e011889c884321d42f4858f004621fc212891b129224fc4a684210dc2133c3ad8437a89e1f8a212c02310fe0dcc1bb8437128224744a984250eb61b8417784cf0fc644a43ee86f9125216dc1fc4437911a21dc21b88a08b1f17a40738019004621fc00f80990efe144c28086770b1e228444e8857112a221404693ef0cd6377a2f4c02310fe007c00c85e9114e039c04c872b0a2614043bf86771142227444288570cd602346f248a78596111c26f93f68bd321d42f48919004624748ce891e8bd322342f4887f0046126458687e10f7e3ddc3f19129114e54f473848a7811e237a2f4c88d004617a489987e3225224b42678d028bd3223443f8421093221d404288a7004613bc3f687ab1fc2237ca0485e911ca0c14a0388a8914f21fc2108499004623244628d9f06063c241039599118e229a6d2cf051e8a06a47f14d9f919250244654d03a33624a216bc30305ad216603183c28eff127c9fc43c786e60dd4252877e866b0cf48d04023abe621d443f960b084e004400f8019078e019443b802310b2016c04d8861011e340a011c335002200641e3806510fe582c213927d0596143c00f850903422184011808f0256367a011c2bd0d2a144c01183332b9d367e00f80190136143c28493ab0c2236946cf81e51bb10cd61e3927d0e52582c34a847d066a50cc36b887f084e143c2848e490b121842724c8770022006403285090a02164c42c863f00b6049c0828e48a867006401182b901ca031a1e3d27d0e521a5427184a928660f1c19ac02300324ab43908335018d0f1e93e869509c612a4a1983c726614a9625482bd25490f1e254837300220dd49618587057a569c1e3519fa33e23522b7c4930add585643f850f0a1218642f6860d202549f645282cb0a1e144c45086ef24fa582eb05888ca4fb133c959945110ad46fe3f08b0c9ce3023c47147c19d061f04738957a8f833a0c12d957a89b349f48df445f899a0f3c21384d9019a02343e092a108be1f52b09c7292ab958460a7813d1d7d582eaf980eb10e957ce45095f32c16215c43f82ef019a0c148fb875f11295836393872f129d57ceaf9888cac1757cc9bcc0e711194b6e9bc92db09d957ce43f88a1099e582c442960d2be61f8a357c6af0fba2174b07c08510f958369bc92c125b721dc21292db1129582e1b98c6e918f53b44635407a80e53b619e801f0032030ca76478986021e22b04c6e92c0f137c26b56018d325802b02c695247a116c3929330a9db026c0714827892e19ac413912929d9580e36e8d34ac03137c2539432a76705cc9d94be7898a130424745fd96ce0c0c5dc45fb97ce17c45a144f78bf613dc2fe4bbd860a2ef2a40c5d3290143de29790f6abff1e7c3be55fd8ef2458aafdc53d178157e60709492abef06e49f85517899e545c95f55f5838e498aaf9d129257d5276038949d23dd57c64bd805b136557be8af9258a6871b8c9079139268557b6a29846323d157ae2c4864cabd3466c4df55e79a2a04e472355e5a5e20674286823cabc73b549dc8fe6a95f08243a15099a95e264a843d0872132018a098c1311e5d578634c82bb14ad577e34c858905761b5a14dc69d04660a6a898c2132261409e075899884fb02ec813827c94af129c3978a56880710a4189840298bb0ac462e44038bda100c046846eabbb081c4c952a3a81a4a2286dc31113251d0e8c98704896b436c9c444b389661d0c25a92a2abb30cf497a552b8d165764a9555db81ee03d40bf55d9817612ca94fc53b253d575e34c848eabab01c49f555d382ce2be2957d28300f2524a762c6970ae21b5a73ec6970d264aba724ce491e5a3b140978e7c9c93574c73381371c91574e09881431d754abe32a92af0ca557466a08d25025e344aae7c23f053512ee26684baa6fb00ac9be55cd8032008c0639432ab973b1c0a38eb4a47f1a54aae923f0e39572675b8da903c63b6a13bc4e32772048c2629268816f02dc13b51a7a34e02dc8fa55c7932a02ec4ae55c58a5e19dcae1c5070b29570629686370bb517762d1863b0bb956fe9f5809cab7b14c492855bb804e0172adac5452b6956e62a185690fee1db40f287eaab6f15140a095b58ad23dbc6a255b38076434c91555ad834656b27fac1410a8a0eb4015852529c61fac2df8ff4ab63068c84755af834620aaad6c533021d56ae0d18035211d56a60d19350ab4f011c031517582c645d239ec4df09c61cf26aac03b0722425c6aa4dd58a8a37529f8c03527e1569601b9296ab47143433f55a1a50e17828ebc1690da11f1628685e08ebb198411f42ab84260aaa16bc2ed05ad100e3b0884f0eba1f1404685ed08051f063e0875923ad567e254869905764a923dbc7b701fd56762508068aa37167424753598626546a202c399084610128f8c5f323e1450634a9140a36b4d648da559b840e0d52a87d50f06ad56661569533aa660d5aa73c2ef29ce0d52acbc2ad232d565602291d2ab271a5491d502f8d2a48f2055c0ab09d91d3e817874f22f516b63f8849687b716b41ed5127a29620d441f809f22be) (ReplayFast.packedGroup 6 0x243410588d491bb086410388dc920719147db446b862611aa094c48d02512406431958091f70ceca2b48f38056538a3c6c0310f1923c603b95f88a4b14947c242a985524be2472c08d1cc515be266856e86ff14ac1bf4871835221c2471c5a32b81237e1eb957891b705ecaaa48d98cb2550a461c3771185235e9f9801091a7130c90648cf838a498a465c1cb269901ee03d94ba918f4f5c0084297840e07fc4cc4121852e0482462c009290d1d2e047874a9187497400848b789a64afa159c2b105651c0618993c486ff00c41bf44058e0245f420248b182ce4eda456c0cd256e0c6c8e448aba36a2082454c219232a0d5c258838b0f51229e3758db88f1b14ac3c680fe910b00ec1ca83f726364a5a43fc527204521c60e9806d2781052e0a58871208e05440a78d2c90e3052c6928eb502a63b1a0a5c14b10e204e409d8d6090e3052c6a081411e5d052e09b813f027a352a098c14b02624b4409b813f1cd1052e43895cb0286052c75e48719c8a390c0a88e4a826304bc09a813090d313f4ad1485da68a28d421a8a148b1f149c9c440d189fe473a056c311246d028645389448047402c808861b202500460088023014203ac056888c8023246401180cf01421a9c43f8513003e140400c80d10b1e244448596070efe1ba433b89090cd602640468de50e6e376c00884231209163e0688919004602842c78945118e251c2d6c3132225163e06880230142074448c96070dd2583c01180a11142229442e84ef841e4d62068c0a10ada008e2c7888d10ae039442b802310e216b4a2886db01421a9c9fc847d01a2126c43f801f0032109c04d84ef01c61f8417f9137241e22922d6c0a1093621fc28785130a121404a2886db110a1a1c43485ad1276132c45488e08b5b028434394510db6126c43f84cf0b5a236c454c311084e210a2d6d4510db616b2434c0a1110a144c35385010cee139c068873912122444335886911a916b6050866b099e1a1c24d84eb240a44743f2834b0b59221605080d1122e24f442c895928a21b6c0508885143a447417d808511952216265895928a21b6c050849b10fe10dc586486990fe143c28485f30c2e40822f4c5f306221c1a068c6e928a1028605085e910ad028606880a110e9034607580d08143008c4388869113a034405088a90c32221445248a9ac1a4404452486991421b7418980d1113a0284b0080b910fe023406c8761109e1c148fb891e81430284434488581a2227428785090d2a1c9c30893ac81430c2c05d887f0142221447288e32836213488b808d01b1221601188d32c120342050c0190a1204ac00f85e901420c2c1a4889d01a2129c26f887f0a1e0244442833f034236746d181e51b9a185c34a95cc910b21fc048830b06920344b0480190a1204ac00f85e90142034443f850f0c2e0d144628dcd1b3a4d940ed81e50226581c4a78dab1b46230c10f906881a3034444645e981a24de226dc8a510e2232444a43ffa7fe31ca1e3c1510296343a0fbc49924e61efc8df40d1910a2274011887f078e07dc2f480d10bca0ffc23888aa87ff179443f842707fe1a54392923b05fe398c45688b50d22497ca3b43ff8bca21fc2138471115a22d445b86dd079d0346213850f0a26142428080d1116a24042b0895912662382068c3ff01a222ac2b088b681a3133c21384db0ac224bc47288a91f6a0c8447992df1242126463080d1254122a62138917061e3ed22b0c6950e4a4eb226dc42712061a5439292570fc223c21ffc5e9084e1b741ff8fb524b247ec49983130fc21efc2b084db11aa233c96f88d68ac3109c49988d887ff1b7421388ad079e17cc45443cf899a0f3c9ba911b0e021f8423184e883ef0ffc00c801f013221fc21380230a1e14042ec88fb11be1a5437485e91bae15844588927099a07da2b0c42712363ed423882ff0ac1246e45685bb1169237e280850f0bb2139c00c801f013221fc21388df12361cec8ec8ddd011a22c21ffc019003e026443f84270046143c28488fb223e183449b808d115a22c445b83ff116924de21393d51bb123ee280850f0bb223d448088ab11f602342dd8dd6878f227444283c69237256439d961512990f1e45083c71236039449b83c710fe241c48683ff2c0a245a49bc3c709ce21fc21383492c0a1cec6d748df924e1cecb0a892e878f039443f802310e22324267842709da1f841e38907122e1b748cf43c790fe008c43884cf11920f1c46f4933812217cc193893308dd0ffe26683fe926b453492c491f8be6247a2f4c08d0bd1221644e887f084e246446388a5126e221496087e32252228446388a5110a19c449a493786e6128c8b088a10cca133c27687e3225224d656082fd010a217248fc5ed11b9246e43f8427004623ec43f801f0032234c04d933124112466011887091e351dc48048df91424b6c43488a50fc244dca0d48c98d2a1c9491e48c78dd2138c26b48c58be60c8c6e643c7803e006404d91da80470f1c01148a78cd624d2212c37b1ff90f1e1e380eb111a15b42124859927a19ac4ac475f926e19ac4a64425884a215a3adcf011dce06c472d46af9df63b840d88e548bd3023c454442581ca0f1e212887510fe0f1c44a80cd060a1d7c17788a0878f0f1c2c7c0e710ad0f1e1e3888c88430ab41ab43c79142008c43a842508420bbc370837329ea)) (q (ReplayFast.packedGroup 6 0xdd400880190c0e10627fecf090cea1b3a7f0c86709d13ed63388e1c9f0b19ec7f44f7791da4122784c5310a5e4582773c00d00cd3b1e29786d695af091c719422f95aa08bc56b4e439c863b3a75ec49f10593ad64b1830312bd3a0e9a58ed49ce33adc0f88f409cc7050479e4e43829a391a679c3d324610906224844b05b209fc1204c7198e233cc2278cea82ff04ec721413182fe04c44bc4e4b888a11fc23a9535235200dc1e44e4982b64eda64fc151276932760ea939c993700d40b7806298d30cac2b4423f993e1314224844b047e0b94173823d04fe327412c8c68847f1124225823f193539160b8810c9937327c64d824d18d1390e2a293469c6300dca9a4e218a4204d42a285689bef0e9c0344df383b6549a6e7c531078523ce1d688f29b3f11d4323904c8cfb1124222852f0d8619f2651c63b18fb168c3084c7786761ce257cc16115f131ce02181ed0229111e0198447089601c496e4b0d961a322c0d78c76961b06dc0d58ca28fd311d43f449598a8e4e5c4a7d5310bf1063e2a18029029a0ebc6e7902280f355dc03c818f01c20d840768291a936511203cc29100f11bd626190ea85232c34abb83610dea0a4439c873f0e1e4cfa148d57707a62c341b080e105221cdc32095d48deb0d844ac91f7010a08a203cc36101c201e41a280ed052355dc586870f1b0a1c5407084110986253a03ccc7312b201e4586833906c21cdc639895900f20384a238291290a19ea148c959161a1904323829118e613c40c780e1288e55dc37a9485071d1bd6453801909c21504aea84c307b20f5c2058097002e013481e429198e6256403c8b0d01c20d84abb82910c821bd426395d48deb2564586957706c20384a238c7300f20a4432084e11b0a10442618293838a48aa148c3390e6d01e6070944724822c3427883390032063c1b0957703f60bfc044872f129a08ac15d87c70daa199414980b909160a44831807700f20b9c20886db0bca1bd463e8d9f0e0a27fa6cfc84b109a206488b80d91516326454846f58dea31f64ba8c7d148d1bd617c83550e861e843d1809f2252036437a8ab90b762a92149c3392aee13846cf8d850526123c8aa8de589f613f43074d9f81c2367a149d57701c236146f28293053931ce070836101da2c34070836106861c3c38a8c73031e511cabb872b20ea08a41158de5248237cc0e281829be713841438071012e4fac02891b89bcb53e403c8ddf9b0a1042602c439087a30126edc0e12915375e22284c8803f038407640198032007c04b4dcd892612ea6d1c49523152c361b0957701c22c346d194bd01d9368e1b080e11b4603b26dcc435087a300a6d1d577161a1c5c20684e1209a11d4264471989121c642084b0d81c2230c0c783612aee0d0c1a28b0d01da48a49fa904d094a11f423d942d08f211d4a2384e10cf6229c6cf907709921cd4a0694f907ae0e3c2ac8517245607240e285409b3f0b6c14e8d9d80e253e26c2c4e108fe102c264429389c20a4c2618410961b03841b080ed06c203849fa9229161935fe2178d7e99130d5c8878704961b0d1413f867b059205a412a418f81c20d840c78649161a0384abb8361031e192431f86451b4636746c29447021a0b0612a882304fe0b02411c8231b3e32246f6825f1c6136be5e8837b17d936766ce867a9b4748a407647c18f8255ec7414d9d831e19241b080e11619361646185890aea160433d8d85067e0d0ca2084c71f1200749f54d859186367404b93eb002e0f5c6c24d9d803a01dc03c83cb0b6a3616aa98517114e0d12696c0150036025a4a7c94f07b2025a3e0d57d0f81253e026805120ea36120c7c3612aee03844a7847508fe130c076818f1a5a0d0a0c7c0e106c2253c23a80ed098611fcabb818f1a5a0d120c7c94f098a0d8411481bb05ce08ac0bb8445031e05b46ce858325aa367a6cec4451b45253e1b080e101da0d84070957700e236746d7834320ea10344a74daf9b3a127c25380e100e2063c1b0822b02da05dc1149577129e06ec26382e71b4741e46cfc8231912095c12d8df29b3b03840388097009a014400c801706c208ac0b682292aee138424792ff18e606ec6c283450526419429782549b0b13842478713209934b620887152099340e2a39574961b4fd407646c78a5a4e0a0c7cb0d06c208ac0708071031e05dcabb894f198a0974636418f9a062c341b0822b02ee05e40968229034643b4abb84e101c2130c26383d90816103404b803f009a34b436382cb031e3e6c12e8e2e831f166c6c28d271a66063c0f294ef0ef53616293802927121d8c3b4876b0eda1ddc3a687491b0a001477d9559085e01726c2cec304ba37da363c361067e0d0c3509441091e13c436395129a5b0d841158179025a08a469682cb067e0d0c3509441091e13c40764d2d8346072477f8ed11ade3f7c2d081e5031e42c49d4418f83ca063a681c361037608a2639d045067d318608a90b10e052c361b0822b02da08a40e48e8f03763944070957709c243b472380711d16320c042894f11a63a440f2861d13792566070836101d9253e27093eb0a92132482f90bc929b1a6434a8344928f0b74264493d851e388249bc207294924ce1d4878c9243022ca8644ab862612aa48fc4cf09364c1490e491b8cd6530a48cc0e71185245e1d68d8491bb039446148d591ba) (q (ReplayFast.packedGroup 6 0x504a7d42e98dd20ba288dc02922351496015852491a712fc46955618c0617fc30380110a2d52c603e85dea7af0504adc52279cb2561a8a0c725228117f69eb85fca2c314d4ad04c4b83d6312a351c54322c11a76351869ca19f433c1e44bc393da0c144bb4b6fa9622dbc1818bc28d3b122434e9226aaab0ff40f88958aaa7258c82089aeaa6f20aca0a54e98dd2476ca06924ca94f48e4533808f154d464e04785f30622081ca7191930e861e8423684b7294d16d630081970b694fee27086a32a6d4b761ba837725b907d608881f487cf16ec3dd912907ce4feca1e48a9862253a2185c30b115129de21992b4861b29dc186830914d5421e2229086a06f23b481b4c75862231d292fc2071375493e303924ea28b451493551fd879647f237dc41d24be1beaa58c31129614f2e34c84a305764f2a92fd25f09d9550e2098010a7ab16ec9ea553d8ef2176aa9ac311060e2972a93c6970d26520252dc31114b5543615282af15a953be188830d163d53b6184959aa9c70c44acd5193a32617a2a61c20f2bb92c0e5c48b0302262d9aa5ec2bb253552be18889aea7af0c44a574c75840e467252dc349061a31d452d5119a232443c9eb50678aa2419a2aac48f0aaa55a2a5dd137246952c61838b2ea95f0c1c59554a593ce4d344de54878a62164a53bca770622296aa2bc5ef06221b74a57544f8bde0c44a5754418ce231122ebc72b2099173e2eb85ce8f2f08643cb543389f616047c7542d9f860d3c7cf5423840e084c56753c5843e4f12a04c6a10dd20ce48a64c6b8d420cf463553f9a7f2116a8b3cda922ce3b6aa03c33b209d39c67388da8a7ff48f49fcc33b091a038a174c33b05d14fde08681cc8ee31dc40e653f3854a275a9f7c2a513a140861bb9020a25744aca2947c7802e003c03287c6a7b745a49344f7585fe4af213acf751d8609d47ca53d784120c241aa53d5886218c29e2c5d30b0219529ddc6e30e851c261568708a76b20d4a7845b587ae16d29d5c5bf135146fe10591be8c2f0e7430b539da6f6479a9c1d20503ba48729a3c4c705c5471e7918651238e0f4c9a353799f42029c7954dcf9b9e0f229bad4472481471e32a91c707f1411e1b38f9e8e3f411c38f531ba6363d141b08fc2a6370d9498d51dfa4ea49a28d8c43b2361424e7cf8e3315ae09848498fe89fc3133c37082f31fc121e68ef88788ccf10f43335365975e1f8443c846508c6468a9a6c3032b354af695e92e896bb560c5ae534787aa185a26cc43d09b14d0e0198064a67f0cf482390fea6630c749a1531b86da3cda89cd13924b14c3617c919ca2f3126c343832722f14c2e2e59560a60b4454a554b1d861a2c72980c5330a7a1b5297cd2ef0f794ac612c826725614b7620c8010a5b7001c3bd8192a5ab39f436852d1abde20fa70cc43d1c314b3634a8722a5830dac7a24b1d86222c7295fc31f019a1b8c95f4e399fae3ebc12c8e38a5470cec374848b091211fc95180e2a57f0bcca1152bd84324af295cc5ef04124702950c5f3080947c603d89469b0b4a4ca6d4091864e02448f845f19b0a30cc2f88b6e9b0b17bc9dd4aad80a211fc2648d8515591ede3db837e821b00e4086527f9aea3a540a68fdca4fb03d407d8254a4e72604152897c9f070acc157898c9cd70acc81444d78022138426b46af8d5e3e0c0d58e6a9f073e0c7454e1789fe570a56bce1704862b5a70bcf8704b2385a76fc1ab1dbd34be6a181ab1a5d156623c847b0ab145ce78081df1b413e0e35781a71ccd39ae77d81a51e751ef63de8e6b29623d12735d173034e39ba72cc37506ee10440084e4da6163e0c72681a7036a3962726ce6b035e39327c1d30b261a06dc7c1526382e2427a918c5af0c2d3c962088da3a42a383420944d189a2368a791c6510a921952700c32714751106918844114ca0c7455b4dff9e4637fc7004f239e4637fe6ff8259048e3c926ffce03048637fa92ec1d91d61495e29985390ca908d628a869d004a08d43315237806a222a918c44114fd48be24d84e8a4470f4c9c04f4d84c23d3290bd2ff0b294836917920d04be09846fa520d9c4609a474252098a7a043a8e3c03b238d47ee27d9216926b10f449a51d9887a18d28eac0452ab6026a8e7c555276d472634786dd017648628dfc8830bde204c31850dd85c2437417251599596293c1938b0295e310f42198af0a0ef13fc84e47618ec2213c88c4e259f2a3a1c12e8e249e5f41dc8ac471d8d2a1c7273fd11f058939a673f8149029e39a273fcf2f028a39fa8dcc08f23e146d626787dd086249fa233c4cf08cd46863f0926aa33f1ba4174519d86aa1e843d48b71a26e457caf64901840e0c44431d19323d51d5e43189010eae0c541908a788eaf2dc4537468983361a240ce4353819a0c143ab8352a33712a434a872523a94656240905f22dd462e15e8b0b0da145f619d92a89927186c64951618c36488a8a8c077013529868a88311062629828a8cb4d061e2a7a8a6c7230c821c7288dc521029a408a875d1550d9d42f607c935d27b542c6251848ea0f34ae49808493146d41de37286e90d4250049568553024e005406295cea0eb151485d50499f863c140f08ed49b9f373c2cb50459f8641147c350478dca1b9c8a892cca08b0b4c782503d886255c413d4e439c86349a7c2cbeb1f093ff62518ffca043) (ReplayFast.packedGroup 6 0x30b45d694130dc64b2c61587430d0644f40f88276965737249058b811fae3c1405281e31aea2ca6a0c8ed494b30f7c30c80d714b2039419e95d91f86181c5948fd716560c0c5d2841f17592cae5a8841f16a92ca65ea8bdf083e3f5a52cc3df01ae03944fb8b2901c23f0c5958a59163d2cde92f8f44965337244dd808f144237243038fe703d607c47828ed5170210641d194a2957301a44c58b291ae929ee5a88b4506f62d6a25bd54b1fb90f7e06b80e707bd11562d8947e885b10b422a422f81ca08ba216c42d1b710d0621a8bd4845f0d047e185fd045e572c59d43df90ba3f5a18acfd7062a307420f8c28862b3f5c21a84b6845f2ee45c4831516cd035e06b822f01da4fd407683df166e29ec5a783431f862ae4189830f03a22db2500ca0114152d3e27988a92bc201a46ba8b1193de016c4c04ab592ce016c4ad4a7b96220d0c7e18a7b09e62ad45304b3787be03b427994bf013a372459b8b4f2bc201a46ba808b2be12d3e045808d247207445a74b37813a41746e44b2d992a2a340478a5e95ff0b1c7cf4a9984063d123e6d52d15fd1f1e61081d1188d13465be81d117090f9e1648f9e84ef0a1476a422f845e035c3e38a9901d611047e1834725be0ae47cf931b06c209dca5e95cf0b1219942518fdd291e3f343e684d107cd1f365a88c030116552c9ba8dc889a32c545d787cd140e13445154b1598720dec6074a9981d62a842208fc3068e4b7c54c8ab5885e3f5a3e3c0eb045e21042208a7f15422adc5599211108e44a4a378ab4845f03ac06b8b1512de186411787c7013a37247eb88330b12088cacc8652906701a40528d748f8f408434a86071066557437286e705fe0d741b0931b2bda09dc2c487c7231649b432a84a32a1109de0348d75029e262a117c695227a4b7c2c384a9254a0d741b38fdd04ee4c9c7a28ed51f0e04ec1174b2980b6281a58ac0eb2c092c4654b8a790686297c18e8fc295630b0c7cf4aa5a8062f5a540cb3503a22cfa53ec08b04163d1403c8dc8915327c40e889fa90832c5450a483d936a07444df48378faa074459b47d5983a082c5a847599562082c53246f9839e074c0ea8e8287bf1d5c45440d787be035c0758ab514fe2ac4550960f2bf220f47f1881914ca082c7a2931b1932525c0f48f0487bf035c1ef883687c3177c5888fe287bf03ac1ef8c410f3a307a1efcce119ca0f7c60e8bb509aa03343708b61256e1d6489487d50df20f847eb43df87be2e943cec4351fad0f7e6708a1503a213542dd827b1fc620d404f927b07be4adc5b143df8d2a479c29b8fcd07be3f5a25bcc1908523f5a22acc0308763f5a1f3d4991761035e41b80ed01ae11544b88eb512d203b44ba85bb09aa3f8c54095030f4644a43ee943d0df22a0c33584b7086a0f9c53e4455954a074422a879d177603348b28b6a8f3b53f44f34455954a2104a6f8fc308aa08647a280790f3a372222ac0cd08a921062dd8fe3150221041828b2c908327a43ee88410f5653da552caa5174e308ca2a8b52954b46447e18aa504323d1403c8dc901162ca2552c0cd22ca26d206bc96501da27c40e889f901ae547c17f85bb1fc62a949338b98954b129c5524b3d98023f5a552c69526f6224a06bc9fd0b763f8c06b8b9915031a54253939c81af033413d8835013e456c06b4837967a2dbc7a28c43150208645b78f4518862a0441b8aa513fd2e4626a94f096df2dbc7db8fe2954b0c7c4ed4a7b94f62a925b7cb6f18862a065408b97177a2fe25b7c3431f862e445cd8b6f15292e6e2dd8a8b154a515c5314b91957216ec5b78b9b17fd2ae65c88bdd060a2eaa540ca9115720c1c5404b9786260c7c5cb4c4386863f0a5cdc31f06262e6a5c8c313063e2e4259ec0eb167a58342db93ab1e8a310c6718ce720fe14b47ee862d1fad310e6218c1d176a2ac462084d5175e4ed2b07cab504f62a82b06cb3d1fc64eac7a28a350c563f5ab05cf9f1d2a455c0a493a51ae957e655885bb15414eae0fd95f896232c4462093ab183d581650a896f162b074451b4b11ac0a2c542dd8b10967b0d0c59e50f189fe43c2b04c5b10ddd581e0d18228ac0b16f42e28c1c8f8b13fc3e2526586464992b00c67125d6290a5fbcbf70b7a16fc5ed4bf797ee17145eb55f988824c6aaf7c20b06424c6aaf6d5ef06ba57b2af9c1e11db557be7cf83651f294ec604693b0967b11047e14b37987e082c5b145ed967a17bc2f68b36967b2cf45f055ed86d63f0aabac3cb2ae957561018f4eab9f1cc4aef55cb863a0c8c5ba55c38e6613caa10c5f3083e023ca1055c184421cc41b755b986be0d8c7944bf597ea16ec5ec4a5996560c0c5ba4a5594aa0c4452c4fada0c63eb2ad1c12f1d2950ce08194329d073f9c7418dc8ab4316543275599811602345aa55978b4201042a381e52b0f0464a9885f696570c041848b2aab031aa479e4f099e121642a70c207163d1e969a6899288c34c5c4b144078f421e8c3d287bf22521fc4a70840708c211b41d8557d8fe62582887c9c906f6272a454c33f1f851f263e4910f115155e698583f8aaeb4bb4172557380b626421e7c41d079d22ae21c88aaa44f0be44d4427d864a09f25b4c725244d1e5e3cb8b68aae3151cab95569826655d298fce59263d4a8e27192a29f070d247c14c938a36324a625c621189504a62418128a9f7)))) (q (q (ReplayFast.packedGroup 6 0x186407382cb043e088c11781df02b23f8c9f685e124524fd429a811e82b30c547828159293e3722117c21f09e6039c0ef8fc3045e3f8c31d864527da17847eb904f1fba14dc53083a91f9908be7e183151e0a0b943748a61045e06b412f431599c6339c186c0731071097e74a90a5061908be4c9830f14a9077e10f84f300f220cc6e4415982b206b474a816b02da055c8528d751fba3b54aa5851b2b6d0566036812d1326064c0f1877b1daa1d9c0b1815702c23f7474a8d750a364e2209ecf05034616dc38181cd0ef605640b8816f0e8a3b547ee87eb1ae9047637494ac818b046c075811b09e603147a288d501ae046c0738ce319ce2cf408e822f04be54940ef813d094e1a6415d86d30dae14bc2bc83cb09920b8c1eb8acc84bf440407382ff27ea1e5c09e8a8914be2a448d88a96845f41cc7a2411d818a3d1408d80e7023a4fd409e81df94be082c548413d954a082c540411d827a046a062c11b09e6047406b811b01d608a40d1822f04de0c5488080e719c6339c1a08fc32a4a0f8426486eb0dda03146e48019288e49040ef8fdd04be552c1a8d51d1511097e7cf90a523ca3a5412f8fe883bf2c2c6c29293023f2fac7f440c5967a08a40d1826f062a3e7c8808ce319ce02240ef88d7018a0d4485295bd248e51a474a8fdd1aea060c7f1911b023e1dac30785170e923f9c29d85c70da237ac5fa43518452068c0968fcd061a3a5407f87630eda31cc1a843e181d608a426381bb05c90d0607580e700f237241a081df96662a2208ec0d7023603ac11784f32202039c08e8fc308e625dc4af897128ae25d208ec0eb00f2372411481a304de0c547cf812d0682077c25386990dae49bc0b695bd1daa3a5408e8fcc868308a40d18b3d00f203146e4826f07c256f47ee9247068235d21f0c229025a3f341868e95023a0d4676a926f02c212da186c16b02da12da08ec1a301fe1d8c3b6811c83bf0ac4505411d8086077c08a40c584de0c547cf812d001200fc062811d07463b5402b817902d63f7474a91e10ede1d9407f8fcd04be47947f4422f823604f4073822f06190c8e04e8b2d1b910c361a28fc31c6e29bc52f8323152d08be06b811b027a039c11793f505863e7c814945d269e29f44b2422fa47611ec82642159402259a0efc1e303763c120bfc349068a3f0c52d8b23061904f69fa812586920b0c94c8f9e823704f409280d7023603944fb817f157203948ed80c319c6077c34c84a9103e47348f741df9f060f9a0bfc0e5066e27dc7e1910102fe577ca5e959f09464a3c7e68a7b0622077a0bfcfc3220209bc0bf822f1e8a08542688f9e845f2c5c10790da842b04b430c817702be05d40b48fdd1daa35d474a8545273e1dd43ef83411c4105fe10f8b368237049407289f7027a049406b822f1192046ca1c8f4519c6339c55c950d0952048c76a8b0329de3f0c1a887a1226e01e46e4817f163e2e1c0f886dd0e8505fe98a8b650226506c580411b919215ac2c48fdd0d4e186410a817f025a338c673815f02ea05a476a8d751d2a151402085210ace37543fb876d02360c247e180791b92078cabf8f04842b087c7a294e1040e2d9c1e88b6482ff530c7a2413d824a035c072821502fe039409e83371f864404061826f07c2068c49b8f45062a3e7c26886992b3e0a7c93781611fae3f746ba83af085a3032268c4d1062226ea268c2b1188d0c560ba816902ee057c6ba8e951fba3b5429085452ad1085609283e10346039409e83150d4e085449b8f4509a215ae9f78f9e89a304b40ba816902ee057c6ba8e951fba3b5488d85210a8a1dac3ef856b06830ebc7eb431581ca0854117d3ef15610856072817f97de0d047eb413d845604f47a2413782fe3b52092c0d7026e04920efcb15184104de07681df12de04dc880832d1f860dbc15c87c7064e08ba09bc1df12de08547e1836f062a0af409b431589a20c84117cb5103a22d8a10ac1df12de3d141ae8841026e16244dd86f91e0a022c6e488f10caa01dc0c381c1215104de55c8587095204dc6e49447013a110c89641df81da07ec111931b157226ec0ef940925be25bc19387c683bf25bc19383211712447c2684125824a035a09ec21517de085c570412581da0f840928f450eb220dc88f813d057a0dbc19681df1b9208bc37c8f0511e206fc860422f8faa1e745b041df9e8a26ec0ec86f903be3b5478291031fcd04f688f8f450eb22ae425481371b92511c2218d75027a3f0c1b79159057204e46538ed4827b0bfc19695ed194e584457e8acb2bde2b5209bd11f1e8a04dc7e1836f05721a0a09bcce319ce0bfc19695ed02463b540ec81371595049618a83e119ce07ec10e836726362ae47cf839b024a511c2218d75045e456409e81551daa43b47ee412586c20d9c7cf81fb26360f8410e8dc9024a45644dd81e703e63c147f381b92c151a0e34181f303da578a341ca6528f22d9a092d1010dd2049476a81ed04e62c7a117d4730f721ba423d88d31bae50aa06bc0d701ce08ba1efc1a3010d08be52c80d7045e3d14595868307be2cae6e480a71fad08be06b8a59045e0f7c341c5fd04ed0f7e4dd80e517e62e5418e827781c23f0a117c0d707be29644dd822f01ca030c07189f71b9209dc341821f10673f5c05292131ae91a0e4198fd684ef372404781fb05fe0d543d091371656) (q (ReplayFast.packedGroup 6 0xe9c0b08e14851b1914a58419582fe06540e58f450066021c0388b2a832b05fc7eb8f450066065404380710e0506560bf8fd71d2a3d140d181c31e0a06547ee862d028e15542d185c7074e0a347e68373072a14dc3ac8ed50bc617623acc147039e1be22f1cce319ce178c38146f98a42151471087f70ff21db43b281190002408a2f1c0f70aa6520484b865b28191776070949a8b8f051cad28fcd07520a322aacfdd0a423d140a38fd71fce194c2e383a727361fdc3fc87770eca32740019022832b070c78281a30066338c67393711f9a06547f386370b8e0edc1df85dd025a050c9b08f9f0d7215522eec5c7074e4dc41468fcc832b00cc6718ce7032a0e9c1db83bf051a04b40a1812f1f3e3b54aab8555ab4e123a146c4330f19065601980f3025a04bc03380491da903ce07987630eda1ddc00290ef1daa37240b3942682ff05640e4817f1196233c29c812d02ae3f742ee8fe71fae18847f38ed50072512c0438f052b0a01c42d08dc907fa25620bfce9502fe3f74290927f1fae35d40ac81c919c6339c0ca83c5007614dc91585a50bc106561d784e70b8e06346dc863b1f9a3f9c2a185690ff21ec4219937c82ff240c0ac411fa6d64ce2085c0c5021605fca4a8fe31d2a047c1468e951fae04b40198f791e0a06b429393711f9a00c41f28555074e0df43da8807032915569b88fcd07ca00cc7bc8f050b3e171ca1386190c7e37242e485e31fcd0a367ee8135165104a6146848e823f3f8c0198f791e0a06b429384e71fae04a47ee86270aaa0e9c08f8af10c964e9476a95b50d07110c6e4411f9fae00cc7bc8f05035a167c0b08ed50a8a047c42e45559fba3f5c7f180331ef23c142cf8b0f0b8e087c3259427274a15546e445df8ed61f7c1dc411f80663de47828161043e3b5404390bb023d05fe08580c51e8a177c0bf93b31fba04ec0a88ed51f3e012464d417f9fc63d147eb862b0066512c7828da50b3e05fc1d386831fba195428d852515e2056c76a46839fae3d147f1937102e63f3457883e50ca21344563417f9fae171c32a817f02e610e457345df9e8a042c6718ce71d2a177c0968143028e04bc7cf8fdd1daa01249e195570516301ca1245df9fc63d1474a81b3021603142ef83a71fae18ac3418fcd26e2195437c843316251be67f18e951e8a06cc2ef83a71fae1a0c7e693710caa2bc402f83730066073403e80f9004a1be4381c0a71b911be67a281b31fae1a0c7e693711fba338c67384330d463f9c9c7940d29360b7c8ae468387ca1e322efcfe31e8a3a540d98fd7025219542e3c433180904a69b88fcd07ca10e43c6410b825200e40ac81c50216159e096908e821735d47f188cf1fba071401c8f79010e3c14038859f1b92159c0858ed503c63fd42b5c82b1f99042e0e28039010e004c0ab810b09f6049a2b3c97902ae155683a8ed48a4b073c2a285690fbe06420acc1591e8904f66f995312ae104a66ba80c5025204f226bd5151f3d04f609e8f4482533a547f18ce319ce04a40d181ad061a3c12094c1291fad0ee630d939882533a546ba8ce319ce135c7e6803b0a4a04b493f8133029256f41dc83b31daa3e7ca15854f0252431c14681228a4b00ec2938d750b1e1dac3a48195886610f47bc81950b91135e74a85271aea338c67383ab07ca14943c687b5025a49fc0998149100e3b547cf95590a9e3f9c094863f279e049c140805521ee3e4a268c1d3039e372476a815b198d129e0dc847380ee20e2216c12d21390f9e01a935687c314e40e393f086831d8c07f43238346222a12fd2411b9108be1d4837c83bf056c9d141958b3e3c120c9c1a30bbd05fe7eb8fe30caa0f940bf418d8a6e49420bfd5bd1f9904766ba8e9524fe04cc29691751da9046e09a8fdc81af09cc8f040c58236031427980691aea035c08e8f45032625e409b92ef11961ef209bcce319ce0c346d2411d81d6089206bc11b018a035c08e84f300d235d416581371e8a064c0bf85d30386232c27980691aea3d140c6819399c6339c0a28139029e054c74a8ed51f3e3f749e7854f0a660a2c1468595094e15520bfc0d70236031408e813702fe13cc32a925727ea3c8c2ca417f9fc6068c27980691aea3a542c787690f6a13cc0348d75299649e47e685251fad04de0e4822109e601a409b81c51aea3a540a48f9f27ea0b2209bc1bb038a3f8c782859f034613cc0348d7505963a542c7807d0ec61ddc0c9806d1b92039c03c94f91f864d9c76a4125826e3f7208ec11d1e8a13cc0348158823b03ac11540c58236035c08e80c4823f01c46e4411d81ce047c08e812501d60c8c4cc904d08f248940bf85e10b0214e432991050f7905fe6d28da30ca1049608e8ce319ce0c3408e811f1e8a57746d292550f79047608e93f501d613cca658f84823b047c7a280e719c6339c0928fc3023a05fcaf081950ba651947f494db0cde081c189958316d9065607395e12a4a48a446193c51e4619ec4539574823b52fc08e4125825a0b2c09285d3038649540c6cf051e8a13cc74a808124a23f3407987630eee06346e4924102b335d409ec0a91fad04967a284f301ce0b2c7f18159039a429471994cb1f9a0494af0867b1fd2113c1038b5c824b3c141a48f450df2049409e894d14ad056616e8195032e135c91493f5209a4f143288f2308f619ec85e411f89e6) (ReplayFast.packedGroup 6 0x3f3429583ab06fa1ebc3b680a51b9208a4095904681ff4bbc003406d9d2a02d40038003010e154c65183d3270e049c0af84d6800f02d400180871fc6001c7ee806d1d2a071407f93511ae903fe0368e95038a0f7407f8ed51fae53ec3fc87b126fa15aa085c0e5045103fe0ab8cc701df37240528fd680db03cc782859f07ba06b40368d75274a3b5409a80f31e0a06b42cf851b1fae189c08585c880db146c1ee911b0ed61d242e486271fad001e05a8003010e03bc76a85490c7e3f8c1ee88cf1d2a03cc782859f035a03fc09681331aea56546e4804300da202c3bd800703323f32003c031000d03fe4678e9501e63c140d685270a9218fc0b38dc92a461d8c2c780ff1aea3f340bc8199877a521a0b3c0f31e0a233c74a863f02c63e7c0b38d7502f256520b3d3890ec61db4095416382ee0d9c115412b808201e47e181e104e60452079c5af022d03be05a80030c7e021c0b18085044d02d600180871fce03cc05a83e11aea03bc7ee812b1daa05042a18d7507ba0fdc7eb8fcd2a96188428f8c6926f904ae00180f3016a055c46540ef800603ccafa80b581e63f9c0438e95016a3f740778ed507ee04647eb8fcd0f6a18841d487fd1c41046629083dd07ee3f5c7e68031045d03be7f380b51fba150c74a852101e6000c04383dd01de3c141fb8fd71f9a188401883a906fa1ebc3da87ef0ffa312c2b48dc9025649fa05ace95023203cc7f38003010e0f7432281671daa02d4ac283f71fae3f340cc8d7503bf05e411341998a5600c40998041075653649ca4167a1da37247eb80a5283235d209bcaf7087a2bd2077d2ef01e502d600180f30c8a04642d49162800f4254077837106fe001c05a8e32823303cc0e4800281e7000c7f180f30346046409b8f05035a170208cc0f303463f9c7f18003010e0f746ba8167062a3c1401c88cf1fba146c30d81990ace04620ccc8cf1fba42340ab8fd71daa06561d793d682cf3a547f180f3035a3c1409bc1a3062904666ba81951f9903ce7f38fe30b36000c04383dd01e63f742a1861b1926200440287770fde425408c81371aea059c0cc8f052b0a43bc2fc8dc907f6553a0ccd5f70a7a14fc7f48fcd0a5238ca0b3c03502d6426c78290ef0d0504de08c8fe7010e0f746498805212a1fec9be8fcd026e3b54a7d8fd6826f000c0ab81c5211904667f3808707ba324c402876710021ddc3b680031d2a446c6ba81191e0a43bc6e4812b1daa04d4002412b82c201148f7937f284d046604383dd192620143b38e95223635d43fd88010eda186c08c8ed5026a38849cb80ff074e37247e68045248d046674a911b1aea000c0b090fd022f06ec96440f381e6233c00140f39fc63f9c001808701e635d40bc8e950a4e0f7408c8f05022e149ca1383a7077a3f5c7e6955900621ecc1be411999c6339c0dd830c81e73a542938fe70006021c0798f0502563b54ac280410266151c25a81188257149c1ee90ed022f3724877877d0e9255647eb40f38a4e000c6718ce7037603cc76a8133271225e43b181770eda3e7c9cb81171b923f0c706828c81e701cc00181bb010e058c4bc8199279e05247cf828505024b62001cfd702563f7409b80f3000605640438f450c5a0f741fb88cb1f9a04b40ad851f07523b5430885451e0a15a426887f70ff21db43d8811900020df2095c12b026f000c97c8e951e8a059c7ee81471fae000c04383dd026d059e74a800301e6059c0bfc1a311c5059e0438159000603cc0bf8f051e8a059c76a812f07ba0fdc0198fcd01fe1e343b183a72a46097a0bfd2ef0005059e2a488b081e7000c0ac80f3034648dc97c40f39fae3d147f386250006056404380f302563f740b38f050b420fdc4658fcd025a056c1d4851f0a4a3b520b3c0f300060f9c0ac40f39fae000c7a2808707ba3a540798fdd028e04de1fb89331f9903ce74a8fd71e8a1c0c7a28fe70006056404383dd026e3b5409783f725de3f34782878d074e03ca09bc15902ce5542001cfd71fc605fc7ee851b1e8a18a40018159010e0f7409b81df1daa04ec2a28769014e171c6e48f05037e485209bc1371fc63f9c2cd817f1fae3d147ee862902b2000c04383dd1656324c40087ef0ede3b5409d957108461a8a3b7c03502b6110a3b4c1a3220a3692308c1bf220904de0d1813682ff000c095d3b302b1000e74a8f4500063f740a38fe31fae18ac0d98527010e0f740958ed50a8a178c0538fe71b9205fc78285c78b3e073c970819082ff021490a412b9d2a3d140018fdd028e19547f18fd702b206cc02485c7025607344bc8165014e05fc2ee8dc88257154c2d7910527c604ac880860e8b8f3d147ee81471fae06cc293808707ba3f9caac810b900a1d9c43f802d1c65000e7f18f451fae18ac0438e950366149c1ee85c71daa04bc2f18fe7014e37240858f050b3e073c2e48801100a1ddc3b393c1000621fa085c10b2429178e09781b30a4e55640ed8801100a1db43b39395000221fa2e3d5d302b1155682c861086571fac7b794fa851b251ca0b4195aa964df419583b882ff3d14a16836f1331042e0428086818b013c8a84087818a042c0bf8195010e0f8474a4087832a07240bf8033010e0a347ee80711ef23c142aa863b1f6d15562908fd71b923f9c31083fd0b4207ac81c880f0ff61554096955a8aab150c4ac85691daa))) (q (ReplayFast.packedGroup 6 0x4bcc51c89d1147602ec3e7433180de0af41988c390e5a1a6c91d4c39857a30fc4b98c3f12de0adc151808512ea25c44b08c3912d130fe198821d056e0af46208c69187e2e145b1832106d64c82634c2bd056e290c51e89d5099e310e33389be988315b40e88085142930e63458d0a986325d4abe8972985b199c5204c2ba5de0fe25f7c26d17dd308e18d831716412eee3c589ca962b2eec58a4c218f162762306c5a30c19303e00a8ee697cf2f9c3914c0d84425042603c9bf131a45ac4ea4c058e624b0c2c392d4980756e47cf4bcba90216d45e54bf5842e2fd2600c3372a490ffe04783fe97f310e46744bf584162b125f9c42717c12fbe98b8b8c8c37186c7ae41519f2e054479d4bdd9702132234dc47b0d3620b25e5c1030a2d2f16332910a87ff109c2f983fe977b579486e4bbb88624b424acc95909692ee62e993e2976b4ee49e7864c97630d9c9604bad9f5e09cc7f94867899e219a2f6c6190bd9065631081948df304d437c4759834a1d62226c44d2c012eae2408baa8bf74a642fd47b584ae1ed23d8c7250f6115560d185548773146c1dc45b58dda16d22b3c6930acd06361fb818c8d6b1ad473e4bab88ea43aa5d3c48723292e961998f2e97371394a7446fb899a1bea11ac51304692ab62428aac972f04cc6814b91841647625c4c9c11c32291a235c31308d52df663a89ae96f7154c3294b71906a2dc441f4b17860e2c5a235c7a108d6027c89b84b1095e4fa216bc4b1095e0b5a227ce091eaa113c7b54b77899e44aa5b9c4cf16e51ebe39293550f5d2dcea2f91f296df49ac82d926b08661f8c3dd928096d7083c9464b67887210cc5e2486790ce53d25b2c78b13d12d8633892eb145d2d760e88a2496b707444f44b5382ea1b5a3e1c48908f6373a24ad28f21ca1b42228c4d506f6125433891c508a1137626a83b08967039c4b9449d8732127426e80bb0d1612cc3e14b4f893a0234a954b3da8aa26ca380cb770e012cde18393ba966722b44de4b298096415a587cb0f14852c8e1899534963f25dc569c1d1143917ee8cc90288bdb17b42fd47018e024e9c5bd47018e022b4a58bc31f12c92b4e5698a6e880f101c1ac43e387c647a258ac5bb17212c4e2dd83550f4644a45c84b0f943607444ba4b0b936e07f4a244b03936e4694a8043b18dba1a1ca6083b0915322a44b24afd91061e84a714af7982a108c6184af5951a2a5c2f98a5e8bbf14842ef911a951307b45444ad580fa4c6255cc4fb15710a2e07180ec82530a2c0944acd8a72072c2f04a5994b22f5255cc5050bc1296652c842b083a2f1a558c47909124dea52dc1c314b52a96058823895231e2c4f34a899f9e35ac1d68fc4839f073c0eb8ef6950300d484e4a7d80d2474c254804b07810dd61ba83772a8529ee00992d294b701cc8c4471988221c641d0929c94b32f2c20d8bde81334dfc04c46738a6a557a08cc67302323ada52bc43315b5295632c8db692f306fc9e94959a77204ae0959166929f013c6ed411d823a39846a1814d1e7915ae043856b1a85253618e8bf2926f068c0ce493383e2166c1bf48f19b8606a46d048e38a3653ec2cf92208ad715ac79d48d583c2235246bc58f16e653ea46ac0791f7922c6023906e896b12d4ae4488b80b62f42339c1190ce63982294d0950a5121062278e2e8c2f12a4ac7912d0c2d20de00991010c2920ce7798f99035a39ea415c39f23dd207e7668efb03ca3f4a405c4d721d1201e74881ad1e01200602791ee83db20047e383af1ad1078e0f681e290030ea41d58d6c8fab10bc2198ae88f3b1e747ec41ed83da366c0f08da083db07b40f38eb08f8f34546b781ad1a65091e3da8e73048e37b23dac24504ba38420f1cdbb1d92078c77b47038e063f42159c2b31f0627ea3d9cef71d0e06b47de476f8ede390a3d8c56108aa49a23d7c56123bd1ae635c8ed08f3b3a340d68efc8edf1dbc09a81411a291e5e4908a688eef36540d68da08eeb14840a693d9223501ae03591ee8edf3a346b681331d9d1da622290b08e430c5427192f50e4211ec0914749999e1322381cefb035a3a2a35cce47035a3ac2341d05f295119ce0998d428b834424819845c8ad702946d445678ce6442a128cf811d1609447144555a8860a5c1068ac48a5745549f3865b0991135e272951a89a3167407144b5896a36840e78d9a896b074c92e43e78a9214cc2ca43e19bae19ea043c0871ad6029c6804391810a427a1bfc5472b0d0df69728680833302640cc8d86862b1204262871a851b083c486425fa4524982117c59b2aa9077e09d8d268333013404c416799ba33342278c6c827b1ddc002412ba2e607540e98dc4823b047468a81531d1904760a381451ad90466af38145025e349a085c5430a8e3b3a07fc5272116163a05ac3a70721021e05480a31b7d01b62a3894f2751001e2cd813c8007000c05a800700da071c31d8539218501b605a8003000e18ec0438ce319ce3a54036812d2c1603fc6ba93a51daa04d47ee852d1e1a43149b083bf0d72123c01995a681ff3a542d1863b00b204cc93f811d1daa1524876855480db001c05a8003010e01b46ba80ff1e0a4e9476a8e950392042c6e4812b1fba151408c94cd1a8904ae31d81de8217072431d810b293501b674a80b50006001c043806d1daa3f5c07f8f05005218ec1ee83f70392) (q (ReplayFast.packedGroup 6 0x2704190878689db1ca488f901d099e258c43689af1062199c54842398572447c11c89cf13ae27142498fb48473021415c80e5047228c450d89751b9a270211cd11f016e13b4ae082ff0e52447c3c39507047208ec94d920d001a41da276c11310ba2a4427687e3225222bc333878b135d22be4b688b712c51e463c8901c8573039447582b9116a0ae44758a43115e25cc64e89e8915f133c45748b5970a4c0c6228c470dba1a3c45a48af92e609e461842b991d628dc4758a4311d60ae44ea8b6512e50ae652182b9099e22ba475c0e511d60214b0248eb91d615b44b048eb8ada1fcc4ba48b5956648645b148af93aa28f4621897290f3324c590446988d2510461a47cf8632275a3c8c23b2a0e197c369478f8c4e3cf23c3cad72bda1e167be8e228d5b0964720446580be463a1aec3cb004a0b8c11b9574864b02dc19795c086370a9c8d34319948e27ac8f18974858b493466391da857302dca4142a9971228fa13ec9771762257a136c0b9255509ae21984cd2465044e26684cb142502de0728113057a0ae405b827d08ca263a089c0b704fa044c135898f056e03ac4ba826d13d6290ca88930f23462fba135c1130552088413e872d04d60b1445a88b304060d7438f42c581d60adc13e82c504db31141368bb6858b0aa4396822104fa0d742b6895312a2080c38f426b822602dc5298b070ada03ac5804113816e044c15b827d01d602143e6826b14a24c5c525426b8ada2632089c2a904fa0a8c08982c504d603ac5598ab714fe0c64538426b971609aa162c2a30e5a03ac1ae9327063629fc538878505890c6e135931705e61e3c7c342c5858a29fc80e8a70858b21e4135ca6d0fe62a0a089c27d022603ac54c84cf0ada25fc1924113858a0aa4110827d0e5a03ac1ae9327022622bc101871f11ee09ac475420389fa040c5dc41138e5a1ab419240b7854609f43c882b9040625d44f58c2313ae270492d81130f0e02da101c7910552080c18d827d12c6117e39886ac863703ac15c827d06360c7e54c8c2107de0c7c53b431b81d60ae413e831795320fbc532420386ba1cc415c822104fa021438e96130db6181c47c82a3057203ac1ae8c07025a293c5dd8203135a273418d845e84070c5c10187cf2bd9301e4d789c50642080a54cc9e514764afc4e84a77899e299437080cd22923082532c4cf13da271453b89de8f231e44521879112ea03ac2b68a3884db09b45c3479181d61e445328085153225ccb0284cf256620ea54cc0eb19464c5c4b74a658f220aa4532897305521e44532808506d603ac15180cd2c0a301c95685e50c0e11c45124a65810a0dac075822119464c5c53282f31531328e2b69604980f04b450c89bf13aa301c23184ba993b133c4bf48f9825a257c4b0811311f12e2e267931712e64acc522497fa5661e2c5c54325864a27a23c8c0eb04fa27a44f283258ada258a154c0e5064a0aa413e82bd131e0ae415e846592fa328c4bf432581ca0aa415c827d06d60d9c19289d713d625d451f831708c90c961b3835d06d603ac13e82b9064a274c4e282f30f210c9615c8a91193a119410b8f4505e6258c19289ec993b4c9c80e896313ca133c33389ae96eb1ab45ba4a91952225c2232c21708c91f3e17989ae8d5b0bcc00142a981ca1ab452186ad05520adc4c686ad04fa27a43e78a3c8d5b03ac67082a904de09f43568c9d13ca1f3c51a46ad854609f415482b7262e126c4bf89e728a6158c33686ac99c328e425ec56d12e90aa615484bd13a921e617995ec897b03ac154827d148627a44b98a3d146e24d492d42a981d609f415489c513ae4c5c4e842a981d609f425e887912c60aa44ba44bd897a279243cc7f3093628fc43c89ea897b28e44b789d1097a28da3c2c3170f09328e3c5895a8ee34dcc3b84c9d93160adc4e847d1a6b63e2a101c12d04051e4610b8f4488cb0d747a7431986321e4423287d090131e2c4b747cf85e61f3a101c2030226202247cc203193a3afa47bc8f711f21c7a404ceb910124ee46538edd1e9607ac6d54c9d90124ee46538eeb1ee207ac6d84c739c0225ba13ec0eb04f92c7e58f8a44987f1294a154c3989e617548e34331a30e48ea13ec0e506ba09f41988c39131626ec4b7820306d60d9c8808e011e9d30e613e8331149f0d9c4c589bb12de31cc4e847cd8f9a293a41dcc9d12ed09f6072827d05720cc441d89c112ea263c5218279143630e46498a469873126c8f6924d147e17941028563267210c4a94483b84fa0ae4151883b12e651b44bb868725ee02142198968907709f415c82a304f230e461f89c3137e20ec4da4c3f987e49ac3f08883193b15b45224c3f943a45e450c4c39a8da09f661c89d7187230fc4ba8331054627044c7827d148d30fe1988e7e987330fc88f8c39135a25844ec8c9584f2272c649c883234130e661f911f06620a8c1b5835d06ce30e44ad897b23922642639c1130642080c0458eb9194e36aa61ccc6912be25dc61c95d498d309e42678c4108c6469c4e18a77136931069638a1d0976270a342c685142d30fe19882c48d5b4454356427d822609f261cce3b12c10a0e1419346976325c470c89608f9f085c5d8433181d6039415e83310f9e25cc15e8a37056e0af413c8a43099e30c652289d514ee28623e7c2b706621f3c4b782bd056e0cc461887cf8ada) (ReplayFast.packedGroup 6 0x4a2484288030d7e1aec11481308acf0f3c267926b226651dc974899d1336267ca9d89a489db126c98294f489b3216c4d484eb133212f41e784ed1342124c81587e30fca44a43f884d9134e19aca8594ab132e420c4ca44d9879e13b44d0902b0fda1eac4d484eb133212f434a84d9132a159c17789970676563447d928901c616bc24186888acf13ac4cc94ed132513661e784ed134240ac3f687ab10b626a42758999097a420c26c899689db13b498889a689db26a41e784ed0fe62652276c85b135212f41e79083262e265a275c0e5097b0f3c25e856d12b912f625e89a689b30bbc3d244bd89b212f42759227133113ae88f89a905e6265a25ec4d9097a26643948002897b12f41e744d987de26aa0c2c2c30309110601c920929fe1f5a1f7c44112ba0f3c37f83ef133a324c4c944bd89ce2112220c0e513320f3c4c98311052e4c344d443e3912e0d5a1e7c9a3204e0f3c2208313135257744c9808b07c5117e17c8f9e8883117c4d143cf935612f44cc89a301ce25744d4844113460f3c39389a6879f268c22f84d9132e12f44cc83cf1351136625e899913464404073899512ba571c1529098897b03ac4d143e385f20d543d0809f226e0f8a1a9c4cf05de0d4a25dc4cf262512b643d873884ef09dc6e44461a07e11ba1ffc42706220ffc25784ad237211b490f445f81ce2572220d04113250f3ea2a89928777044c275431983f60c6418d4399836a06a477e8f030d523bca1a3cda5034e06d478f4333876a0eec247432daac60cb475581af1cb90cb60d581b71e3d0ca6214842317990c9607c92ec86433d9c7b8901b0c5a404a18fc31f1eb23d8c30e8f64863f0c7c31386211ed10c7e30d8f5a86374024312862b202d0c66311862d20190c5e5fc8a5885ab06bc6c942b983fe4c6a154c6dd079d0a769e98e4c844f02dc113427d88c652ea136ce0f0f6a09641218de88443424c56b87848033006496e41f388763d8206dc76123e902ee62481d1184902de07580db01ca25d411080bb01ca036c13e80b703e62accae0832d08be29fa110c0b7017609f411080db01ca09b4ae082ff065a1cc496f8699282225dc4b3896316e2126470e8bc5115d09f606d80e512de036c13e808501ca25c44bb896912be17bc11c8813103a44dc8af923508c64ce213ec2a904db036c0f980e512e5036e06d827d147108b6040952e843b0204a6241f9a5ce3eb206dc0bb01ca09f410e86ff04da110436e82b90d3202dc94a89e51376036c51a87310005036e04580cd257617bc1058847109621343ca8781222e0b540fc80db045a044405c829c84db087437f80bb05721a6413e80e5016e0cb4ae08a3526de26ec87985ef011631cc425884d0f02445c0fc811104da0a7a10ec27d057202ec10e8a3a857309f40f98a368553087405d427d84fa0aa437f82b907de0c6495983168633133450d43179752324c59742b984f227046498a1a855307cc13e80bb1486291c10ec0b70666087213ec2b904fa133c05d82a9062e4acc1f789af1926277a18bc31725be30f218bd461126a2902154c0bb057202dc19695c1062e1b7413c84cf268a49643f087e311061eec89489b5137a16ec3798671055226e218bc27d01760cb415c80b72b8209e452089c3143a022c1059540857309f40f980e507de20ec4df8c93143109f605d80b7066609f410ec72906de08745d2427d83e602ec13e8a3d087a49643f087e7013e206415c89e9256e26fa15cc279249a26fc50c85e5057107ce0f98a3903e6039425e41f381ca07cc04286a72c0907ce2b681f301ca11820f9c317010a02ec072856d0936514c3f187e50fe20b2c89487e1226e457c26786a704de0d2441d896910a2215436e8687240a4874219866d0dee48cc35586f30486150c28d85b90cae1f643cd8329270607ccaa04317810a1a9c072960501ca15b4230849b28a61f9c40c856d017609f404280e5069249342f2868512d2257c15cc20b27a902461cc8423012109f605b8c0c817703ac07280ba8473082c2f793d4817702ec13e8239170e29d41f78b7f10f22e3213ec0bb04fa2742154d4cf18dd09f605d8239057209f415480b72b820d1c4b08c9513590aa64e98961135a10f436e9139229d09f605d823913b102ee05d8a3901ca09f436e80bb137640ec4b7427d817608e451d40bb81ca09f405d897484fb09f405d82b9016e0aa418b87312b820bfc072889b12c612443c8431781ca0aa413e84cf0176258c26c8a9084fb02ec11c82b9016e0aa413e82212b820c9417f88531136215c24c8c0512cd0aa611c80bb01ca25da13ec4cf01ca09f205dc0cf047202ec18b831881770c6c11c82b9016e09e405d8a1b113e263c45089c1099a12ec10e82a90932301450640bb84f20c6c11c82b9099e02ec05b8c410922118c18f82210e62570476282ff221a0c842c495db0dae3e3c34984ed0dba4ad490c8433136913b64528bcb14510c864bd89911926261218fc85d256a30b44e1431b819e08e418d87cf062f0c7c18b431b84720c8452389c10d1e0c6a190c239054e31a211cc2b90e52447c11c832116ea2e1a190c2390572039488f89e5101228e211cc0b705721ca40728695223e08e48858665064225844eb89c5135a133c8a592d7256d0c8605b82b90d2a1ca411c84a30dae039427195cd223e159c11d84ed12ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b60f68d6a86e719ec4114369834e50d21b1cf630c363cc21afc5032a310d6e1ad8ea503563c621adc1b7035e395a1a9c1a71a190a9e93982a7055e271a1a8c3a70b250c2e58b94b9152d0c1e29a8bc08603113451742e994c20d42146c50d250e31bc33f4275894631bca9783b50ed1091626487e91bae12048aa8ec70cf508a61218229083e109c60e4243885210d421e8c18845330a42198c1a801f003c1224121899e126c1d8400f913e048400782750452214c43680f901ea03ec98b828d1132090c4518725039a4074432422981ea03ec114886c84eb048417482752a4a0bfc07c80f5048622cc28a85110a16140c13c892b19262382174c12104ea4f7436d952505fe145428880f901ea142c2818c01048623bc47082a5226a213c3d5917e84870be4121427584da228a121cb71099e53c48ce85b703f60072007c27510da003c090824309ce09b439d824785f2000a121c2750242003c47f82471166252c27385150a22142c28180fb11c20ba4136873b12ae183c25585ef04863e42174c0f901f64ae44ab919f067223bc169c2a50615091e4a584e70a2a144407c80f50a16140c07d82e9048e1cec470860f062217bc7c88ead1fee092c19b911911dd09d644f827502420a3417784cf257a2242146c30106060c1c45181cd119909d609080f501f6214c44f822986a60a8c177957b045109c60c582ed1e09091e07c80fb05d2255a090c1211111073635080f701f60cf406182a0824307341368245048e1c9c4368271060a0482138c0e710a509b637493dc848f03d407d8e78839b0734122c00f10e5073644480e710a6228c44f82f915fa217a090c8992226227a06cc6bf0e7102861368246803b07347268130801f02dc09880f901f60914170832f0a2203d428182d3001e028406c90451ce606b48538eee801f004407c80fb05c2145428880f50042003c00e80f70a060a34468835b06d2389409088e704e209d21adc0f901ee4122169c0b7026203e407a82d30f790cbe17e82f111fd0b4e07c80f5016e04c472685030a22176c28a8731265249f2122c0b70262145428880f901ea140c07d80eb05a639342ed82450e620d7c99487c0848b03e407a80b70262393428185110bc2091417e82f1128623fc197827911650b4e05b813106c6091417e889e848b02dc09880f901ea03ec74a8f871e0a1ef412281a506b6300a146c0f901f60b8407b8f7f1dda348c76040d9814202dc09882f101ea0b4c71283691f85028605b813105e203e407a80fb1dda39441228ef306d2411200cc7a10f52027c8af956f01b10046450801108d61dfc44688c328a21b6c00c84cf014210dca7a40a191ba21d200cc46b1139004648c846b00220ddc46e80a1051a0064488890f1212241c335856f120a0dcc3e987390a110dce46e8019122211ac48789090cd60a3448385130a0219dc28785d90e7e45c4486401990c20dd40508019051a24b421982070d1e0224055401986e6006414680a10ace284c335849b0022514c27687e10fc623a489b91290d12542c49794d311e9159e2b38e588d130c448f5456786e6006405088dd08d600442f284ad0c0e142442c8433123d142623585130a0219dc80a843301410dce450850f0a12396430785e508d6237439f8501051a176405080190a2619dc1b985670d12249c80286f7203d047e08f93d48acf082424d94530fda1f9c3d588192aca1c249ea88f5220223a200cc28d014211ac46e893912a624a424985670e7e252499c82090fc21f8c3f391372252206405687dd27aa255447e85e5280e00622b3c0a108d624e4249828d1252254c008837728a61f8489b856725062474557856e8acf11ac00885e50c0e255436e83110e090a364308085026207fc14693fd08d62abc2b3468f8996133c49d428d88d62abc23588dd0e7e144c2808677010a04c41468814814311ac46e85130a0219dc4a0894501421a3c349893f0e7e1aac042901f0b7a04c2355c46b11ba242c349893f0432250405085130a0219dc39f8f730a1e07242ed469391ba1a3c23589410142242c0088373010a412c098886103fa159a347c46b11ba2504050890b0a26140433b89250d1e218410385670d561a4c1b990050def0f9480a456788d6237428985010cee1bdc2b38f728def11ac34946ab88d6237428985010cee407c349c8c70e711a3e492846b128202844a288dd0a26140433b850f127e176439f91708d1311ac3af89488c371aa47b544db865a0db4726446b9142136c42b88dd10ea186c8fb888d0d122294189846b2a0204c4042887d19262182344c61b2042136e46e88750022186c8fb888d0c320ddc43082071142133c34488a509b61f4c18182ef2ada21da344c8dd10ea218427588a08c37237443a88950c36143c28088a1010a21f42ec84350b760be47e84685875235ea32bc2ef2699186e28785010bb64ff4aa445b9836e39ba2b3c63b1cb113ae17c8c74851b08441464347868e369477581af1ed91366338856e897b06fc17043ef9f4638d412c8fc0879f0f3c52e8b3106262c921e7c3cf061e2e721e7ca87062229e2114c4cf224d04c61f789ab079e26a426784eb133212f442d84d90cca159c3f1912922a6265c84184bd079e26a426784d90cca13ac4cc85670fc644a48a989972b1a45f419d899509da269c34a88c9205e) (ReplayFast.packedGroup 6 0x6d468a49a19a9a34740d88d6e933f06dc733498d956a26140e8898c933b2b642178ada93370f4c2e8850e933306dc6a149978c360dd42c0864e915f22bc0e047d38a721f4a4cad2e5082d21ce03b887310a5264e038804f00492646015838092ff313c62684c892e332cc65a84c892df116c076496d919203b24b0c16f2b5525763b3887e92af14bc90b4955a68601145944953938e44044ed495194de440453c494b9e9a38124a4d493013a0f649418a7a8ddf19843774945857e1b4220dca21142a106c5034943886e4eb24a0c1431a9524fe5098433083e309a49dc639248a1ce2215c4d520611076215841d140524d67348935029a397a49cc65d27cd24d60a98e68925f17540d1492d884e2842493c92b124e30da495c433086a28d2493c92712524dfc21e8bd6925324945f94927946a2f549bf8925887a10a45ef459384fe164a48fc0352602202248ec7790a6e178248cc7250e39244629d91f922aa0cca182c3052241243e39286072bb1243639295d9066a43fc92486071eed242e19d870f17b91e5628d8545028215a20cfc5af033d0c7e29c85da86370c6c18f8f49034e3c1a18fc1b50f290c6e7de8ef703523cda18cc31f063218a418d49098d261da2483c64f0ca2162439c47d38a66193a200d5af07f10e0628f83a90a8610020d1c381034628d21c0c7d301ce25c20d1c381010a285c1c080b713f2241c93587ed0f56068c4e994ed1379068e1c080b713f2285c93587ed0f561f4c4b88907034629044848b9b2949242650b8433120e333a1c0ca3f1212068c52087d312e2242c19d838113cd242e48487d312e228fc0d18a4109c6039c1c089e72b1a1ba4446873f0d2a2244071848310c10e063e9897101ce28d44fc8381060626f21c0cb6f142e083c267890729d62dac3328493093228b41c08a0892131f4c0728970920f1f4c4b88907147e0beca354907947e02dc17c89f8920b40ac33894d48fa71f4c51a80eb137a27e40d18a410fa628d451f9041147a1c9e39393f491ff03343a747d3947e1f4c4fc82f9137a0066187808b0032566a3e9c1a3148228fc05b88ff223e1f4a47fc56d14791f4e59989e685730ae451f41a3834628d43e98a3f13f20be4073897115fa26f20d1ca3f03460ae605b80e505fa25c44de83270571068e51f89f905f231d44de419b8346066a186c1a306191f160d190c2897b068c3e2435f83460d7a220c1a3088104c625e813088e7068c239429d83460a723b8c77102610c961928130843b0874098422d845a04c21aec35d0261080e101813091fb50cc098478b8f1604c247dcc39026120964128130816f02dc09848f983462ae23a3c1a30e8d1ebe0d187ae91ef068c5de48f5834647fa3c2c785026123be0d18cb891d7068c9e348e9834643c22dac5b502611bde37b81308b9f173c09848e7834654f2470c1a3215123769fb813091a34f1409848cd8346498a463c1a31e49230e0d19208916f068c8b148b583464f4a459c1a315c522be0d1947a852f068c14b48a5834657f230dc61b026122860d1949c913f068c871489d8346458244dc1a327e122660d195b29103220409845998346166244ac1a31b4d043e0d1810e9123068c47d488d834654fa443c1a31ef521f60d1927490f7068c70648798346551a43bc1a329fd21d60d1930890e7068c97842b583460ad2436d4dd02612196511813090c3068c83d481b8346206a42fc1a3110d216e0d193c890b3068c84f48578346485242ac1a32101214e0d1941690a3068c90948458346477241dc1a3210520e60d191049063068c846481d8346422240ac1a32109202e0d190688397072c09841c7838e04c2080c101026120260d18b08837f06fc09841c5838a04c20e4c1c90261070e0e18130810b02140984081810204c20e0c1c1026106e60dc8130837b06f409841bb837604c20cbc197026101f603e81308213068c0844225834608922e6c5cd0261087e10f81308bab175409845e1834617820cfc1a3033d040e0818130900740d409845d38ba604c22edc1a30bb51f760d188388fb30bec58547d381d628d23e7c2f100051086184842087c71fb494687ab07c511b620f942108da46e23dac23f0f6a069c0d28c828f6b32a40d58c7a8f4b039c38042bd857a01bc1b581a300060bc417e87a52a6e2edc072856d15091e9617882fd177d1e6e7cc86a91fb11e560d78edc8f231e543c88f628f2b069c0da8f1886c70d8c3ca81af1812560479447959dd23b643548ee28f2306bc771413d8eda04f20fccfd11d1606cc79d419d8e5a02dc3dc85ff0339004600881f8864b0044192421d802208721aec01106b91e2e0088bca8f0f004499b433180220cc23c2c01115a91c6600887188eff0044405476180224cf226bc01109ad134600884d08ebf00449ed471f802247f234ec0110d391c2600895788def0044a9345cf8022173a35ac01126151aae008933e8d2700448b7468f80222e9a344c0110e3d18ce00886b48c370044a4045ab802248fa2cec0110b39164e00891408b0b004480c45678022559a28bc01120d5145600886328a2700448bb450f80224d02285c0111f11142600885848a03004483144ed802216aa255c011266911ae0089042889b004441844378022461a1e5c01122d10ec600883ca86ef004483243758022145a012c0110049)) (q (ReplayFast.packedGroup 6 0xa2604881a512ce02440d2808d23ee03ac0428a0d1416283c27789ee85070f4c14184150c8218e48258085107256bc726428380e206944aa83d32b7e511c7fc8d2d0c8218e431e899320960a2404295af03010696252905907360a0ca4d83c88123069404880e9013a0ba414b8b4116b21cccae18ddd08462d2a174c08d17fe30cc39995c31bba108c60b4297834a024407491f701d62a545fd8be50d0e0c9c2f984610e0d06968fb808d0122291c52180e9144e270434383110be617a4426911708de25d2074c0e90f2d0246042809106e61ccc04681a5052e25dc14b809d0dba1a1c17482fb12d6108c14c8dbe85d32cb457a840515190a5e1d3809d052e13bc596849c852f0e9ca388a290846127417d8dbe834b1854048828906e6027404682fd034a083c14b935928e236a43248390852f069410782fd0c2a0a241b9809d011a0a5c5558a9f14d6162c0478390852f069410782fd01220dcc399808d052e0ba44314297834a083c17e861505120dcc04e858b05320e420d2c2fd01220dcc399809d165a18546d082890e66023424e858b072206a40d28dc324aa3652048c28906e61ccc04e808d23ee529c04880850c2a175c2c58297115a0e4630c8da11b8236a432086471b8a370c2e181ad1b2a05ac0ab839127ae366a14bc20f052e2cfa1c8cd01035e33f2048c09105f20e9ca53809d1b7e2bdc2118b5715fa2a9a048cbfd17c62a4c59f86dd01210dce04e91f707220dcca5380eb1b9222b617d89fa8baf2f3c5a48c15153a0bec57e437389e602341b9829901d612764ff89b113e627bc36e868725410e46914808d11f6087c1444373813a021414c837281d32484554408d81ce0214074808d069252d4a5f872b013a0a641b98975141a289c5a7842313ae36fca64897e86e70bec6e44299a0c20a644af40e9811a52d4a5f91f7144a282c521842301ce02144b982fb276102362eb847b23ee02344fd8a43016e44bc07489e912e622b44df408d8e5652d4a5f80eb01ce27cc4f789fd010a25940468423093a254c45689b080af015c0124289810a03ac112837309e20a2446583910ca90a26075837309e2089414487bc9307153c5bd488b91da264a418c3a9075e34dc0d58d1686e702140838831010a01fc2eb80eb09be0dcc222941529b622640c689830dda222a4c1c65b2c12260a419c833134a393c0db8ef4934b06ac0d78e8093430b7cb044983844a00721b9c0eb23ee0b241b9488b844a222a4bfc97f13fa0bb44f5497f85f60bd44ed488b926e0072418c085209a03ac26f910712fe260c4d2822509be222c41889a0934b137c826910712fe0214324839113430a2400e4999932e31ec64581b51905265e4cb81b1036e32da4cbccd7036632a24c1c08509be4134883897f09860fe44188983131b2c3411f8cd7035a320a4c1c08501d60894144497f872a190c1e0847f11170f141e091d3091222c240ec81d0991185607c84df10f630ac039803b126e13f43ee80eb08ea112c222904d004a0e4c144864908ca0892144c4df00e621ec615803b05121f7423a80e7013a24dc27e91f7088a0e4c23f8481090603ac282883925de193ca598e770722266415982c9134a316a28bcd751b1e1bc46c6450997a22f6c6d78ae5111635fa192d053181e4c7a141d37f0c7a13ca008c01100ee137c14480850c2a234c4bf92ef0ca213c426f801100ee0a2404280f90c2a130c2d9840b01ce2e04a499447012e0134469897f25de193c28b912526ee47dc1a492ff05060c944cb852f0a110a0e70b828302f9145e252942b239a145c32c94da92ff004426f8077051206ea468c3110f01212e4258b6c8c2b137c0088077051206ec30a84df002201dc144808523ee039c07c92ef293644949bb93eb0b5e4e3c28784c905be25fc91484f311a21954ae2825492ff02148fb863d288a06043ff89578cc6231624f822c8cc7139ca22898d24f220f41038d491306352c1d48d468c2b137c0088077051202148fb80e709ce11d423f84c5209a1044a4993770c8218f441e9445224a06043ff8207131a25fa144c87b0fba11fc4634011802221ec41c8414846f0ac440b401183764bbc0088479209a02148fb83a10736122407c82890c7a105426385b3170218540408997263e521411b867b0cc518560088289073611e4826863d23ee0e8423f848b0692137c4ab89a10a130b244114289874611fc245864f0812137c264828900e61852144c0f903eb020416f87848023415c20984170bca18140fa904d0c8218f400894bf23ee139c0738b1e8023039c8fb883d06920c4400882b3135100468fb8b8107b248941a480f9050614241449125240e20b47c7865900210a2604082888a1302048fb867b23ee2e041ec9225069203e4141828981f244947c79253118a0874453850904621e12141c4c309be0b0c10e848f05120a0a4d4d1ab13521e8489b8e9b0e0a1b7455d49a9862245fa425cad314d507d627891f720ae039ca5f883d03ea26a4188884a9353139c58f484b840e06ec7a7483d89ce1e0641e895e83eb105c20983d926ba0d2407394bf068a0bfc82b91f70bca139c0c48b1f161e081c36e87051912212c151878103ea51d24cfc99f1eb5269e67f80a71a81269605280a31e59268e6ac8f97014a36ca4d0c7d3038256824ccc9a11346266468749a38366) (q (ReplayFast.packedGroup 6 0x10cc57347198f8e1c640db81ab1a792586579842f15d5257e6718c8f036e33da4add0df0141201e403870692af1ba416f873906591d4e21980af0ea61f9c935495596ce4f8228fca5715c1147628f851d0a36400a27fc4ff10591c6e2ed87c50dce1c6a4a9c2fd163102860508e0e924305e45a948fd85f223f248fc91f17a20bcc5c7491f85f20bac5d148fd85d627aa47dc2bd0b5e168c00e48d1a88a4abc82948c5811a068a44dc045004920460e295a9088a071446792551036428426188c5102206bc11f83f92249204646792551022111440d90a119d633c444d8c58918b2044222881b2142333462a8cd311370eb45024811a4aa2044222881b2142071444d810f02ce13f40d78117047d2046408844510364284afd8c709137230c0e2481181ea131401c8811292a0b9c171909b00e601e402b4811902208fc0e28039088a206c850889b10ea31c244dc1c5035e2312408c1c5007203d484d80731022214c27e889b00ad23160e28039088a206c850887502cd22b60e28169111b0d9c112488ba4c256bc042487d8a36218e2a283269037206cad7881b088a0214930484f888a0e540d2446588ca0092404c80919ed21360ae8858907b01f4012483b9076084c10b8be890772b7c10c8afa903711fc23a83c308fe11d49d983c0901306d465f47d386da000a3d9c88d10351e9e6478c9109911e766408c7f099117867428eaf0d523a9a243cd1b035634ea1a9c48706ce1782141c28303620d4a2f0d2ef24aa02dc243836b0f790d4e1a98d0e890f49542438822897b08fc0d38cae890f14d405b85e10b4a064c25e93290cfe455414684a325fa49449618487283d100601c8de510110f1e191840082ab05541e3475b86da02dc3ce875b0e621e9c3da8c790a6a4ca494590d709791d6e3ce87a7016e064c1fb88e90a6a4f9a310c62d0c421d6c7a081ab1cd91e9e1b5882285b70b6c86b4301a5d60c023cec36d00391e6620984150742190430747979b1635b40d78d3a8f0b18844c8478189fa043a3bbcaf1146a10d457747619162018a399c8870991015e241847f0896015a319c6330f650b566cc8777036e0b52381c7030e6606bc0db8e548e673c540d58ea08e3334340d78d1c85ab0b546cc47079e363f7c0d58ea88e0322d419646efa8e22aac0478a6a8dd721ec4a386aa86b70d6c3ce46ab90f621f4264469b803600341ef4109ab62042400690d88cc757cc79b45e98bd21ef2319c633035e06ac74c46339ca606dc78346158a0246f401245e9a4aa0d1a2ebc10f0f790d2e1a58f4685570c4c8c187a10555171e08183748b8701ec98e801c8b8301149a145b58f6a49540d24297a49e131c392860716d2104455882968b5b53d48a184208a4b039c54e44ef81ee222a25bc08511890e0631083808967258448f422d810a08b2146c4fd0519080e10f8202893b087c47e447d8d2a1a6a15ed373003904fe15e80b681af04fc06b41cd839a1aaa237c1cd1075118633089a0880b17342da437d82ca4b121a4c0fb0cba0dd2193c1a90b8d0c1609d852485d302043c242a198de170214bc7190ec10a463598632849308dc073808d09ce47dc5874237a3ee039c04684e7046e039c4b982a1137d080639780e7011a139c587820100221cbc12480e705d2023426f84e705f20a4418981d1013a529c62f91f11b750a4639780e7011a139c14b8237846e1e02100c201052e1cbc073808d09ce2c3c14882a185f22bf2148c72f01ce0a82100c24904020b9417f80e705d2139c0e88291224629a2148c4e70e5e039c0468237161d0806397824901ce0ba404684e70db6131c37686eb060a0c9c1a482912702234441e920f109e1eac100837d1ff2511c920850f161e1f6430d801d0a661e2c4ab437d811a1cbc174824901ce1b6c1938349107a139c468920f109e1eac10088472252131c9c08291060a1bac20a84130c7218f41d1801d2686532c1be80f501ce02343c5866286931cbc07384e705d20c9c0e8808d11a220f44b5868728420ba2193c72f01ce139c04682e9060a0c9c1a482070f010d2604e94a71b5236b420f82f9185d0c9e397824901ce139c04682e911a20c1437586ed098e1b6c9c08349082a179431c8705003a211c07a91290a1e0c9c1bec9b7161d0d269c08ff9288e143c3a383278692186c00e81030fa6508c2f282b319110c1639780e7011a139c46881fb0db61cbc07382e9011a139c18281d1241e213c3d591b7161e256c581821e860b190439780e705d20c1419384c727d60dce0388414864f0274a538dcb083e2892182c641098e1cbc0738079082a529c51286410e5e039c174808d09ce107c6ec85f30f01092607382e90e5e0234591832713d20dcc046872f05d2139c1758b0f0f320c145d7883504921e9a1b9c08d0e5e0ba45918297064f139c8918b0e85d31cbc0468a1901ce1cbc04684e7161e039c04685ad12d10a86046883c85230e6c20984110c7a0a4214bd1f709650a26a2a8b48850734bc68741a5847e06940d381af196d069665481a919ad024616782d11e4d023607380eb051202440d283d309be0a0c4aa904d08ea11e40429057288e3fe469684c913260f4c8268479118e0df4300847d08f648a40d2808d052e0d0ca4486ef19e60e4c150863b0c6e1c0425b8f0b034e3d3a14bc3d30a1e266c28a853f0659) (ReplayFast.packedGroup 6 0x1b46b787c72b2a05940bc8fd100da35bc3e38f3f0c4a00740c78e8f1fb200cc0388cd719b2076c92083a70fba1be20c7c17b2b29058e0969594826718cc241822a80db3a3c036816302661d720b1cfd10bca3f648168521031d04ce3998f3f0906058a036cfd10e663cfc3be806d19b205e466b847280db3a3c0bc90ed1da204cc0148eff00bb07949d487730e9a1684020805d084610ec036477d8e663cfc7478fd102f23f642908633044a1df477f81951da2057c3aec75d1f311df666b8cd908e51cce0548fd082f3370c0bc8f3f03d7029c7e841799fa21f2c6e181bb1dfe43bc3be879f03d616843998d6f07fa312c7ec81790c3217e457c85471da105e63998d6f0f9606ec77f8dc321de1df43cf8c4b02f23f623e5c6330e6635bc4a587c79f321e8e747875d84ba38b2399c0591b8635bc0528fd082f305e4319822a8cd30894319c36d1fc517f629783488a8342949308a2d218d120e3248fe282cb059476844818676120c240889101c5147617c86711fa9146622487b501f216a41ba4251991e06ac671424b8496094226dcddf082911967518fd703563c5a1c9c7d50f8e10e4577431d91e236a206ec8390659014606e80510f46223449482250c92090403f8083063a03e408b88b510f6202c27e8c2b0fd21ce427182b50e66375c225846507250c7606e87a309b60c7407644db92521c0c06e807910460b544a5843f814a1c6218ec05101ba1e8c446851d09ca0c744c68241010601fc49486490c8240dc12a843f01f6480444c80250e7215049af914c887f1d7412a431d911a24a432081b70c920d6c2a18703131a0904041807f07ba0374112812d03f61e8c028861907f60f4c334904b0d024a0c9f584790a3a1cd436d80791046115c31985c10546057c1c987190a320c741d786ff0ad21fdc3fe87ef0f96136c2fa843f17a22f3c5c7859b05ea219a18ec5430bfa10e42b487f70fde136c18e8bc913622f4c5c784cb2661147663b8976848324a41208f790e8e0b5438180dd014a1c644a58822848323bc34d80dd12520894096888d0c9219040fd87a300a2186401d8033078a095441182a302be090445a81b706b61c0c38c83af0a3a150c2b487f70fde5534319895509b602941fd91ef05a9136e0f48b49164e50ec27b41e9862207bc0f485f50b363aca120c0dd1252208c12a8033001623bc44687a300a2255c39c84e309b60cec04b894d048223da4a6c7030e32029416a44db8d36136a494c05101ba1e8c00e8c8d1332223439c88f780e6221c430488d865a01cc422c80b10f6257c9ef84c88f4703743d18823108a08940bb8a4a908b137c00e899906191e8e07380dd011a139c02888a90e56023407384e704022c7a05dc0bb157d136ea0e914c872308cc7d840dd89b625341b3882280a3014400e888d1072193a028c823054647dc52787250e62190432486cb0d6e08944a582bb01da139412a931129a221141ad81b70e061c641d7805101ba2d04520912d2779037627280a505aa038406e8633125227041888c1680a319241ad8731044a04b435386190e321c0c1d784f50ffa1f2c39281fb05fa29441ac87a322520144052839080a3139407080dd0c66123c4948051155a47bc36d83fb136e10fc69a8b1d18152116a688845144a23da528c4e506b61c0c38c83af014a0b5406e892913dd293e4468a4b8c9603cc1964a4197e210e45e8441d883a1b42446c41d0b1222342c48859137b00744a6c073137910762c488591045106e20d841d143524d649a894c947f4ffc9a59406913700cc038889a947b07ac87783fd2bfe13da51ac16f150128be2d783308aa3133c8d64511890a154423545038a0614442ec899e945b11ec94248f7916a01cc47b4a298cba5004a834a2580361f72511c5a90bb5285e7dc82671c45282617f87570dd24532501c16d23ad1a7e34f8d1893f3404480586291ec1279e34a86891ffa5574ac989d511f618fc8cd8541010a49e24eac71d0dca03d422681c50ca90936126848e8d0b1a144ea8d7893b31a1408289d59fd60eb47f846858d0a35dc1d78fec8d0b0eac34248eb82de23aa399c9470e65274e77081af1e75273e0da81af1bf11e6e4e989ce86c7007401c88752b5a0d8a3c8c07103311e3e6fe81a71c110e661b48791036a06bc3138ee086d30da4315878e86d33f3c3148f3a86c70d8c4e9839906d21e6a4e7cc09139e3daa4e9cc09036a069c78e49cf835e3ba209bc137271a10a451a475b8eb64bbc4e748878dd2221a4e7c36d139b007403980b7137b266464687dc864700d419148638a46218a4d5c3d113a126a64588064934b49ac50d49298952564403549259252249451a49a1a34a454a4a6cd612716344a062c0c5030117f62fe8b3b129a2e524a5c1750449212e4f289f7060626ea1d2c94b1e5509361d280e283c30784630424b8496384c1318e74849709341258dee903b0b8c40e431d967e2e6418e8bfc84a726c44ed831d13fd048e1e7830b06062c5c425405580aa014caeb8122849f094c68a8d1f049e3442129c2531aae09946a942538496094c6b9499f81ea03e400e41f983f2267c0da81b11d410ca61948be108762f1a4cdc7252ab9264e58882492ae6283a4c8cdc307ca36f2383c0390e8d06de3838807035e06dc72d497785c2255c17249738ef2435ca5447c795d2)))) (q (q (ReplayFast.packedGroup 6 0x56541bf8e471da63b347678d27075e177a1bfc071194e3424a7c88012702131c92242c59daa329c02795d9291503fe112872d065a1ee445a4005858a0a0408a86ff0c32009c1f08649066200142cd803f06fe079407f83fd8376394207fc59b06fe079407f823b837634ca07fc59b06fe07bc2c780ff0ec61fbc11d841f00f23eea1f0cfe71aea565c1a7c1bb1e0900161628281022a1bfc30c802723de06ec1fd83310476203c4068745215e001477d8e511dfa235c69943319d223f4c7ed88d71ae108ee2cd823a858b01ecaca4281822a01ec01386070c8218fc6638e9501ba3f747eb8ed511ae553c6ba423b8a8e17d20d0c99f2a9e524ca13864f11be15fc0d041eb81523b3208ac133031e007403d80272b2a04540f58cc7050107ae37f81eb194e4ddc1628455248907ae05b81eb1da63adc0ee801f1d91045603d95950266063c05b801d03121bfc01381110476149c14087b1022a3d046a18b9704de0b1c735886c822b04546b881db12f5045605b86190082059400f8fbf03ae0452140c18f016e01ec271860711f6027437488c9059231ac7358085198a1a0a11dce611a2a02a474541658b36059208ac0b70082163c3b1876d275204547df826f04e602a41638f9683d7046430c8ed31c8e349c2cd858f01fe1d8c3f784f7083e3b320bcc2550502208a0b7c59b0a8e17243fa85f6800317dc000895d101d03167f38dc91daa010e021893280f704cc0b78179133e0074039818f016e01ec47d80c5010203b40cec33b09a103162ff809d018a0cec31e8581066101ee0bc807b0c9d0316aa780c480f706740bc818f025a009c2c580852b7a01ec7e98e911fca3f2c1f288410f6d01ee2c58179031e0214ade816f003a01ec4cf850b025a138c30c802703d608ec66684c884770f943a441eb8b3607ac7498e8b1d12148caac8ded0a5220120f5c5270b9220143b38e2710fd06860d0843708b506760bc81eb033907d60cb85fd22f907ae39295ea833b05bc0bc801d031e021403d807309c606740d086e907c1067627185b11bae2e0a0c7c01d00e6138c028883910f622d40c7893682f3087c028817901e606720bcc21f00a205bc09684e30dfe1864013832d131a190432488070e060d6c2cd851b0a8605e41ee81eb0e320ebc3c283b90fee1fbc2fb85f507fa0b5440086b9032a07bc77c8ef70e1e22620f5c0270b3604b40b0954f05aa555435c41798a86009c2cd812d11420b541fe95550bea203c3fd83b9074e0ebc1d495450e320584765416f8c0e05bc6e38179043e014443c869b033a0b5498f8033087e1c0a0cec4e300e6045c43d88b5031f202c27e850d1bae158433b4179826605bc00e8073031e06740bc418f8c0e2e0420a41798c0e4fe4076416f8c0e04cc038816f016e087c4cf801d0f6205e4a698405031e524c22d8437058612720c7d4d303d6087c0c7818083d71ba4997833b26ed063e20280b70c0e160421b896e82f305bc10f801d00e2181c5c095bf02de087c00e947f1702115430392450a1a087c00e87b109c6375c5c1823b04a905be30383fb025a1bfc30c802702de214c403801d065a166c324870306b6150c2fa880f0ff60ee41d383af0b821c620b7c0710c0e1ba40b7944723760f7a0b7c4e32b1a45f4240887b00d905960ed837e82c739ac57f41338e56039ca5f809d0532372204cc06910a2087a016c71501d61cda013c02d1e7e3f4405380a91b8635bc013806781ce526a013c02d1e7e3f4404c80270422086421e8435010a2f52013c0271fbe00b479f8fd1014e370c0548d6f0bba3ef4022803300ce0df464d92412b2a3b44747801d074e05ec0eb88570df23f62033cf99005a3cfc7e88fe3014e370c0548d6f0132009c7ef8cd719b23ef41a781332a9e417c4cf889b008a00cc038840d0c0a1324a4584ab22ba019c33092412b2a00741ba815b0a7e200c1fc83de8267249420684c90e1a1cea04cc02d1e7e02640728fd10152526c6b74099805a05e479f402d8c6600b404c8f99038a1e8a016c0271fbe00b431f90e0805b00b46b781631d1e009c7ef80f31dfe04cc7688fd90132050488d87630eda548c3f588d51b85058e0b48162805b009c7ef802d2c0e0714747822b02ea1d72099c133004e3f7c9d28d6f0aa63f440528dc31b3a342410f808501ce2172099c6330133009c7ef9607005b19047f14027805a05bc013809902ae19a2013ced1004e026679f816f1fa200b42f280a70152083c01c8dc31ade01c4383804510b6063c327892701ce0264920402782ca35bc7e88133005a335c66c80a51b86129c7168eff004e01720b2c16f02ca00b20b7cfd1005a071479f816f014e370a0b7c02d038a3cfc0df8eff03aa16847e88625007204cc0f58d6f03ea3f642a1844302de056c7cc8ed1027a06443c187f70f3e327c81c82b1084613d20fad3b3005907ae01681c50e663cfa0c7c0b7006a03d444d870724824dfc476416582d619a2099c12d0266059401641339e7e04cc0bcc1eb1b8504ce0998d6f005a04b40bc81651e7d05e60968153021a3f620b2c63302c708940e24133825a00b401a844280db132416f86aa80cf132440581f508a900b60bc8e8f0bca3f440368d6f008a1f1c0b181650c6605d4099894b1c5a3f64816802d0a42150c8e5876b0fbe15a41d383a900ce00dc7e4416582f2) (ReplayFast.packedGroup 6 0x2dc46788cd06dd04e60758109026602dc09c82e100de0dbc072803905ca1ba408788c310ee3794501814d1a5101be15b806e827301cc3c0893681d3027405b80e90b7a0a646f040e981d217c46f14109821204ce0758134821302dc22088c324aa56bc01c836b06da0424398813f10be0d8c099879b028209841338c3b02723e9209fc0e501d602dc0a6879b197604fc186414d8cde09e4234413f99ea32f40da8cde821302dc92a810f09fa13ecad6810906da068c307831882130ad405b406f816e56bc40a810908ba01ba09ac0b7026a04ec0a6813f0eb63a543de8f4521f205460d98026827f02dc09a813b029a041c92a810f118604fc01384fd033604cc3cd82610271053609a80b70fa604ee17e82f1176d04d605b813502760db41b5875b24aa043c46184fd03361e6c099814185fa098409c8026827702dc09a82fd000504d609a80b70f9e27aa09ac0e512ea27ac2b68a43026a1cc49b282b8826704cc0138dfb0352380a09ccef303523ca209aca470e52290a099c9cf0f1d04be1a380b6825306d42dc41259f9e3c4c0d58e9e8237096412b8df1035e379a088cca50f4d0316128823e80f70b3c13981e0806b00d403d83ab1a7e069c6a7407b9eae069c78840359ec2069c78b40079f363ca476180071ab100160008611006a1c5431e80050c0e00040998619004e00e40628f3d1e76146c08884ef2a9e01ec75b832b1a85044676d8f371e7604b46d481e70ad6056c75b95b5084610e45aa40c5804e031408d81a902220c7208dc0c5006a18f400286030002186409780ff81fe3684088c0a71df503fe01c812d01fe3b3408880a31b350446053812881ff03fc013859f0a361514182832721760e9c1ee8dbf10ca2642062c001007200d431e8005025a181c30c802709de553c0628d27023634cc28d85450352167c1828327074e42fc0f640c5806a0004002870d004e03140d480a91df5031630385ff01ea138c0819561089203ca01ac0050c0e000407a80271e8a00d408186890c223c1406295771b91031643880a30ef635d43a2815b02e6049201ac611068d00160008005016e1cb48558346800b181c2ff800109c600143928ce31e8a1554088871713a900163038005006a331caa780c5026a054c0ef4135823604e476a863d1d9d046e6ba863d1ad903167a28eb71a8618f47314035800a180c0008133018a18f438a811b1e7a04d475b81411a8600d4ad3828a826b180c097ce490ad5046e08d80fe8253366c7248d00823704ec2b5811b1c92366a08dc13b014e15ac0a8837d1d9903fe6e080a71f9d03165958f44800b181c09980051e8a03146e4811b159603fc19a8162823707640e98ed51e0a2ed441b93a082231554079c085295103160998f450c0e00040448cc7013a553c76a8d7501c2181c2f280f50d123f0c299853f03ae3f747e68ac915961bec47940058c0e180c2f2800102661864013863d0e2a00140448cc7013a553c855958d018a2b445678ac915962b0c24d84cf084e02ac37d8b731d9a3f3c4318efa818b348403d81cf03d501ee3318eb6800b15ac8558e49096a2b145648acb084e3cec6df8ecd1f9e3bec10792028003009c099807b000a000402180030e5a1bfc2b586192a26190411282c5044a0a040628d711a0235ac51e823a818b08940a6911b0ed61f7c0628dc51b7e0ebc1dc40c5818a02947e940c5844a446c3b187ef0b36150c2fb808f0be9010e3928002800301ec00080430e4a3b540798b0521fa4e1415e404380f6044402480c52742010a088c001000a01ec37f8ed51b361cb40888eb7014e3b32088ced50c3219041128ed31d9a28f40dd8eb0818b138c58293b70d4213ec2838557018a45342628111239e04a414a87c1210e19da088d59d23f605e2079ced5274a2c1439080c5850a0a3c0504043960a43f492682bc8003001403d813309c61bfc30c8027023603cc4cf801d031e00cc03980c50e4a044409780010086336c7a081d915962b3c2b68a490b3a242c07140019b8a36a42cd854702ca076c00041118e4a04cc0c7801d00e6267c002807b09c617fc30388fb0e1a067404287cd01fe317ca5440ffa94e15b4524808f1499031609980f3003a01cc4cf8111000a01ec37f8619004e3d146e480c50086076430388fb15962b240ce8471149103ce08880050dfe1864013816f01fe37240628fdd01ba1514079918d1e0903fe0b7800500f604cc37f8619004e190407f82810a8a04bc09a8dc5037646347804135808636fc0dd8da103ca2b2c21c86f8825f36540218e90823704bc0b7811b0c8205bc002807b0dfe186407f8281026a0b167458d951d2228f41fe42819b823f6c7e78a3d03763bf20b7c00500f61bfc30c86490c7e3f9c6e48fd701fe28f41a7412f83420a0431e81a1031e044400286ff0c32009c0978e611ce23d0479d852702de0f741f293711e7104be0978d95014e3a2a140d5a31e8906869b18f3d025e3a32002c07b000a0b14088837f0502007403881a102310a0600282c506fe01ec14081111d2a455c09a8fdd1c6609a47f490c91cf10dfe088860706fe190431f811b82363a52162c00500f60b143038cc71daa19041bfd54f02310b16002807b058a007403881a10232554408e42c5800a01ec16282818c9256541bf876e800b01ec0138115050203fc00282c50c92)) (q (ReplayFast.packedGroup 6 0x26ca100c00105a60532000c9c9000207d60f58a0e800305345068001167a07d4000856d019e1a9c4ee82150dd2493419c8930800328340a6800103eb080411181f512cd088e3938524840308043938a0a84032834503814d136607f617c801883eb2834503843d029a086419a8089099e02aa0f5c9b3029a07d40fb81ea83eb05340fa80e712ce4ae40fe814c83eb053450381f503fb0be450641f78492068a0fac3110f92513c1048463095e4a320f6c2f5004d079e26581e683d7281c50682f918ea26ca0f3c311092640ac10383e283cb0c44103950e83bf28340ef800083c3081c2d641df8ada281a0edc06f2202534c39f41d7810220f2076c06f2c0d0016037886e800301bc0eb80ed03ae281c0008121141d00060eb86a70002272419e800505de0764158866d262e2d1403782ef0d4e55ac10383030f423e54a758f370f260b2416b821e83b301bc39f8002800b1a9c17c866d000a1b6c374911d173d001603790ff248a1cfc49d86410009000603782ad04de1a9c3f98789173e45f416182f90cda3e7c7ce873f26564c9400041d781ce259a0e9c2010e6d073e1758fd6839b1394922940f066906ce03789fc82b7190c0ad419d83423adc0a38e468337095435f80a0831f198432d825482f31abc9b483af05062a220b7c19b003905967e78e8b0df23b320b1c1631c6503ce07980b682c709a47f4415b9f9a35d41d58fd6820f285c12d86ac81fb0fbc12d82671c3503ce13282631c8102de7578e9504ce37d2021c163020e181c2ff86030e4a010c2c4800f09c602dc1018bab079603ca05bc0b70e4a03f2083c7250086162405b865281fb1ebc2f4404380de02dc00780430e4a03f415f81070ca601bc02187250d2a003c07e82bf020e1b3c88080b70bfe056c9bd806f01fa0afc3928727039a054a0adc8fb0b321dc2083c7250d8615f42c985aa81fb003c021926d0d2a1c94369844d0cba0284037800f008649b42b3844d0a1a18dc34a87250da63b1405b8727020e23743b881f501d902de05b8043001e16140ad87252bbe1a5436784e301860cf487f95d9121e073419a84c5049a14ec8ea83c4816f01bc39280430d2a003c2c286d70e4e1a9c15f812d043e05a40ba815f016e0bdc4a982fd11921ba49d68bf1152a282492785e511ca2f9205bc06f0c323f740008e951daa35d4076863b0f6603f402095851ba9010e05b8727147201bc393804305f202dc251872502ca19c42698fe90d8a3e7c9f7910113ca212c92f94ea82cb1c9c515416380de1c9c4b6415185f253ca05bc06f08f21c9c05b924f0c0e131c4cd801f083102de39281650e3a0bfc93485e502b643fc46480430952128c05b815105ee02120a8c725094612a4021815b1192059487f92690bca1c7417f80b7092209dc0a884cb228e4a3415289ad03fa02120a8ca1f011e26e205bc0b702a2058c509416582b6232402184a909461c9439386db02ca02dc7eb893f1a6a106a0b2c06f0dce1b6c39288c90086128c248808505ee066c2f4822502ca05bc4358b770b6e1994501870082df2ecc1388b5e82cb1c9402188c9010a0bdc373819b0bd207ec36d8d3527a20a8c152890d13ad02de17c82eb016e2eca0b1ca0503ee287a0adc72702a701bc07640b780de247c17c82eb016e2ea20a8d14705460a9424a910f1f99010e037872712da010a0a0c06f13ed010e037814112a6010a0a6c06f13dd0506042806f001e0a5c2548727062e128c392814d02821b141838fd71f1a3eba0a0c06f0e4a053425484a323523f5c7ff9015123e05041bd867117b50536392800f029a279c0a886550d9a38e20a8c06f09521c940078585043e1b444a28b1100d209fc082824e829b01bc25487250d8a1b0432a821f162201a485a414180de2e4c1798bec827f01bc153413984320c442f7835719121ea4257838a826b133c967413380de0afa097c06f277d04a6470893710d20142075d407067628bcac640e980de0cfa05bc56f04ce114a03ad2f9022101be037875b00ea0d9c03780b702224bbc0378075016e0d9c3de407580de02dc03a832d00de01d40398845016d01d603792ef01d601d4074932b104503a609a82e101d20b9a088c1110252054474a4129825251f2088cf4502523db2018c031070104261df876081d304d403780b705ba0d843de40e5818a0444264407581ca0db403a8109016e088c47a813506be19cc1d88a2306c20b92072c0e5021201bc3ad80e8821301bc4e6836d00de223405b407580ea01bc3ad4075821201d403780b706de03a44cc8c8d0dd60072074c0b706a64bbc1fb80e90f6a31e487a410980ea089a074c6730bb501d603a80e5826a1cc41b7806f01ca0b6405040e58e6201bc05b801d18f20d4c33983f507ee14ac41140758e6201bc05b841d00ea0d4c33985cb0c8a003c34986d709462f0405040758e6204d405b841d223e000c03780b700ea20cc43d807310160914664879c80eb02dc12c825718ce028408d8c6508c22182037c06f020e02da037d25500de01d41b280b701ca03a4375880919c503a66608ce7036a33e2072d25500de01d41b2812e80eb0d84037c133021202dc03a822306de233492a864d107201bc1704075834602dc0998141021204fc01c813910be0f7c7d980e500ea05341b980e8829b100405b4141a5de0b94376831e827f) (q (ReplayFast.packedGroup 6 0x52fc1268d4b1a0a029c6c14099a97e019404c8811011a137c01c82928133131c37684130f324b92032c08d00ca03f4852800701fa00048fb94bf011a139c0738099046d03f6279864120a9019600d91f7297e02344bc806500de139c073812306860c6a032c00723ee023403280bb214a0004a5f808d09ce039c034823681770e6c25290910781019603780070036193c302860123ee03d4a5f808d09be139c1018375089201941cd84a5288a28d4073812304ee0d0c2fd93791b690196037808d214a0004003801b0c9e080c4bc860523ee52fc273861901ce048c25b8237068619ec7248a35074a03f407f4007a3ee03d4a5f808d09be14cc0de8179000e019426184c707ae05cc2ba83750072507c25b80e7224a08d403780e702da52fc1a180ba82e714cc2ca83e70a9a105a05dc06f0a6603d4a5f817102e615ac33d80fd0f4a1a7410e829e80cb1054209863d25c9001e26f808d0a66001c30086050c7a039c69680f506ea11248fb81bd07ce05c446984c90a261984110400780de03d48fb81bd02f214cc00d94bf07f6023426f84e70c32449446780710e0e19440738949012e56fc1d1804d0986131c278848f04ee485c9a48171046a17ec05d800700c906f62c5810c82f305740ef40bb80de023427388a9011a139c12482f901750196037802711fa22a200dc06f0036190c31b8065297e2654070834323ee48a433d8345114e05e4007852d0c8a06f42ba85d70c3506f6037801b0c8647dc914867b05920434411417980de003c31b852d0b52002c16c81c106ea1f042ba82c880cb006c32184f30a5a413423c922502f201a446d857502e601920bcd2ef00de006c31b8643209a11e420884c705ca039c8fb94bf02f206f41298249178506f600d864309e60004046922923523fbc1d58ff282f301bc073808d09ce048c6be406590460d24050401b82f2131c03293f501ce023400d9445245246a400094bf09ce08dc0de92ef05c906f603784e7011a52fc00d94450002019491491a901ce4fd411b8345037a19ec45341bd82f2131c273808d297e006ca22800100ca48a48d480e727ea08dc9ee904d08ea137c13c88610c3606f430289830ab109e6037834527ba11e491282e7051e09fc140800123522a2430d82f704f10a06302855884f301bc00091a91512186c1ba82fd0a72060c284423780de0d0c0918684846b01bc17382e504660d120bcc065209a11e4912847527ea039c046801b288a48a48d48001297e139c9c08411082618ec7fc823502f214e4287806f0686048c4ec417989be05e4264818f0c3508d642b938f0ba6143a116c06f1151019631c864700365114046818d00ca4bbc0bc8acd0b4e169426d406589e20192059c06f0585019600d9445096e039c31c822d0822130ca5f8647039602cc03285d30e5e137c11b850704ee09e4247804d018e02c411a80a084f3197c7d880a084ef087434e848e846f01bc0e585d30c3619e44118237058e08749fd42379b3a060211ac06f24e20b1a116d4bf0036191c0e580b300ca0e8430d840b08fe137c0c784c8816701bc07b93330ffe22fc45e82371181019603781cb00365114000818d151218e43238417082a0e8c1d084c707b2019407b93dd26661ffc45d88bf05de22f2032c48b08f2072c2e9818d0e5e186c040822d05d2019433d82351f61019e1a480b280cb24e4411401b8066019431c801b00ca18e4033905280cb0234914806504ee4b8c13881ca80cb174c27982708037019492083a3082d002e2d48937113e002c00d931e84ef48a404692e314b609c42e681c90ca618140199229011a4b8c034924100ca481c07393f5002e0dd413b839106ed09de03793f5297e0234273834302463d3c6e880a71fe509c6046885081a7034c80a426f808619ea130c64325f1096e4cf865b04a21954276865084a301bc39c424fab5e0fdc028853b049e01bc1fb83f300761fa4128847f0896111412a8999131a03e40398051044a009493b805f26450956222881b214109461f9808d099201bc9e6424f80de063c2609155001e19e433f84a3220e0944112824f0b121acc347864a84a3063c260829d003a1c7c16f819b1e45093e0378001010601fc11287dd0b120d6c38183af13521c620f3ca31138228e40f38a46849b01bc4c9424585f6009a113d5ad003906e60378225037105e60bc8215878a0002100c501068907f635986b70d2614fc41141d380de074a0fac3d303d74a0c00041dfa862385c2a7853306e905361038420826b01bc59f40199e6e1c547a24001803227740a681f500022834021813503be282c3c489c8826b00040fa8043141a04d40738a07262e2d220efc14d0606283417781f5000204d40738a07067a3f0c103872529ce126c505413592ce04d4000c001034504d609a8a0703ea010c2b6814d03be0a2460941df826a281c0fa80190ada010c5d0413583ea1c9c04684e71401006609a800103d600642738a0f03461c9c0468214803304d40008a0700322d1c54d8c1103fa053200cc019029a077c0218a0a80330534503813503d62a7c60b82f900322d3209ac1eb026a0cec507413583d604d43748a0e826b039c00081eb029a283c0d181df1232282a000c001029a08044d9830901ce281c09a8a0c84470224268420192ce07d40a680010402281c3938a0b2222) (ReplayFast.packedGroup 6 0xc9200bc011044a0d0c42c8cab061a0072008c0110c8614b416e801711ce14b43218098802f190c1bf844519520e541b281670d764742008c37f1196019c00884df09c232146558cd51942051c0e1820f05ae0af42138cd08023019c1bf80170022011c034808500fe0d0c6548edb21ae221c140406986fe232c52d8efb1db63bf472881470eed011e008801700ce0dfc08c837f0ad60db403883f700760f7c3bb81c31df5004600b837f01ce13c400881450ad628b4a2280470f2100468e98069073e011c00894c707ee41fa00bc37f119618e40358033002e02348e9955b00d2296c1ef8049025501ae1bf814502b615ac51683f7110a392c23c839b00d5005e007801700d1011e23f8445072a0f0200bc017006656548e9955b02a60e7c02384d10782531c1fb8e4b066603dc6aa4017806618e423a959d072a56548e9955b00d2054c53e9053002e04dc2684067810e00cc033847508ee13c4aca91d32ab601a40a980170952134415b863920a604de128870f12e5019e043806906fe232c033819d029204dc0a7839b298e0f041fb8164829f0dfc4658067033a052409b8087006606240a783f7010a0f043da84890ec1053e1bf88cb00ce06740a48137074e021c0a791d3073e0044a6381659c9641fa0a7c37f1196019c0ce813704523cec6678fcf1d163b344b987590502188c3868fd2826f137c270813719a105261d3806706fe232c30c8149190a32ac66a8759192d0526043803302920f04244847f0ec1052631c808700660dfc4658067033a06241fb8e4b1c6214dc3bc92fb123a01f43b086b30256094421b86a12b2a256445c412b8c320e9c0ce80e711a2524c0958ac702ca107c56440f78d661c4c1284087828a03dc1be8087079244b441540f7828a0dfc6558ca9029e05142b58a2d225a01aa033c37f00ce32ac6548149028a0df407b848b07910df60a2814f89420e541b640f7828a03dca82800900260054867414991960dfc7308e0306fa0974794406783124b1407b8145029202a4043836d18aa315c038804f07ee00ec0334149828a0dfc46580f7010e1abc1b68cd1199e01c40278081010a019e44283950a6e1de4012848b073a019c97d4145831a0db208ec11d0c5618747a0411d823a3cea0a1c43704a1047630f8fd28233232c08c811d21f61b240a281431a8605247304143829e050c68a41459ab239ec0a28f2883430a5c2dd81b2833b06840ce8ece86ff08940e4415b82b608521b9cf3b1e7a0ea479c415b82b62a221b7c727051d0db61e28a8900010d4e646801d1332218202fc05f00010cae22584d685bf111427286e92b1a375c2d9827108f613fc21b42718dd21394944923d12620cac341424d8502000a122c5e50df508de1cd800081ff11142378085173503f612785d4814f16f41224099810a41fa032c4a5000101362798000803703dc0048013009e1342008c4a50781001e02680070036019400080e700220074a4d80fc80cb0e9c04c8011802201948fb829481330134003801b003a09c410f806880cb1a9c032404da3ee01340088065811a139c073822c809b001c00d808d003a01349148649288a532a026c08d009a49e401d839b187d0136032872f0cf6001c00d801d009a087c032872f050a208a032d4d70002001c00d801d297e023407380990e32087c032851706a61b64124842f14390266003801b003a52fc046824d043e1c0c47780a529160b52032d3f50cf50136003801b00a1001e07a801b297e023426f84e723ee001c0328099038a193c073860111a6103ca45949b1b3a0134a228541000208dc2878103050a052c07f409980ca02343834065800e47dc07a801b011a019404c864f0c02029c01c861107be0f648288a7b0a1e42942b5853d282a1e6c17b82de814f039c053406f80de212a1b5c06f12fd0d9e0378bf486cb01bc41d432980de0ca21b1c06f0a3d036603780d886c301bc4a8435780de39aa1a9c06f0a110d3e0378b10856701bc159434580de241a1a1c06f11650c2e037830a867f01bc1e7432b80de12b2193c06f0bf50c7603785ec863701bc596401f80de007a18bc06f17ed0c1e03793ca85f701bc85142f180de1d5a160c06f05810b86037873c85bf01bc5f542dd80de4eba16bc06f15c10b4e0378914859301bc489422580de0892115c06f04550b1e0378ada858b01bc54542c380de2f5215fc06f13e50af60378adc857301bc4fa42b780de1cfa156c06f17c90a9e0378bec853f01bc5fd429d80de2f6a14bc06f13e10a5603789fa852701bc4e3428f80de27fa145c06f13010a2603789da850b01bc164428380de1cda140c06f0e7509e60378b4084ef01bc59a425380de2ce211ac06f167508860378b1a840701bc4d8420180de2a4a0efc06f151d07060378a5e837b01bc54a418580de2a5a0bcc06f12c905ce03782c6824701bc5fe410180de2de205dc06f1685029e003801b0132193c300806501ea029c081850f00de0194003801b0132193c30280f5014e1e2c224810307620404300865523ee52fc26f83d9081202ec33d88a7068a0b8c1ae865f024613c4247412380de011c0298184817701bc07a94db14aa0d248388201268d029e00380bb00de000404c800723ee52fc0468069014e03fc2b2945b17b2092450e40ff80de52fc046824d020a2584124899c814f))))) (q (q (q (ReplayFast.packedGroup 6 0xa3625e8cce84e7440451f425d874e0e3212cc3a7071d00061e4800084930f0400042418786000211dc3b5000108a61d9800083e3162c00041ef8b0e0002030c061000107a62bd8000837315cc00041b1870600020d6c389000106ae2bf8000835315dc00041a7876e00020cec3bd000106662508000832b0e7c000418d873a00020c4c4a90001060e3388493112e2dda0a7c14f1b1102fe05f95388303186415b41738aba17ac31741278b1a000202ac055024d059e1b4802682cb18ac30e8f3282c7216c23f881b047e111c209800102c6083c0d38329199d058e2628cad195e0ea44b8415b995e06c46434159898609541fc4035806a00a2015c3c5000205640ad802b1a91056e1d483af1a8d05661e280011eb2352c1d58f5282af1abc9b483a906e63b7c7324155849e21ec6154125805204941e280011a7206ac34f414fa0160eb47ff4087810e00a20a4cf13200e06bc7e74147919e1c0a0a2c029028a051c1d58e9d03563c3a0a3c48700510516418802880db05b40b5805d805201743cb806d075606bc787413785da00a2095c2f7005104664e99404822f02dc0798162822b095c12c8df4822309b4197410daa4a0d72085c7bb1101042600e85a50b4e141427e851918f21322077c93502aa39a44a08d1a81b30adc08840999b7e3f4c0f88ecc810f34e40d789171ff501b66c583ab200101761d783a91b0206bc69b40518d0a0852024c04906160cfa024cb23178500ae7a883ad1eb100a604380ed010e00ac014822480570174043802b0c7e03b2015c08700da00ac97780ed022e0a34028402b8056012404c402b8056009c0d6808700da3c141b680a98c9203b2015c02b1d210176036836c805701b47448d15010e0db4745802b014a36548768225025a0172024c06d010e19141b64029825a055c0b4816d00520122036c08700da093c076406dab5e01b2024c0491f3d01b601d874710be01b44a6405d9ca20174723409981da021a036c08707ee01b40c98645110901b60c683f7010e0e7c1cd81930c8e47bc0364087810e02641ca8445031a0fdc0c980a9110a190c2c5885900e902a6242891c81330db4043852d0132021c06c80a9195632a447340d9810e315462b88e6815302a46688ccf11cd0266043864302b1021e2b58071010e26646468098810f56b404340d7897e0f1a068c43b1e7502663ee801c810f56bc1b6406b8e1a0a02034c21906cd019e0d4851b060900a6014836d0ad600ec038806701ea01a48529261265a128447690ce80d30db492a80270c320f7412781bf00d201ac79e8eb71e76238c76d406b81523b347e7887d1df501a66a18d271ada21f46994067805215ac03880670c320604008864f003a04540348855010901a60c08011003a16bc2b5802706da00ec3a380691ad60e4c30b825080d301a40548ecd1f9e3a2c2a280d680d33cf475b8f3b11ae3982033c36d011a019ca65927880cf00a425283c9073e15ac00380e7272100a63208647004e00a4046872b00ce0342014c069044a009c04c83a7010e01a411280270c32036405280291da63b3c6cd810b07721a8c04281bb00f21fdc219841f06c63b243f781e9159500a601481c5066100a603590ad1d1a00a443f81bb0ec604f477e406b91ae01aa06cc2250c323b347e98fcf0a360ee49eb87f91df61d940dc858f1d1502660348225009207ec00080991ad63b347e995f1069e262c0f7953281a30364034836d071e03bc91480d081df0db406c838f00d2089432081bb096e0e4c6b5881f2be1036601d836c81af1dd4353825081a30e4c7eb406986da087c12780690076429494b91e500a101a61b6821f049e01a493083951c3e0902036c0ef1ae901a625083c9090a43541b68387070a111410f824f10f23de41ef902507962474013806900cf13cc320806680d30db410f80690306014406c832c80d356bc10f4049854601241b68069044a56bc0c14069809201a432380270c820db41518619043e01b41d3803b010a07148f2882281330e9c042839280db01b4043cd271ada35c41dc87f7027a08ea036c06d1da63b3c1dc87f90eca07142c78e4680db01b48568e8d04ba38aa036c7950fee1fe43b687650fd6163c035881f03723a2a035c51b038a06ec19881951ca101a67ee8d751daa3f5c05283af0082372403c8fc301ae1dcc3a695bb1c65019e1b68007011a1864073809d00ce01ac6df80691b8901ae003831b04921bba034c0a51b36370428d819500763de46d040679a4e35c46b5822f1a0101263248d751daa192431f8fe71fae186432280270b3655546e48ce719c601e446780711f863a541398527172e0cb443d880b00da207200bc011002e0124112834310b2265c7304049802e31b42228081010a50a402486bb19ba059c1b28ca9119e09a46414049888a165c40d8c8304d2474466e4017802e043436480478d76208a00bc01700fa021404094a10b2e0344170948d00ce13ec29785310a66011c15b80e709e20acc02487c329ae066414289a2809313c43b0959523a6005402480690e161c4419294a880d3123435282c1050a5242033c2e10b2e528400b80810022009c2c88d2b0a96019c034906d043a0d5c0b98f9b1f2e18740d140698a9a0adc27883c280cf152c0844047a91a165c29882b7050613c437494a929ae56548e988b10e22) (ReplayFast.packedGroup 6 0x4b4aa895d0809f019c0db8d651a8218940d189a700e202840779551009e253c0f88d5b013610e40ee8007046903be05080391a2635046ac8d63036a019c0db8d650c4a068c0be8d250bc6021420f8363000e0af2050c0391a8235646b181b500ce06dc6b286250346269c103834d1ab6253c070817d013a021400382d68073019c0db8d651ac6166c6a08d59036a18940d18651134e00e40df8d3103aa0284692854701de04f40c887830f3e086c2fb85f90dfe108c0f781d281df019c299842c814306fc6988533007201c46ac854f009e253c08683691ab5019e6a08d5f134e019c096820d01de052c0e58cc70631019e1668d411abe269c6b08c531ab231440e88d63063206d40818067003a02149c788d324360282033cd59036a00ec03881bf0a7e34c40338d250aa6013c4a7810d053e010a081c1b500760b1c0c3810306610b366af8d611aba0ea410a41d19ab249540e88d12853f356416582cf05a2356c49e8d50845f0ddc021422b8c86359a10bcd131ab207461318d06836f35046af81b7034618ac6b1817f03a2344c11583dd07ee085c21d878d1ab908ae6a08d5f036e068c31586c71ac507460bf81ca836f18f46b3418f89be054a0b6c5db010a17620b5c20b04320bcc13c4169846e23b20b2c1ef0615053e21d824081f7053c10a40f981f603e4a928043208a059416782cd1de1059607d80f92a4a010c3e8904482c3068c495843d1245052605983271f4d051e175837c828b021421d81f8825f135c0a9412986560092092c05d010904767d481651f563cb208dc0a1038a37fa087c4d102a5041e00780b10a02437a076c11d004d039600381a281531e1c20940a58c3208aa046c23709ad021e02182f305d60a7c0de81d105390176094808d01ca02a4076800f0c82021c05295af00ba0852052c1250e321c0c127803b014a0f7c03882d4810f1864112812d292a05840ba8703036e028441188330cba046c04380270d7208bc16a4087806601c4aa783df07a64e04127870880bb017404340a981520232072c0e5011901b6046806d01cb191c076406d825208940368589024e051c21d81a280db04a411280e502d656bc036821481cb0234094870306b60dfc0d186410e4a06dc07280290e320bf417b83af061604ba072c129011a068c32081b70e060894007812d006605840ba88330142208c08d86b3004e1ae42cd955505aa01e4038954f14520f7c127851480db01b4043c0870291023606293f5018a04a40728107011a068c026843b08c9023626f8225011a208c196817502ee367c48e8124820f041c11240e5818a04a446180e5113a0cb2072c08d2452225419640c5825203140a28169021e0cb41fa94e501c905a61128117020f05ac0b48106828b03140948225021e0cb4481889d10464bec0ba83950249043e112816b02d200e443a8107820e00a2036c16d02d601b410a40c58252089400780c5021e00e443a8a02821f0cb447c81171cf214d41a485a50b4e0392062c225025205140628129044a15e434b810f065a23d41fb81250c7605842ac8920821f043c0a2c1450a7a280a0a2c583065a0fdc33981750249031609480c5098a1304087832d11ce063c35a40c58252054c272810f018a435c1964125824a051410a418d831a00021bfc61901d9053e21d814e82ab0bf417b82ac825301cc49b84fd021e01cc076880b10f61fa4094815525fa0f7a1bec2f303650db61fb801c86d30b3c0214367832a22c40004277841609da1b2c6e904a10d7632a81a286af07c40d142d7958e10cc56542c78c5610bc21c842303460b1c107808515de001c57642c7858e023416b40678b3e019a1a7d24d00850c6618c864f03450c960f781a2835306a419242239bee08dc22180630826130c45840ab810201f411180aa86871cac026433385f2009a189c6a109c61852144c3d3035d03460d181ef0651010e144831313ca03440d1833313d2010c4f588fd16fa27b2199c31313ca27aca7a87ed0f560a2417c82b123860d62189c0d103460a2427380e703ee02344b189ed13be1c9c5ad40d193d60ccc068872706ad03461b2828905f20d3c4ef8219068627b418986dd080627843a183d30bca1054208807901a208da1a7c289043227b41898b12868727b4073896306260a2410c8403238227847dd85e5086a10ec0fa89de86270a24189836486670a2417c89e50666133c4e292bd069e0d0ca5789ec869f133c14492e90fce20643f1912906ba0ac44f482f9257a0bfc21e85bd0dfa119ca7885e50db64b344f6434385120be41ab8727069e279401384cf1eea0d0a1b2c0e712c50d5e14489e905620d741ab89e486bb0be42a8435793d20a240739552869f16f42dd808513bd0d0e35086190686128ca90808511250d0e2db872713ca24144f1433f86d600a2199c33305f227aa199c9e50666068c15291ad099e27aa199c9eb066627a402183d113d90cce4f281e1135d0cc604280b4865f010c0d14329846e092210fc21f03450c960c68248861b08dc20b430b831208dc00043058312123a17dc00128520902047c2f9040e023c20341af846e104a03dc1af00f50b86242906683fb374c10a40678c52019a0a8c1510281008601081fc801703e4005402d805a0bea16ec5b707310b064ad882282b7056c66741d383a60942159c5191331)) (q (ReplayFast.packedGroup 6 0x10a421d8137024e0ab40cb81f50e1a1cd2046c00b011a00d40e28085049e0fe41ea95ad02dd00d604680a1011a03f4075892f00fe0e1c42d803506ae232a050c1d5010a20e41a3408d83a208ac46783910109002e084800b008f23140a9400b82120284005821b0d02122c23f8085119e08ac0e8808d0659002e08480a1008e03740f880fd125e07140fa800b10b600d206ec0a1008e03d4084833f0a6608fc0ac8734808f04240758047042e037404240478142042407588c50d020754244825b008e0942050c00f014103ae130892e81430b6c07584e50212049404280a103aa01d411983f5119607b416b40a1810a042407582db024a07144de80f7038a1394462885902b207bc87a80a081ef1394462824f000e03dc1b683f302360b5c0ee80a085b714cc297882281d7042410d821701d614cc03a808481d7086c0f88549042e267c0759231068e0212050c2510142096a084c085072a10ec2148109071e0dfc113883901d9089e113885705120552113c1f502a90426084805d044d042602e852d06be0da411f833107ea0fdc21d8083045e06e408487e901ae0b6c42d847f04810e56042821106fe32c465783950d5e046407a853306b60da41a6438f8a5a0e3a1cac073010a08441bf8caf19621f720d1c0650491052630c8148823b18643064043823a010a086c619021903de07b81a280d71864035401f8c32007a033c61900cd05b630c816c82c718640b143438686068a0b2c16503450cfe91181a285970b2c19f41618c3205821c9c61926a50d961b28042835706ac0d140fd81fa068a173c2e7008503fe07f8042802f186400b40d98c32036209dc2cb02750b7e16f804282a30b2c0a8424d8c320932138c271008505be165816e849f093c0d141d98c320762137c26f03450b6e16d804281d703ac02141db83b6010a1c8c2cb0e0109ce1398042805b1864016426184c2068a037c2cb00dd0e3e30c8a2286d70b2c1b5438d8c32140a1c5c6190e350b8e1718042817f02fc02143899286010a1c3c2cb115d0c7e30c831e868b0d140d1419f8596067a1c2c6f70345064e30c819284db09b402143838c321f121afc61906bd0e0630c948c85370a6c021437d859620a21bbc82500850da630c88f486c70b2c55242a18c320a821adc61911d10c5e30c831686a31864784434d8e3e010a1a4c69d03450ceea03804286734a8c02142f185960bc219bd0dd00850cc630c88b68657010c46481a285230a440d143218c322292189c61b03450b96ac6804285c31864ac442d98c32184a15ac2b500850b5e289804285ab48940d142d18c325162167d46500850b3630c83f0858f0b2c5c042bd8c32223a15bc6191e690a7e30c8fb685074aa40214281a3ee068a12fd1db0085096e22d804284ab4404021423f8762010a11ac6e9008508ce2e581a284631cac0d1422b8c92068a10dc63f0345085e31e81a2841b18e40d141f18c6e068a0f7c589034507b62ba81a283bb15c40d141d58ca2068a0e9c5d10345074632281a2838b190c0d141b985ca010a0dbc2d9008506d61198042835308c402141978c320a0a0c8c6190501063e19b8042830f138ca05416b9c163f720aecccb047e0b44661413f826604fc01c805b2ae60a2c4c783d112f9052e10182ef1381052697f8350826316f40f6408d90f6139435586eb243621cc046411d89c61ba4264411b832e010a086c54918f9041e0328240820b1b34364904c81ef175432840ef8596513417981bc81d306240d440a38a620002048c1b9034500f6329803c811b13944a380e2810f00ec19840498076021412c404183d2063201ec3210345001e848803d0a7e021405a81cb038a007c0f88655212214fc01e8085016a007c0f881c50396498412a8087000e07c403e81c50396066407a831902a601242ce80e30fae0f6c07b808c800f137c003872f00820c62043c01f010e039c003809c810f424429f803d010a02d400f926104aa07c403e81c503960c64469804983e20c6407a810d02a613242ce87d720be1c3412d85111211007e03e81c503960214930853f007a02d40cc825501ea007c0248087056e0a0434a87d702a6135c2888318810f012400f81a3038a072c042807b82ce050c4fc4049803e068c29f803d010a02d4930825500f61c9c26f807d038a06fc0e5819901ea0c640b3904d0bca039c3eb905f0cca1afc2888909043a041c02486db285e04c417f811b04320a5c0d9828f086a16ec85c88470e09012617380e9008601240b580911db901ee00f81a300fa07140e5808524c214fc01e80b50332424407a807b00be08ec0a4904d06260a0a03dc4df003e07140e5808524c214fc01e80b50332095407a831901de000411b868280831a0c94587d6803f068c03e81c5037e072c29f803d010a02d49309091025a095407a815d248607a411493711c8a007c27384df04be0a0c07383cb08fa1f5c8388107043a0b9c193811d281a021c2b5401f834607140df81cb056e07640a181051dae3d848088f171f5e010403d80a31fe6007c6ee4143886a10f460f82f9058504f66778cc10c4a33ea086c4e5031d040e19d804281df06340008319079608dc17040a18d26050a033c693086e0a0a027c339008500e601c804f038a085a027c05d0073357c03381b71aca350431281a30456269c0338039009e) (q (ReplayFast.packedGroup 6 0x1794158808f1421013617c804c80931fb43d58048809b005c93587ed0f5610cc035835505fe02aa024c2f92261005e015804d002e0cbc51d4017805628e40a089ab001600ac0268a39142a05041978a3b0dba005c51089bb062211b200bc00b00d6030c03780e300560154515804d065e28ec34c8a1502822224049809513760c4400b842f06f63fac005802b142a2224026869900d6030c03780e30126025400b832f147605044dd831114721b743ec80550091005e11b818902ca00d401b801680df002c01580551456013451c806b065e28ec36e80c30d32285444484e505fe063c4dd815108da288422882370312059401a848f006e112c26180a880ab002c015804d147201ac1978a3b01861a6450a84d502822224272844509461da417c803b05fe03840c789bb040e464ca758b37144219942f293fb046e0c1c02a842f013100ee005869909ca030c3b484a3088a038c637931100e2439c29d803b016a05a4012404d809a0214037802b146e01ac51c808d1476020c0c784ff059e115a046c00b039a1b94416404d801601ac04280c300de00ac51b8a15028222245158a390cd602349f2950b147620d441f86a1067a0cd43df87ad011252dc48d8379009a288420f8c630d220e5c2f28be6811b002c0158a391456021450a8141011a28ec0ed867b1442107c28e408d801600ac83c8a39146e285426e8140810b00ac51c802b00d602140488103011a28ea048c02b146e27443c48140810b002c0158a1509aa28dc4e8868b26da01bc0a08085104e28ac22b86651342465a042c06b005628dc4e8868b26da0504444808d14760b7c5158085092d02360158a3726da050440b89ba810b20bc3d5814d1375020e015814105de24044dd406f801601ac0158491146e28540a0808300de021451d84dd1471021623d8475005609c2037c00b005628540a08a3909aa01bc8184083801600ac51b8a1502820bfc041842b1471020e015814100d6063c08189d114760f4451c404d89c20ca411b81ab01220b541a4804c80ff002c26784cd053901d60059259134901ae0a9802b801601ac14080e709ce08b40fb8b1f0686108c11880e5013a00aa035c00b0502039c07284e712d62d74508406981ce05e2026d22d06e9011e005803b04b202d429d94da806b062406840319bee018c0ca824880570a646ee40178252025a005c00b0109004638a81908017017401a8017049e002c033801105fa0dca008c07f002223840268011802e093c00580670056003c023807f118a004418c835d0066007401882510e2a553c08740318016062412484890965004600b824f0016019c0158323002e08cc0e9800f00ce00d412788c500160f7403a8c790f6a4da4357820d07ea004417a90d705ae03a41b240119e7200447308f41025a00c2033c20f03fe080a01ac017118a00d451c4047802e093c0334035802e093c01a8439008e019e1e981f5046e231c825820d0bd1011e4248035808e00d42728caf00fe1f7407a8118808f005c023403583fe083c13c40178016084400b8319006a10ec41c8118806b002c00b83191072002c00b8319006a00ec0d2821105ba3db4034899f003a035c0338f2105b20ad2033c03b03620a2411b807121a6417c035806700ca1dfa034c211002e002c16e8ee502ce04c4176818b04f100d6005801702ce0844034811905ba10a47b68035046e0552034c017009b002c41c8318802f4bbc108800b07ee0da400b87bd02ae31e43da86af26d2188401a8237023a1c3486b40358016068c12481890301005e108800b07ee00ac01983f506be0c7c06b816321e9002e046800b010a01340348211006a23340a2899903f210a4041819d0d1a1cd40aa80171e89020e034800b010a013401a88cd010502360058085009a01a401a817102f6020e0a2801d03f200a4214822680d3021401a800b049e1a344668353009b05dc1124035801600d449781d1119a03aa01ac085006a14b4005821106d20e3c0bf835f06b601340c88069044a04f40418cbf069901a60bb81710f79013601a852d001604140cb8393009900d60058069006a1b240594035806a14b404683830109023618a803509c6037201ac52d001607c449781d1038a08cc07588eb0052044401a838880d301a40f881c5006a0d3a034c52d00160284034848b050e03b4046817b01360fdc120408d801614b40508069050e0234076c6c901f216aa050c00b0d9a1a84296809b00ca06041c58084813714b41c9850502d901a635084e30a5a002c04d843b0142123c034817702e2056c04240a188fe15340a482bb0725026e296800b014215340ca8237034e01fc04d90cb0d92003c086875e8137002c0bb809b021a15ac1a7836b0109028635084e30a5a002c247844900d205dc0b881e90566003c2e740698a5a002c0528069197e1b24046c38102d9015e7b98f450de23db2005c08500160dfc046400b80ae023400580850422020c0f9804c810708447a28f61087a04ea02bc08d014202141af838f01da01fc07b87b50106216c426805681ef023407b80dd014103d692a86ae81db023407b80a1010a0e3c1af80f501d903de26f84e3032103d623a847f109e0a34223814e81db028404680dd86420212050c085011a002c03f80a1033e0dac07640a1801602340988211003a069408c885b10b2) (ReplayFast.packedGroup 6 0xb1c01682c51546298c17781e2805b002c0008435019a035404f87a1052e286cab289b48033006439140298002138c21d802d0e2600c200ac001002610d400a8727005200aa018c1eb0dea0c32015c00b143100a6000800b002a039c21a89690002002c010843521660a5a012c001001610a421a8a10804300040058435143500560058001002610f421a8015183d005e22282fa802b002c000843d086a10ec1218b51046e0b0c0b086a109c6005400b802105de515455080c3067a3f0c66583050301008611b86a1046a0d3c0ed804f05c60ddc305860903120aec09381b503520dd43a08249035a009200bc00b16a208dc16186a109c60c0c187823503b62a840c482bb024e030c0e690d10616244412440158002002c21e84350876090c5a882c3043208dc00a8017014a06241878aa10286030c65481868033131c0f540178002002c21a843d058608645a880a5002e0d3c0a18018802f00040058435087a0b0c10c82ef28aa3cdc19e8aa0802b000410c818103b60bbc0528f448027004c000800b086a10f450a40138002002c21a82970002002c21a8a1d0002002c21d8065209a065c07384df001e10a421a8a1112d208dc00989850556272c34c8081043a088c83882fa80270004005843b086a10a45088237024e0c2c12480610026272c06d89b48027002c34c82bb21a2004c10e82748027002c94f4007820602aa000c001009a005c0038a43052a0be463a89be800f002c000804d0dfe00ac12880070922005c3438013099e0484336829708664cec97b84bb0fc60a8c19382ff225250dc8a58ac1036a38f46db81148027013400a8016800f013400b8007002619b400ac1b3056207944e040138016000402686ff0056094400b8a43052a286417c84331fad001e0058001009a005c0038a43052a2864267913f20b649aa003c00b009a005c34380070366286c158826a800f002c0268687002e126c003800100d6133c09086dd052e10cc99d884325ee1f8c17f82a3064e44a4061914b053620b2003c00b0002013437f802b04a2005c089867b20f2001c3f187e522521fc41808fe900260a5c0d982b9052a10cc958916c80270c0489f8a3118ba290a003c00b0056000483c83bb002d000600080071bee062403584e5002600d401b8063002a1a6411140138002001c01991d30016003c003804d002e01ac272800900260304025804509a20bfc00a8699031e1da4371814b136a270410189b90306451200ac009000e00540008df7064a062409982c1212200c2003c001002e00a4003843922661fb43aa8021131e084c02d80ae8043001c000804d0dfe04fc00b800722661fb43d5802900420004026806b001e00e402080e10076580c4c4404184be195c4bd4039899e084c455805b0112350c177825e805300e40b282bf0052080a01cc00b00020a2c02d8017052e10cc36c40218002005c0fd8007087200841518041002e44cc3f687ab00720d6417c89c08043005c003843903f60004010803900830a2c02d86d88073005c21c8001009a44cc18887ed2a661eac157835505f2263a010c97b0406016c1578038800f0004026801702ca008400380330406270402480748067013400b8029057e13ac51340298016013400b83ff0be60a5c15481b280430a2c4bd83ff130d001e00584331259000600781ef00aa01bc03580290002075c225821f031213940198035046e001c24782d50522008408b4033801600cc007802b03de0154037806b005200040eb844b05d201f410f804d0dfe139402080e900be0c4c02c834508c21a0a02fc00b0a1a1984a544059843e013437f806b09ca00ac1898345003a417c2e340418016062402686ff00d61394003823b0b86123c264838508c20072019c00b001e07bc02a806f00d600a400081d708960ba403e821f0312013437f84e502ca010410a80070b861324230866106260072000c18900be065400040298016013400b806b09ca00a401983df00e201cc02e80e30b6a409417f86db00b20a5c0d985c505fa2dc47a14059801600a402c820f05ee1d4c8ce8a1a80df003c03580bd0182075c014803300d6062406f806e805304ac01482fd036501be007859d00e6030405e81d70186123419b805d06c60b2c2f484b303350156005806f00fe015497e93110cea02d4637407f8016005c24c843900fe0a5c0d984e90fc21f8c89b84d90572020c3329310810744a40d9801700fe003c026806b2296080c9328293031e00ea037c00b002e128c02a82970366136415c40558016005c24c8439022613a43f687ab009a015417c960329c626e202ac02b009a1bfc0f3404d8016013414781b3002e0a5c21984cd00d600ac1978295093619b427487e30fca44a43f8914b0d62040c11a8293039a1a841378ced04e1013602680550016005c50d89c124d61fb43d5814726990156005804d002e01ac015805504be0224037832b03b60d3c50d8245144d01be0268a4680ab01340058017143627044eb93f324d6081c1849184809b002c02a8017143a2dbc45184cf1386081c0264055865e005c02a926b00de020c219832701660be47cb408380d6040c01586a101fe09bc13882f916c23372037c7ed0f561f8c8948017099e195caf4405580160cbc4da800b002e2864a7a87ed0f5601ac015865703c208d44e5924503b6)))) (q (q (ReplayFast.packedGroup 6 0xac1588034804f039c016402580063e5a00cc33d1f75005e00b803505de00b40738055099e02c41818014802f00d4a2a8014801b179412d400b801600dc123400b8282005c05780170016003493587e1013e4adc09a40178016562c00b80370032040412a8123001649ac3f088830269006600b800b09aa02e409a4017800600dc00b832708bd005e00b800d001600dc12a926b0fc61eec02484d500b62db451984b907d9005e005926b0fda1eac012830f260d00362b6800b800600dc00680170016006401384d5009248bc3f191290fc244dc24d87e50fe201d404a80bb04e609540818ed7175a0882013c66d002d006602480170936016c7f0400b801a070426a80490016005e0068a67006e012426a805b026a01fc05780630fce206401d85e506762db417c80da801b00dc0068017052a008402484d500b6024403f80af0fce206401d85e50676291200bc4d50402024403f8abd015e1fb412a87ab14e60be4a76400d80b6012426a922f0fce206400681050fc644a40018037002e008404280d501ae1794037855b00d6006419d809500b6009c33290b8804f0b2416991290f76135402d866d28ce01dc3798f73203e1b7c0e384f90682178200cc4d5009248bc3f1912900b61b8437986a91f5d005e02484d5245e1f9c40c87e322521f9424d803701ae02540c2801701de02b200bc7f1093646cc1b0400d8052019400c400ba45e1f8c89480948007002c00693110016000c00694db006d003600682f90012004c005851d1faa014c02d802700c63cec0e38e8b04d238a2006c00d0282000c00680370072000c0068037003e1adc01a80410572124ca8b815304b6080c2f2802101b9003601a800b0006003439386cb0d92016c02280e7007200f400b8329057219c4212403d813a0c6c06880711bb1005e44580170a6e03e403d4017804e005c807403980164c4200bc2651d41003627380e70199000e006800301be005a001c00b000602dc0058009202a09947eb40038006002c01c81cb02d500e600588ad24aa015c02680d2801b002c2db800302d6012c06940038016000c2db805b008e015c03180fa8007002c001901f1fd2028404780a90a5a16a42d2800c8007002c01c80a1011e02a429685a90b4a000c006c00f05e608bc0dc827f047a03cc0068171213900e601382671c7d008e02d90b88017002c2978023007a05dc9488038808f05dc052403d81c6002c2978023011a19ec94888d9250e19f4945803901ea05c40cc801d25fa01cc01e84df016614042478237018500f6011867b001614bc94880f5033200e40b892fd011a0074039867d11b2038c0638229025d002e0118047006e023400588c3018a0362005c023011a011c01b803d001605d407b853b216e4a2c0728107001606ec8c082e6808f008c26f800f0cf602cc75e8445093e116497e865d0cb2196c023902501fa14041b382e8807b0a14011c03d01121afc361803d0106008c04980f68047003c36186bf0d8a31bc33a805d010e00240c6802319de11aa041c03d02ea029201ec6c30d7e042429a80830079042636186bf27ea002a055c53500b102460318061010a46bc055407b8a6e024404181ea80233cb41a58f3a80030044000402380460002005c00b00f60002083c00b02860002082c173000103fe89d800081fb002c1ef40fb8002002c13b40f98016097207bc0fb000103d61c9800081b3036400040ed8016068400040eb849a0002074c139000103960ec800081c70004005838c81bf002c0c9800081bb047c00040db962a000206bc239000103565c8800081a30c7400040cd801608b2063c2a10001029605280008187002ca5440c18002002c18b40bda37e000205cc667000102d6005833881634af400040afa36a0002056d03d000102ae05680008153002c1708000814f46b400040a3a8c60002050c00100160b4204dc74b00010256a1f80008127002c70f4091859a0002047c00b057a0002046c00100160ada044c00b053e0002042cc990001020e000800b2725020613d800080ff4ba40004077a496000203ad2a7000101c6790800080df179c000406b8abe0002032c5630001018e10c800080c317bc000405f8b7e000202dc5bb0001016600590cd000101560058a1480a7002c509404f8016272a026c62d0001012e3138000809310c40004045886a0002020c43d000100ee31880008073432c00040378302000201ac00b052d00ce0058a1c8063002c50d402d801625a2014c2050001009610480008043082c000401f8322000200cc6350001005600589b48013000400584350012064c00a8317053a005e17e8026802b00240108013801600040c980a680130004005843d086a2854000800b0012004c21a872714310026000800b087a10d450a80010876004c0738025046e019482680090e2207ac18683d707b2025c9af80450146041a004c00b0002004c35380e708760194012904d005208dc00a84e300321c3430580310012005c0d784c3091e0d9c45880b900a6041c17d801f06a200b40dc80b3037605f2016c001001610d4178802d12d1005e005800921ce011400b4031800210ec032904d00261a9c0738025005200643868237002a138c01881af012e01dc1bb84c905e20df40ae40318002002c3ed84e3086a130c469848f0172031c058828305e2) (q (ReplayFast.packedGroup 4 0x6cc0a0926b00061f8c89482f30101000e007828f0006002c39381408007001c00a800b0d2a000c2d1825b0009000e00484cd000620843f38819000e005400586950b6e01240559311000a096c2f2803b004209e426c82528007001c00680a90016062400a869501561b540018009000e016429b80a9001606242db827901360ca4156400d89ce001c00a800b0d2a168c0064015801e0a3a003c007001201240769010801b096c0a940078012139c00f926b0fc61eec024800d06f20fac060805b000d003600484e7003e49ac3f187bb099a002c6378015001a005c00380c100ce01b42274007801209b493587ed0eaa012426682790146008400381bc802f002402d80ff18e20f34021400d8012002c34a926b0fce20643f6875500920a9c12980a30042077c0068084802b00240058c6f09ce007c93587e30092199435d86bd002a15bc01182a6802b139c0a980b50491002e14a80150ada002a00ac00b019e0332005c0690012002c0d9400f801e00240d982030282018401080d701ba09f4409400f8012080c076804501ce02f40bc4009806200d400782f90012133c05382a5009d00260048054801f003c001803505f2002400b8013017e075c0a9818f003631ac0754009806a0024393802700660be457e8014801300d417c8009004a) (ReplayFast.packedGroup 3 0x3eec12b8fa102ee05d40284013802a000c004804500261d3c8bd81c3096212e40858750802b0024001804500c60c3c7a3801d036e092a009c0df03f1003e0018009061e01140318013001e037c02f8f5a802701e4467949500a1003e0048003001a0c3c0228063019e3d1c7a883710e9e01f40e5894f037e032c06480971c0e3d6c75d8ee1007e00bc07892da801b000c004804511fd002e003808b001600240228d971b7e098c6c8400b8012000c03180451b5a233ca4a81fc800f0de40018009008a1d3c8bd84b109720fa2002c009008a000c004805b0666000c00981c90006018c17c8f3a8007003c005836f0012))) (q (ReplayFast.packedGroup 2 0xc007804500c6039c006801103760b92008c00900060014073801f008a27045238a3901d241f40c793f2801b000c79d8f61003e00dc08180111c0e1afc006400f80060024022806301be017c02e8f5a801b099c7af4007800e002e00289c0800f00240018045061e001c005800d001e004c05280791d2e) (q (ReplayFast.packedGroup 1 0x25d40738009000600340228001003e073a000c00d0012000c002804500c60bac79d8fd7014a002c1818fbb0032038400093f30132057c7cb400d8012) (ReplayFast.packedGroup 0 0x5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33677 : (runProg 6 (evenMask 217) (s33677,get4 s33677 0) p33677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h80 h87 h90 h104 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,Z7823,(R u1 Z3 1)⟩,⟨Z1206,(R (R Z5021 u12 12) u76 76),Z1206,Z1206⟩,⟨Z2018,Z5789,Z2018,Z2018⟩,⟨Z2816,(R Z7228 u74 74),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4097 u12 12) u76 76),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1388,Z5264,Z1388,Z1388⟩,⟨(R u107 Z2233 107),Z6312,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7449,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z921,(R Z4548 u126 126),Z921,Z921⟩,⟨Z1573,(R Z5410 u126 126),Z1573,Z1573⟩,⟨(R u113 Z2509 113),(R Z6739 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7602 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1038,(R (R Z4942 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1768,(R Z5696 u126 126),Z1768,Z1768⟩,⟨Z2667,Z6865,Z2667,Z2667⟩,⟨Z3540,(R (R Z7699 u94 94) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R Z7852 u64 64),(R u65 Z31 65)⟩,⟨Z1242,(R (R Z5037 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2054,Z5831,Z2054,Z2054⟩,⟨Z2846,(R Z7255 u74 74),Z2846,Z2846⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4116 u12 12) u76 76) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1412,Z5287,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z6416 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3044 107),(R Z7475 u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z982,Z4620,Z982,Z982⟩,⟨Z1589,(R (R Z5530 u87 87) u126 126),Z1589,Z1589⟩,⟨(R u49 Z2526 49),Z6793,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3262,Z7630,Z3262,Z3262⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z4960 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1827 107),Z5722,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2694 49),(R Z7098 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3614,(R Z7742 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1306,(R (R Z5053 u12 12) u76 76),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5864 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2875,(R (R Z7292 u64 64) u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z556 107),Z4310,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1461 u90 90),(R Z5313 u87 87),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 Z2320 109),(R Z6492 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3092,(R Z7513 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z999,Z4700,Z999,Z999⟩,⟨(R Z1620 u87 87),(R (R Z5549 u87 87) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2574,Z6819,Z2574,Z2574⟩,⟨Z3320,(R Z7657 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1128,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z1128,Z1128⟩,⟨(R Z1884 u104 104),Z5751,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2751,(R Z7140 u94 94),Z2751,Z2751⟩,⟨Z3682,(R Z7774 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z183,(R (R (R Z4068 u12 12) u76 76) u87 87),Z183,Z183⟩,⟨(R u26 Z1323 26),(R Z5226 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2212 43),Z6160,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z7425 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4414 u87 87) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1513 u77 77) u94 94),Z5377,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7572 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1021,(R (R Z4925 u12 12) u76 76),Z1021,Z1021⟩,⟨(R u80 Z1659 80),(R Z5577 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2645,Z6843,Z2645,Z2645⟩,⟨Z3467,(R (R Z7677 u64 64) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z1159,(R (R Z5005 u12 12) u76 76),Z1159,Z1159⟩,⟨Z1946,Z5770,Z1946,Z1946⟩,⟨(R Z2785 u126 126),(R Z7169 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3758,(R Z7792 u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R Z7834 u104 104),(R u65 Z19 65)⟩,⟨Z1210,(R (R Z5025 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2034,(R Z5800 u126 126),Z2034,Z2034⟩,⟨Z2827,(R Z7234 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (R Z4102 u12 12) u76 76),Z300,Z300⟩,⟨Z1393,Z5268,Z1393,Z1393⟩,⟨(R u107 Z2238 107),Z6332,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3007 43),(R Z7454 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z931 u90 90),Z4568,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1577,(R Z5421 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2513 113),(R (R Z6758 u74 74) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,Z7610,Z3237,Z3237⟩⟩,⟨⟨Z1042,(R (R Z4946 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1773,Z5701,Z1773,Z1773⟩,⟨Z2672,(R (R Z6873 u64 64) u104 104),Z2672,Z2672⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5041 u12 12) u76 76),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2059 8),Z5843,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,(R (R (R Z7259 u74 74) u94 94) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z372 8),(R Z4200 u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1417 26),(R Z5296 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2276 107),(R Z6458 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,Z7483,Z3067,Z3067⟩⟩,⟨⟨Z986,Z4640,Z986,Z986⟩,⟨Z1593,(R Z5534 u87 87),Z1593,Z1593⟩,⟨(R u49 Z2530 49),Z6798,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3297,(R Z7643 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z1099,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1099,Z1099⟩,⟨Z1849,(R Z5730 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R Z7109 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,(R Z7755 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1311 26),(R Z5194 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5872 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2884,(R Z7405 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u45 Z631 45),Z4360,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1465 u76 76) u90 90),(R Z5333 u87 87),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6556,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3096,(R Z7531 u94 94),Z3096,Z3096⟩⟩,⟨⟨Z1003,Z4712,Z1003,Z1003⟩,⟨Z1625,(R Z5556 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2602 113),(R Z6823 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3328,Z7663,Z3328,Z3328⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z4993 u12 12) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1888 u104 104),Z5755,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2757,(R (R Z7144 u64 64) u94 94),Z2757,Z2757⟩,⟨Z3688,(R Z7778 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4076 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1327 26),(R (R Z5233 u87 87) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2218 43),(R Z6182 u74 74),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2957,Z7429,Z2957,Z2957⟩⟩,⟨⟨(R u80 Z813 80),Z4484,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1518 u77 77),Z5385,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R Z2457 u16 16),(R Z6625 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3147 109),Z7576,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1026,(R (R Z4929 u12 12) u76 76),Z1026,Z1026⟩,⟨Z1669,(R Z5581 u87 87),Z1669,Z1669⟩,⟨Z2651,(R Z6849 u94 94),Z2651,Z2651⟩,⟨Z3495,Z7682,Z3495,Z3495⟩⟩,⟨⟨Z1163,(R (R Z5009 u12 12) u76 76),Z1163,Z1163⟩,⟨(R Z1965 u6 6),Z5775,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2793,(R Z7191 u74 74),Z2793,Z2793⟩,⟨Z3762,(R (R Z7796 u64 64) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R (R Z7839 u64 64) u104 104),(R u65 Z23 65)⟩,⟨(R u8 Z1217 8),(R (R Z5029 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2043 u104 104),(R Z5812 u126 126),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2836 u87 87),(R (R Z7239 u74 74) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z320,(R (R Z4106 u12 12) u76 76),Z320,Z320⟩,⟨Z1398,Z5273,Z1398,Z1398⟩,⟨Z2242,(R Z6348 u64 64),Z2242,Z2242⟩,⟨(R u43 Z3019 43),(R Z7458 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z936,(R Z4584 u126 126),Z936,Z936⟩,⟨Z1581,Z5483,Z1581,Z1581⟩,⟨(R u113 Z2517 113),Z6782,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,(R Z7617 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1065,(R (R Z4951 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1780,Z5709,Z1780,Z1780⟩,⟨Z2676,(R (R Z7047 u74 74) u104 104),Z2676,Z2676⟩,⟨Z3579,(R Z7731 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1292,Z1292⟩,⟨Z2063,Z5851,Z2063,Z2063⟩,⟨(R Z2864 u64 64),(R (R Z7263 u74 74) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4240,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1426 26),Z5303,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2301 45),(R Z6472 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R Z7492 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z991,(R Z4666 u126 126),Z991,Z991⟩,⟨Z1602,(R Z5541 u87 87),Z1602,Z1602⟩,⟨(R u113 Z2551 113),Z6808,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3308,Z7648,Z3308,Z3308⟩⟩,⟨⟨Z1106,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1106,Z1106⟩,⟨Z1862,Z5738,Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R Z7117 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3633,Z7759,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4053 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1315 26),Z5205,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨(R Z2890 u104 104),(R Z7414 u94 94),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z736,(R Z4378 u87 87),Z736,Z736⟩,⟨Z1471,(R (R Z5338 u87 87) u126 126),Z1471,Z1471⟩,⟨(R u45 Z2334 45),(R (R Z6580 u94 94) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3100,(R Z7535 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z1007,(R Z4722 u126 126),Z1007,Z1007⟩,⟨(R Z1647 u64 64),(R Z5561 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2613 113),Z6829,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3393,(R Z7667 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z1150,(R (R Z4997 u12 12) u76 76),Z1150,Z1150⟩,⟨(R u45 Z1904 45),(R Z5759 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2772,(R Z7151 u64 64),Z2772,Z2772⟩,⟨Z3710,(R (R Z7783 u94 94) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4080 u12 12) u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1361,Z5253,Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R Z6218 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2965 26),Z7434,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4508 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1524 26),Z5393,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u80 Z2480 80),Z6674,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3176,(R Z7587 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1030,(R (R Z4933 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5653,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2659,(R Z6853 u94 94),Z2659,Z2659⟩,⟨Z3501,(R Z7686 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1167,(R (R Z5013 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1975,(R Z5781 u126 126),Z1975,Z1975⟩,⟨Z2797,(R Z7198 u74 74),Z2797,Z2797⟩,⟨Z3767,(R Z7803 u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7845 u64 64),(R u65 Z27 65)⟩,⟨(R u8 Z1221 8),(R (R Z5033 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2048,Z5818,Z2048,Z2048⟩,⟨Z2840,(R (R Z7248 u74 74) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4110 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨(R u43 Z2247 43),Z6404,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3035 107),Z7464,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z959,Z4604,Z959,Z959⟩,⟨Z1585,(R Z5521 u87 87),Z1585,Z1585⟩,⟨Z2522,(R Z6787 u104 104),Z2522,Z2522⟩,⟨Z3255,Z7623,Z3255,Z3255⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z4956 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z1789 43),Z5714,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2680,Z7078,Z2680,Z2680⟩,⟨Z3595,(R Z7737 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3875,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1301 u90 90),(R (R (R Z5049 u12 12) u76 76) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2067 8),Z5856,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,(R (R (R Z7282 u64 64) u74 74) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z512,(R Z4258 u87 87),Z512,Z512⟩,⟨Z1446,Z5309,Z1446,Z1446⟩,⟨(R u45 Z2310 45),Z6480,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3087,Z7504,Z3087,Z3087⟩⟩,⟨⟨Z995,Z4684,Z995,Z995⟩,⟨Z1611,(R Z5545 u87 87),Z1611,Z1611⟩,⟨(R u113 Z2555 113),(R Z6812 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3313 u126 126),(R Z7653 u94 94),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z1122,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1122,Z1122⟩,⟨Z1877,Z5746,Z1877,Z1877⟩,⟨Z2742,(R Z7136 u64 64),Z2742,Z2742⟩,⟨Z3654,(R Z7768 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4060 u12 12) u76 76),Z141,Z141⟩,⟨(R u26 Z1319 26),Z5221,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6014,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u113 Z2921 113),Z7419,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4392 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,Z5373,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6588 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3104,Z7568,Z3104,Z3104⟩⟩,⟨⟨Z1017,(R Z4732 u126 126),Z1017,Z1017⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5570 u87 87) u126 126),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2626,(R Z6839 u94 94),Z2626,Z2626⟩,⟨Z3462,(R Z7673 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z1154,(R (R Z5001 u12 12) u76 76),Z1154,Z1154⟩,⟨(R u109 Z1931 109),Z5765,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u126 126),(R Z7160 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3733,(R Z7787 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4089 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z5258,Z1382,Z1382⟩,⟨(R u107 Z2228 107),Z6300,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7443 u64 64),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1532 26),Z5402,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3182 u64 64),(R Z7598 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1034,(R (R Z4937 u12 12) u76 76),Z1034,Z1034⟩,⟨Z1731,Z5669,Z1731,Z1731⟩,⟨Z2663,(R Z6857 u104 104),Z2663,Z2663⟩,⟨Z3519,Z7693,Z3519,Z3519⟩⟩,⟨⟨Z1173,(R (R Z5017 u12 12) u76 76),Z1173,Z1173⟩,⟨(R (R Z1990 u104 104) u110 110),Z5785,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨Z2810,(R Z7215 u74 74),Z2810,Z2810⟩,⟨Z3794,(R Z7817 u64 64),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,Z7828,(R u1 Z4 1)⟩,⟨(R u8 Z1207 8),(R (R Z5022 u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2020,Z5791,Z2020,Z2020⟩,⟨Z2818,(R (R Z7229 u74 74) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4099 u12 12) u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1390,Z5265,Z1390,Z1390⟩,⟨(R u107 Z2234 107),(R Z6314 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,Z7451,Z2999,Z2999⟩⟩,⟨⟨Z922,Z4552,Z922,Z922⟩,⟨Z1574,Z5411,Z1574,Z1574⟩,⟨(R u113 Z2510 113),(R Z6742 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z7603 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1039,(R (R Z4943 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1769,Z5697,Z1769,Z1769⟩,⟨Z2669,(R Z6869 u104 104),Z2669,Z2669⟩,⟨Z3545,(R Z7701 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1245,(R (R Z5038 u12 12) u76 76),Z1245,Z1245⟩,⟨(R u8 Z2056 8),(R Z5833 u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2847,(R (R Z7256 u64 64) u74 74),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4118 u12 12) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1413,(R Z5290 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2271 107),Z6434,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3045 107),(R (R Z7478 u64 64) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4630,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1590,(R Z5531 u87 87),Z1590,Z1590⟩,⟨(R u49 Z2527 49),Z6794,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,Z7633,Z3263,Z3263⟩⟩,⟨⟨Z1095,(R (R Z4961 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u107 Z1828 107),(R Z5723 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2708 113),Z7099,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,Z7746,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1308 26),(R (R (R Z5054 u12 12) u76 76) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5865,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2877,Z7399,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z557 107),Z4312,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5329 u87 87),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u109 Z2322 109),Z6502,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,(R Z7522 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z1000,(R Z4702 u126 126),Z1000,Z1000⟩,⟨(R Z1622 u87 87),(R Z5550 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2576 49),(R Z6820 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,(R Z7658 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u70 Z1131 70),(R (R (R Z4978 u12 12) u76 76) u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1885 u104 104),(R Z5752 u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2752,(R Z7141 u94 94),Z2752,Z2752⟩,⟨Z3683,(R (R Z7775 u64 64) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4073 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1324 26),(R Z5227 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2213 43),(R Z6165 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,Z7426,Z2942,Z2942⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4416 u87 87) u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5378,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3121 45),Z7573,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1022,(R (R Z4926 u12 12) u76 76),Z1022,Z1022⟩,⟨Z1660,(R Z5578 u87 87),Z1660,Z1660⟩,⟨Z2646,Z6844,Z2646,Z2646⟩,⟨Z3488,Z7678,Z3488,Z3488⟩⟩,⟨⟨Z1160,(R (R Z5006 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1949,Z5771,Z1949,Z1949⟩,⟨(R Z2786 u126 126),(R Z7171 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3759,(R (R Z7793 u64 64) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R (R Z7836 u64 64) u104 104),(R u65 Z20 65)⟩,⟨(R u8 Z1211 8),(R (R Z5026 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2035,Z5806,Z2035,Z2035⟩,⟨Z2830,(R Z7236 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4103 u12 12) u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1394,Z5269,Z1394,Z1394⟩,⟨(R u107 Z2239 107),Z6334,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R (R Z7455 u94 94) u104 104),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z932,Z4572,Z932,Z932⟩,⟨Z1578,(R Z5424 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2514 113),Z6779,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3238,(R Z7611 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z1044,(R (R Z4947 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1774,Z5706,Z1774,Z1774⟩,⟨Z2673,Z6874,Z2673,Z2673⟩,⟨Z3574,(R Z7711 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5042 u12 12) u76 76),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2060,Z5844,Z2060,Z2060⟩,⟨Z2856,(R (R Z7260 u74 74) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4212,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1418,Z5297,Z1418,Z1418⟩,⟨(R Z2294 u76 76),(R Z6460 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3073 u64 64),(R Z7485 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4642 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1594,(R Z5537 u87 87),Z1594,Z1594⟩,⟨(R u49 Z2532 49),(R Z6800 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3298,Z7644,Z3298,Z3298⟩⟩,⟨⟨Z1100,(R (R Z4965 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1850,Z5731,Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z7110,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3619,(R Z7756 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1312 26),Z5197,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5972,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u104 104),Z7406,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u45 Z633 45),Z4368,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1466,(R Z5335 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2330 45),(R Z6570 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3097,(R Z7532 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z1004,(R Z4714 u126 126),Z1004,Z1004⟩,⟨Z1626,(R (R Z5557 u87 87) u126 126),Z1626,Z1626⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3337,Z7664,Z3337,Z3337⟩⟩,⟨⟨(R u70 Z1140 70),(R (R Z4994 u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1889 u104 104),Z5756,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2763,(R Z7146 u104 104),Z2763,Z2763⟩,⟨Z3694,(R Z7779 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4077 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1329 26),(R Z5234 u87 87),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u43 Z2221 43),(R Z6196 u74 74),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2958,Z7430,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4494,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u26 Z1520 26),Z5389,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6638,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3150 109),(R Z7577 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1027,(R (R Z4930 u12 12) u76 76),Z1027,Z1027⟩,⟨(R u80 Z1670 80),(R (R Z5582 u87 87) u126 126),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨Z2652,(R (R Z6850 u94 94) u104 104),Z2652,Z2652⟩,⟨Z3496,Z7683,Z3496,Z3496⟩⟩,⟨⟨Z1164,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1164,Z1164⟩,⟨(R Z1966 u6 6),Z5776,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2794,(R Z7192 u74 74),Z2794,Z2794⟩,⟨Z3763,(R Z7797 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R (R Z7841 u64 64) u104 104),(R u65 Z24 65)⟩,⟨(R u8 Z1218 8),(R (R Z5030 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2044 u104 104),(R Z5814 u126 126),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2837 u87 87),(R (R Z7242 u74 74) u104 104),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z341,(R (R Z4107 u12 12) u76 76),Z341,Z341⟩,⟨Z1399,Z5274,Z1399,Z1399⟩,⟨(R u43 Z2243 43),Z6356,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3028 107),(R Z7459 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z941,Z4585,Z941,Z941⟩,⟨Z1582,Z5484,Z1582,Z1582⟩,⟨(R u113 Z2518 113),Z6783,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3244,(R Z7618 u104 104),Z3244,Z3244⟩⟩,⟨⟨Z1067,(R (R (R Z4952 u12 12) u76 76) u87 87),Z1067,Z1067⟩,⟨Z1781,Z5711,Z1781,Z1781⟩,⟨Z2677,Z7069,Z2677,Z2677⟩,⟨Z3589,(R Z7732 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1293,(R (R Z5046 u12 12) u76 76),Z1293,Z1293⟩,⟨(R u8 Z2064 8),(R Z5852 u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),(R (R (R Z7264 u64 64) u74 74) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4246 u126 126),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u26 Z1428 26),Z5304,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2306 45),Z6474,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3079,Z7497,Z3079,Z3079⟩⟩,⟨⟨Z992,(R Z4668 u126 126),Z992,Z992⟩,⟨Z1605,(R Z5542 u87 87),Z1605,Z1605⟩,⟨(R u113 Z2552 113),(R Z6809 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3310,Z7649,Z3310,Z3310⟩⟩,⟨⟨Z1108,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1108,Z1108⟩,⟨Z1866,(R Z5741 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2726 113),(R Z7128 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3635,Z7763,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4054 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1316 26),(R Z5206 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2177,Z5992,Z2177,Z2177⟩,⟨(R Z2891 u104 104),Z7415,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4380 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1477,(R Z5339 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z6582 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3101,(R Z7536 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z1008,(R Z4724 u126 126),Z1008,Z1008⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5562 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R Z6830 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3395,Z7668,Z3395,Z3395⟩⟩,⟨⟨Z1151,(R (R Z4998 u12 12) u76 76),Z1151,Z1151⟩,⟨(R u109 Z1918 109),Z5760,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2773,(R Z7152 u104 104),Z2773,Z2773⟩,⟨Z3713,(R (R Z7784 u94 94) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4082 u12 12) u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1365,Z5255,Z1365,Z1365⟩,⟨(R u43 Z2225 43),(R (R Z6232 u64 64) u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2975,(R Z7435 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4512,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1526 26),Z5396,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6694,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨(R Z3179 u64 64),(R Z7588 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1031,(R (R Z4934 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5657,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2660,(R Z6854 u94 94),Z2660,Z2660⟩,⟨Z3505,(R Z7687 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1168,(R (R Z5014 u12 12) u76 76),Z1168,Z1168⟩,⟨(R u70 Z1976 70),Z5782,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2807,(R Z7200 u74 74),Z2807,Z2807⟩,⟨Z3769,(R (R Z7807 u64 64) u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7847 u64 64),(R u65 Z28 65)⟩,⟨Z1223,(R (R (R Z5034 u12 12) u76 76) u126 126),Z1223,Z1223⟩,⟨Z2050,Z5819,Z2050,Z2050⟩,⟨Z2841,(R Z7249 u74 74),Z2841,Z2841⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4111 u12 12) u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1409,Z5281,Z1409,Z1409⟩,⟨(R u43 Z2248 43),Z6406,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3037 107),(R Z7468 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z960,Z4608,Z960,Z960⟩,⟨Z1586,(R Z5522 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3258,Z7627,Z3258,Z3258⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z4957 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5715 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2682 49),(R Z7086 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3608,(R Z7738 u94 94),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3876,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1302 u90 90),(R (R Z5050 u12 12) u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2068 8),(R Z5860 u126 126),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2870,(R Z7285 u74 74),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z531 43),Z4270,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1448,(R Z5310 u126 126),Z1448,Z1448⟩,⟨(R u45 Z2311 45),Z6486,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3089,(R Z7506 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z996,(R Z4688 u126 126),Z996,Z996⟩,⟨Z1614,(R Z5546 u87 87),Z1614,Z1614⟩,⟨(R u113 Z2556 113),Z6813,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3314 u126 126),(R (R Z7654 u94 94) u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u70 Z1124 70),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1878,(R Z5748 u126 126),Z1878,Z1878⟩,⟨Z2748,(R Z7137 u94 94),Z2748,Z2748⟩,⟨Z3672,(R (R Z7770 u94 94) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4062 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1320 26),(R Z5223 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6130,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u113 Z2924 113),Z7420,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z750,(R Z4400 u87 87),Z750,Z750⟩,⟨Z1505,Z5374,Z1505,Z1505⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6590 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3105,(R Z7569 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1018,(R (R Z4921 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1656,(R Z5572 u87 87),Z1656,Z1656⟩,⟨Z2628,Z6840,Z2628,Z2628⟩,⟨Z3463,(R Z7674 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z1155,(R (R Z5002 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1939,(R Z5766 u126 126),Z1939,Z1939⟩,⟨(R Z2782 u126 126),(R Z7161 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3735,(R Z7788 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4091 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,Z5260,Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z6302,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7444 u94 94),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4540,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1534,Z5404,Z1534,Z1534⟩,⟨(R u113 Z2506 113),(R Z6708 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3183,(R (R Z7599 u94 94) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z1035,(R (R (R Z4938 u12 12) u76 76) u87 87),Z1035,Z1035⟩,⟨Z1742,Z5671,Z1742,Z1742⟩,⟨Z2664,Z6858,Z2664,Z2664⟩,⟨Z3521,Z7695,Z3521,Z3521⟩⟩,⟨⟨Z1201,(R (R Z5018 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1996,(R Z5786 u126 126),Z1996,Z1996⟩,⟨Z2811,(R (R Z7218 u74 74) u94 94),Z2811,Z2811⟩,⟨Z3795,(R Z7819 u104 104),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R Z7832 u64 64),(R u1 Z8 1)⟩,⟨Z1208,(R (R Z5023 u12 12) u76 76),Z1208,Z1208⟩,⟨Z2021,Z5792,Z2021,Z2021⟩,⟨Z2819,(R Z7230 u74 74),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4100 u12 12) u76 76),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1391,(R Z5266 u126 126),Z1391,Z1391⟩,⟨(R u107 Z2235 107),(R Z6316 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3002 43),(R Z7452 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z925,Z4556,Z925,Z925⟩,⟨Z1575,Z5414,Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z6743,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R (R Z7604 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1040,(R (R Z4944 u12 12) u76 76),Z1040,Z1040⟩,⟨Z1771,Z5699,Z1771,Z1771⟩,⟨Z2670,(R Z6870 u104 104),Z2670,Z2670⟩,⟨Z3547,(R Z7703 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5039 u12 12) u76 76),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2057,(R Z5837 u126 126),Z2057,Z2057⟩,⟨Z2850,(R (R Z7257 u74 74) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4120 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1414 26),Z5291,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2273 107),(R Z6448 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3047,Z7479,Z3047,Z3047⟩⟩,⟨⟨(R Z984 u87 87),Z4632,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1591,(R Z5532 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2528 49),Z6796,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3295,(R Z7634 u94 94),Z3295,Z3295⟩⟩,⟨⟨Z1096,(R (R Z4962 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1833,Z5727,Z1833,Z1833⟩,⟨(R u113 Z2712 113),(R Z7101 u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3616,Z7750,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1309 26),(R (R Z5055 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5866 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,Z7401,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z558 107),(R Z4316 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5330 u87 87),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u109 Z2323 109),(R Z6534 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,(R Z7525 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z1001,(R Z4704 u126 126),Z1001,Z1001⟩,⟨(R Z1623 u87 87),(R Z5554 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2579 49),Z6821,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3322,(R (R Z7659 u64 64) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z4991 u12 12) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1886 u104 104),Z5753,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2754,(R Z7142 u94 94),Z2754,Z2754⟩,⟨Z3684,(R (R Z7776 u94 94) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4074 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1325 26),(R Z5230 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2214 43),(R Z6174 u74 74),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,Z7427,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4420 u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z5380 u126 126),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6599 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),Z7574,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1023,(R (R Z4927 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u80 Z1661 80),(R (R Z5579 u87 87) u126 126),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨Z2648,Z6845,Z2648,Z2648⟩,⟨Z3489,Z7679,Z3489,Z3489⟩⟩,⟨⟨Z1161,(R (R Z5007 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1955,(R Z5772 u126 126),Z1955,Z1955⟩,⟨Z2787,(R Z7172 u64 64),Z2787,Z2787⟩,⟨Z3760,(R Z7794 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R Z7837 u104 104),(R u65 Z21 65)⟩,⟨(R u8 Z1213 8),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨Z2834,(R (R Z7237 u64 64) u74 74),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4104 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1395,Z5270,Z1395,Z1395⟩,⟨(R u107 Z2240 107),Z6336,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3015 43),(R Z7456 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z933 u90 90),Z4576,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1579,Z5459,Z1579,Z1579⟩,⟨(R u113 Z2515 113),Z6780,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3239,(R Z7612 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z1063,(R (R Z4949 u12 12) u76 76),Z1063,Z1063⟩,⟨Z1778,(R Z5707 u126 126),Z1778,Z1778⟩,⟨Z2674,(R Z6880 u64 64),Z2674,Z2674⟩,⟨Z3575,(R (R Z7722 u64 64) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R (R Z5043 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2061,Z5846,Z2061,Z2061⟩,⟨Z2859,(R (R Z7261 u74 74) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4224,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1420,Z5300,Z1420,Z1420⟩,⟨(R u45 Z2299 45),Z6466,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),(R Z7487 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z989,(R Z4644 u126 126),Z989,Z989⟩,⟨Z1599,(R Z5539 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3299,(R Z7646 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z1102,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1102,Z1102⟩,⟨Z1853,Z5733,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7112 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3620,(R Z7757 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1313 26),Z5201,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2155,Z5982,Z2155,Z2155⟩,⟨Z2888,Z7411,Z2888,Z2888⟩⟩,⟨⟨(R u45 Z634 45),(R Z4374 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1467,(R Z5336 u87 87),Z1467,Z1467⟩,⟨(R u45 Z2331 45),(R Z6574 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3098,(R (R Z7533 u94 94) u104 104),Z3098,Z3098⟩⟩,⟨⟨Z1005,(R Z4716 u126 126),Z1005,Z1005⟩,⟨Z1627,(R Z5558 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3357,Z7665,Z3357,Z3357⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4995 u12 12) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1890,Z5757,Z1890,Z1890⟩,⟨Z2764,Z7149,Z2764,Z2764⟩,⟨Z3707,(R (R Z7781 u64 64) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4078 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1330 26),Z5247,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2222 43),(R (R Z6198 u74 74) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2959 26),Z7431,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4496,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1521,Z5390,Z1521,Z1521⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6666 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3151 109),(R Z7579 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1028,(R (R Z4931 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u80 Z1671 80),(R Z5585 u87 87),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨Z2653,(R Z6851 u94 94),Z2653,Z2653⟩,⟨Z3498,(R Z7684 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1165,(R (R Z5011 u12 12) u76 76),Z1165,Z1165⟩,⟨(R Z1967 u6 6),(R Z5777 u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2795,(R (R Z7193 u74 74) u94 94),Z2795,Z2795⟩,⟨Z3764,Z7798,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R (R Z7842 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1219,(R (R Z5031 u12 12) u76 76),Z1219,Z1219⟩,⟨(R Z2046 u104 104),Z5815,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2838 u87 87),(R Z7246 u74 74),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z344,(R (R Z4108 u12 12) u76 76),Z344,Z344⟩,⟨Z1400,(R Z5275 u126 126),Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z6364,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3031 107),(R (R Z7460 u64 64) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z957,Z4587,Z957,Z957⟩,⟨Z1583,Z5499,Z1583,Z1583⟩,⟨(R u113 Z2519 113),(R Z6784 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3246,(R Z7619 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z1076,(R (R Z4954 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1782,Z5712,Z1782,Z1782⟩,⟨Z2678,(R Z7073 u94 94),Z2678,Z2678⟩,⟨Z3591,(R Z7733 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1296,(R (R Z5047 u12 12) u76 76),Z1296,Z1296⟩,⟨(R u8 Z2065 8),Z5854,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2866 u64 64),(R Z7270 u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4248 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1431,(R Z5305 u126 126),Z1431,Z1431⟩,⟨(R u45 Z2308 45),Z6476,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3080,Z7502,Z3080,Z3080⟩⟩,⟨⟨Z993,Z4676,Z993,Z993⟩,⟨Z1608,(R Z5543 u87 87),Z1608,Z1608⟩,⟨(R u113 Z2553 113),Z6810,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3311 u126 126),Z7650,(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨Z1110,(R (R (R Z4971 u12 12) u76 76) u87 87),Z1110,Z1110⟩,⟨Z1867,Z5743,Z1867,Z1867⟩,⟨Z2731,Z7129,Z2731,Z2731⟩,⟨Z3639,Z7764,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4055 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1317 26),(R Z5208 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2178,(R Z5994 u94 94),Z2178,Z2178⟩,⟨(R Z2892 u104 104),(R Z7417 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4384 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1489,Z5358,Z1489,Z1489⟩,⟨(R u45 Z2337 45),(R Z6584 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3102,(R (R Z7538 u64 64) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z1009,Z4728,Z1009,Z1009⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5567 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6833 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3399,Z7669,Z3399,Z3399⟩⟩,⟨⟨Z1152,(R (R Z4999 u12 12) u76 76),Z1152,Z1152⟩,⟨(R u109 Z1924 109),Z5763,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2776,(R Z7158 u104 104),Z2776,Z2776⟩,⟨Z3719,(R (R Z7785 u94 94) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4084 u12 12) u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1371,(R Z5256 u126 126),Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z6296,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R Z7438 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4524,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1528,Z5398,Z1528,Z1528⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),Z7593,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1032,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5658,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2661,(R (R Z6855 u64 64) u94 94),Z2661,Z2661⟩,⟨Z3506,(R Z7688 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1170,(R (R Z5015 u12 12) u76 76),Z1170,Z1170⟩,⟨(R u70 Z1979 70),Z5783,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2808,(R (R Z7201 u64 64) u74 74),Z2808,Z2808⟩,⟨Z3773,Z7815,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R Z7848 u64 64),(R u65 Z29 65)⟩,⟨Z1238,(R (R Z5035 u12 12) u76 76),Z1238,Z1238⟩,⟨Z2051,Z5828,Z2051,Z2051⟩,⟨Z2843,(R (R Z7251 u74 74) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4112 u12 12) u76 76),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1410,Z5282,Z1410,Z1410⟩,⟨(R u43 Z2250 43),Z6410,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),Z7469,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z970,Z4612,Z970,Z970⟩,⟨Z1587,(R Z5526 u87 87),Z1587,Z1587⟩,⟨(R u49 Z2524 49),Z6789,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,Z7628,Z3260,Z3260⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4958 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1818 107),Z5716,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2687 49),Z7087,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3609,(R Z7739 u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1304 u90 90),(R (R Z5051 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2069 8),(R Z5862 u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2871,(R Z7288 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),Z4274,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1457,Z5311,Z1457,Z1457⟩,⟨(R u45 Z2312 45),Z6488,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3090,Z7507,Z3090,Z3090⟩⟩,⟨⟨Z997,Z4692,Z997,Z997⟩,⟨Z1617,(R Z5547 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2557 113),Z6814,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3315,(R Z7655 u94 94),Z3315,Z3315⟩⟩,⟨⟨Z1125,(R (R (R Z4975 u12 12) u76 76) u87 87),Z1125,Z1125⟩,⟨Z1879,Z5749,Z1879,Z1879⟩,⟨Z2749,(R Z7138 u94 94),Z2749,Z2749⟩,⟨Z3677,(R Z7772 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4064 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1321 26),(R Z5224 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6132,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u113 Z2928 113),(R Z7422 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4408 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1507,Z5375,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6594 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3108 45),Z7570,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1019,(R (R Z4922 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u80 Z1657 80),(R Z5574 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2633,Z6841,Z2633,Z2633⟩,⟨Z3464,(R Z7675 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z1157,(R (R Z5003 u12 12) u76 76),Z1157,Z1157⟩,⟨Z1943,Z5767,Z1943,Z1943⟩,⟨Z2783,(R (R Z7162 u64 64) u104 104),Z2783,Z2783⟩,⟨Z3739,(R (R Z7790 u64 64) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4092 u12 12) u76 76),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z6304,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2996 u90 90),(R Z7447 u104 104),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u26 Z901 26),Z4544,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u26 Z1537 26),Z5408,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3184 u64 64),(R Z7600 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1036,(R (R Z4940 u12 12) u76 76),Z1036,Z1036⟩,⟨Z1754,Z5682,Z1754,Z1754⟩,⟨Z2665,(R Z6862 u64 64),Z2665,Z2665⟩,⟨Z3525,(R Z7696 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z1203,(R (R (R Z5019 u12 12) u76 76) u126 126),Z1203,Z1203⟩,⟨Z2006,Z5787,Z2006,Z2006⟩,⟨Z2812,(R Z7223 u74 74),Z2812,Z2812⟩,⟨Z3799,(R Z7821 u104 104),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R Z7833 u104 104),(R u1 Z18 1)⟩,⟨(R u8 Z1209 8),(R (R Z5024 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2022,Z5798,Z2022,Z2022⟩,⟨Z2821,(R (R Z7232 u74 74) u104 104),Z2821,Z2821⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4101 u12 12) u76 76),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨(R u107 Z2236 107),(R Z6326 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),(R Z7453 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z930 u90 90),Z4560,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1576,(R Z5415 u126 126),Z1576,Z1576⟩,⟨(R u113 Z2512 113),(R Z6754 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u64 64),Z7608,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1041,(R (R Z4945 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1772,(R Z5700 u126 126),Z1772,Z1772⟩,⟨Z2671,(R Z6872 u104 104),Z2671,Z2671⟩,⟨Z3566,(R (R Z7704 u64 64) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R (R Z5040 u12 12) u76 76) u126 126),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u8 Z2058 8),Z5838,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,(R (R Z7258 u74 74) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z363 8),Z4196,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1415 26),Z5295,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2274 107),Z6456,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z7482 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z985 u87 87),Z4636,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1592,(R Z5533 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2529 49),(R Z6797 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3296,Z7635,Z3296,Z3296⟩⟩,⟨⟨Z1097,(R (R Z4963 u12 12) u76 76),Z1097,Z1097⟩,⟨Z1837,Z5728,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7103,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,(R Z7754 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1310 26),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5867,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2881,(R Z7402 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R Z559 u76 76),Z4324,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1464 u76 76),(R Z5332 u87 87),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3095,Z7526,Z3095,Z3095⟩⟩,⟨⟨Z1002,Z4708,Z1002,Z1002⟩,⟨(R Z1624 u87 87),(R Z5555 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2588 49),Z6822,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,(R Z7661 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z1134,(R (R Z4992 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1887,Z5754,Z1887,Z1887⟩,⟨Z2756,(R Z7143 u94 94),Z2756,Z2756⟩,⟨Z3686,(R Z7777 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4075 u12 12) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1326 26),(R Z5232 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2216 43),(R Z6176 u74 74),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2947,(R Z7428 u104 104),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4470,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5382,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨Z2435,(R (R Z6600 u64 64) u94 94),Z2435,Z2435⟩,⟨(R u109 Z3145 109),Z7575,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1025,(R (R Z4928 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u80 Z1668 80),(R Z5580 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2650,(R Z6847 u64 64),Z2650,Z2650⟩,⟨Z3491,(R Z7681 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1162,(R (R Z5008 u12 12) u76 76),Z1162,Z1162⟩,⟨Z1964,Z5773,Z1964,Z1964⟩,⟨Z2791,(R Z7189 u74 74),Z2791,Z2791⟩,⟨Z3761,(R (R Z7795 u64 64) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R Z7838 u104 104),(R u65 Z22 65)⟩,⟨(R u8 Z1215 8),(R (R Z5028 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2041,Z5810,Z2041,Z2041⟩,⟨(R Z2835 u87 87),(R Z7238 u74 74),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4105 u12 12) u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1397,Z5271,Z1397,Z1397⟩,⟨(R u107 Z2241 107),(R Z6346 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R Z7457 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z934 u90 90),Z4580,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1580,Z5473,Z1580,Z1580⟩,⟨(R u113 Z2516 113),Z6781,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3241,Z7613,Z3241,Z3241⟩⟩,⟨⟨Z1064,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1064,Z1064⟩,⟨Z1779,Z5708,Z1779,Z1779⟩,⟨Z2675,(R Z6883 u64 64),Z2675,Z2675⟩,⟨Z3578,(R Z7729 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1255 26),(R (R Z5044 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u8 Z2062 8),(R Z5850 u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2861 u64 64),(R (R Z7262 u74 74) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4236,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R u26 Z1424 26),(R Z5301 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2300 45),(R Z6470 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R Z7488 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z990,Z4648,Z990,Z990⟩,⟨Z1601,(R (R Z5540 u87 87) u126 126),Z1601,Z1601⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3307,Z7647,Z3307,Z3307⟩⟩,⟨⟨Z1104,(R (R (R Z4968 u12 12) u76 76) u87 87),Z1104,Z1104⟩,⟨Z1856,Z5735,Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z7116,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,(R (R Z7758 u64 64) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1314 26),Z5203,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2175,Z5984,Z2175,Z2175⟩,⟨(R Z2889 u104 104),Z7413,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z724,(R Z4376 u87 87),Z724,Z724⟩,⟨Z1468,(R Z5337 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2332 45),(R (R Z6578 u94 94) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3099,(R Z7534 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1006,Z4720,Z1006,Z1006⟩,⟨Z1630,(R Z5559 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2605 113),(R Z6828 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3392,(R Z7666 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1149,(R (R Z4996 u12 12) u76 76),Z1149,Z1149⟩,⟨(R u45 Z1892 45),Z5758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,Z7150,Z2770,Z2770⟩,⟨Z3708,(R (R Z7782 u94 94) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4079 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R (R Z6200 u74 74) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2962 26),(R Z7433 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4506 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1523,Z5392,Z1523,Z1523⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6672 u64 64) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3153 u126 126),Z7584,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1029,(R (R Z4932 u12 12) u76 76),Z1029,Z1029⟩,⟨(R Z1673 u94 94),(R (R Z5586 u87 87) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2654,(R Z6852 u94 94),Z2654,Z2654⟩,⟨Z3500,Z7685,Z3500,Z3500⟩⟩,⟨⟨Z1166,(R (R Z5012 u12 12) u76 76),Z1166,Z1166⟩,⟨(R Z1969 u6 6),Z5779,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2796,(R (R Z7196 u74 74) u104 104),Z2796,Z2796⟩,⟨Z3765,(R Z7802 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,Z7843,(R u65 Z26 65)⟩,⟨(R u8 Z1220 8),(R (R Z5032 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2047 u104 104),(R Z5816 u126 126),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2839 u87 87),(R (R Z7247 u64 64) u74 74),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4109 u12 12) u76 76),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1407,Z5276,Z1407,Z1407⟩,⟨(R u43 Z2245 43),(R Z6368 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),(R Z7462 u104 104),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z958,Z4588,Z958,Z958⟩,⟨Z1584,Z5502,Z1584,Z1584⟩,⟨(R u113 Z2521 113),Z6786,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3252,(R (R Z7622 u64 64) u104 104),Z3252,Z3252⟩⟩,⟨⟨Z1077,(R (R Z4955 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1784,Z5713,Z1784,Z1784⟩,⟨Z2679,(R Z7076 u104 104),Z2679,Z2679⟩,⟨Z3593,(R (R Z7735 u94 94) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1299,(R (R Z5048 u12 12) u76 76),Z1299,Z1299⟩,⟨Z2066,(R Z5855 u126 126),Z2066,Z2066⟩,⟨Z2867,(R (R Z7279 u74 74) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u26 Z479 26),Z4252,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1444,Z5306,Z1444,Z1444⟩,⟨(R u45 Z2309 45),Z6478,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3085,(R Z7503 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z994,Z4680,Z994,Z994⟩,⟨Z1610,(R Z5544 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2554 113),Z6811,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3312 u126 126),(R Z7652 u94 94),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨Z1113,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1113,Z1113⟩,⟨Z1873,(R Z5745 u126 126),Z1873,Z1873⟩,⟨Z2734,(R Z7131 u104 104),Z2734,Z2734⟩,⟨Z3641,(R Z7765 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4056 u12 12) u76 76),Z139,Z139⟩,⟨(R u26 Z1318 26),Z5215,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2202 u110 110),(R Z5996 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2916,Z7418,Z2916,Z2916⟩⟩,⟨⟨(R Z748 u16 16),(R Z4388 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1490,Z5368,Z1490,Z1490⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3103,(R (R Z7556 u64 64) u104 104),Z3103,Z3103⟩⟩,⟨⟨Z1016,(R Z4730 u126 126),Z1016,Z1016⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5569 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),Z6837,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,(R Z7672 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z1153,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z5764,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2779,(R Z7159 u104 104),Z2779,Z2779⟩,⟨Z3721,(R (R (R Z7786 u64 64) u94 94) u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4088 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,Z5257,Z1381,Z1381⟩,⟨(R u107 Z2227 107),Z6298,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2993 u126 126),Z7442,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1530 26),Z5399,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2495 49),(R Z6698 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3181 u64 64),(R Z7597 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1033,(R (R Z4936 u12 12) u76 76),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5662,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2662,Z6856,Z2662,Z2662⟩,⟨Z3517,(R Z7691 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z1171,(R (R Z5016 u12 12) u76 76),Z1171,Z1171⟩,⟨(R u70 Z1988 70),(R Z5784 u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2809,(R (R Z7206 u74 74) u94 94),Z2809,Z2809⟩,⟨Z3793,(R Z7816 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3833,(R Z7851 u64 64),(R u65 Z30 65)⟩,⟨Z1240,(R (R Z5036 u12 12) u76 76),Z1240,Z1240⟩,⟨(R u8 Z2053 8),(R Z5830 u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2844,(R Z7253 u74 74),Z2844,Z2844⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z4114 u12 12) u76 76) u126 126),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1411,Z5284,Z1411,Z1411⟩,⟨(R u107 Z2269 107),(R Z6414 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),(R Z7474 u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z971,(R Z4616 u126 126),Z971,Z971⟩,⟨Z1588,(R Z5527 u87 87),Z1588,Z1588⟩,⟨(R u49 Z2525 49),Z6791,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,(R Z7629 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1093,(R (R Z4959 u12 12) u76 76),Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z5720,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2688 49),(R Z7089 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3613,(R (R Z7740 u64 64) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R Z1305 u90 90),(R (R (R Z5052 u12 12) u76 76) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2070,Z5863,Z2070,Z2070⟩,⟨Z2873,(R (R Z7289 u64 64) u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),(R Z4306 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5312 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2319 109),(R Z6490 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3091,(R Z7511 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z998,Z4696,Z998,Z998⟩,⟨(R Z1619 u87 87),(R Z5548 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2558 113),(R Z6817 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3316 u126 126),(R Z7656 u94 94),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1883,(R Z5750 u126 126),Z1883,Z1883⟩,⟨Z2750,(R (R Z7139 u94 94) u104 104),Z2750,Z2750⟩,⟨Z3680,(R Z7773 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z177,(R (R (R Z4066 u12 12) u76 76) u87 87),Z177,Z177⟩,⟨(R u26 Z1322 26),(R Z5225 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2210 43),(R Z6134 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2934 113),Z7424,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4412 u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1510,Z5376,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6596 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3111 45),Z7571,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1020,(R (R (R Z4923 u12 12) u76 76) u87 87),Z1020,Z1020⟩,⟨Z1658,(R (R Z5575 u87 87) u126 126),Z1658,Z1658⟩,⟨Z2639,(R Z6842 u104 104),Z2639,Z2639⟩,⟨Z3465,(R Z7676 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z1158,(R (R Z5004 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1944,Z5769,Z1944,Z1944⟩,⟨(R Z2784 u126 126),Z7165,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3756,(R Z7791 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4096 u12 12) u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1387,Z5263,Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z6310,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7448,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z906,(R Z4546 u126 126),Z906,Z906⟩,⟨Z1572,Z5409,Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6738,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R Z7601 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1037,(R (R Z4941 u12 12) u76 76),Z1037,Z1037⟩,⟨Z1756,(R Z5685 u126 126),Z1756,Z1756⟩,⟨Z2666,(R Z6863 u104 104),Z2666,Z2666⟩,⟨Z3536,(R Z7697 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u8 Z1204 8),(R (R Z5020 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2017,(R Z5788 u126 126),Z2017,Z2017⟩,⟨Z2815,(R Z7227 u74 74),Z2815,Z2815⟩,⟨Z3800,(R (R Z7822 u64 64) u104 104),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33677 ok33677)
