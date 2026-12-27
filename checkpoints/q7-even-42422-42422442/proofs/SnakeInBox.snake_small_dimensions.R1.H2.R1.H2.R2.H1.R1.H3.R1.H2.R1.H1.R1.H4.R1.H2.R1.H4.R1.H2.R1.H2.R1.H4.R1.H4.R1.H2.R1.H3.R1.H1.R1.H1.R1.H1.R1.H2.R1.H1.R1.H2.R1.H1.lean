import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 128104984289447) (lf 94569274638376) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 765699907515662356) (lf 5302231115) (lf 5302231115)) (lf 136904835899593)) (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 1062965519663857672) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 882802294725836848) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 140203907735783)) (node (node (lf 44533509398537) (lf 92369580261406) (lf 44533509398537) (lf 44533509398537)) (node (lf 12886393000) (lf 1062965523690389572) (lf 12886393000) (lf 12886393000)) (node (lf 778333) (lf 8707655927592038826022) (lf 778333) (lf 778333)) (lf 2023543)) (node (node (lf 10551960965571011592206) (lf 123157785346106) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 21475369022) (lf 6493920523659648335884) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 855787295239290930) (lf 1892581) (lf 1892581)) (lf 1139544861982818492))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 1342104577746755594) (lf 7527172396562072010796) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 130305886871749) (lf 6494019607249497178132) (lf 130305886871749) (lf 130305886871749)) (lf 16040960235)) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751766673) (lf 14966423564) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470204565) (lf 15570567272) (lf 134704470204565) (lf 134704470204565)) (lf 62129856913457)) (node (node (lf 792713258540826760) (lf 102265856147496) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103916399583387) (lf 76974940848136) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810587) (lf 6567833617236861780010) (lf 1810587) (lf 1810587)) (lf 16577781943)) (node (node (lf 123705863954577) (lf 116561655005256) (lf 123705863954577) (lf 123705863954577)) (node (lf 55530505183301) (lf 7010501415318493364236) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564517) (lf 1062953978281427006) (lf 7852564517) (lf 7852564517)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3539273) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 139650862661696) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 107762072190996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110016382146554406048989228)) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213631667) (lf 122608164306980) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777875) (lf 9002776810074652622884) (lf 1777875) (lf 1777875)) (lf 132507124957360)) (node (node (lf 10000416900) (lf 113261241024556) (lf 10000416900) (lf 10000416900)) (node (lf 1135012671898730668) (lf 6493992579054663139336) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389369941) (lf 8707746001783609655338) (lf 8389369941) (lf 8389369941)) (lf 8523849851)) (node (node (lf 125355601207428) (lf 136353267253326) (lf 125355601207428) (lf 125355601207428)) (node (lf 5302198343) (lf 7231916387398939181068) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 13153992772) (lf 7449927751) (lf 7449927751)) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 8855337980866691924032) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434569) (lf 1098968479770247204) (lf 62127843434569) (lf 62127843434569)) (lf 139104127590605)) (node (node (lf 113810124955783) (lf 139647641436176) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544503578646) (lf 950363986791481392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 1062952877159186468) (lf 6510288981) (lf 6510288981)) (lf 8389566565)) (node (node (lf 153933104447496) (lf 2080894) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115691405471) (lf 8560090965708674318344) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 104465416306736) (lf 1826975) (lf 1826975)) (lf 1711436586065756268)) (node (node (lf 26940786663461) (lf 139654620758136) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 130851279847436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 134155988795496) (lf 62129453998121) (lf 62129453998121)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 11879653541) (lf 109962437656616) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 855771900063236116) (lf 13758980235) (lf 13758980235)) (lf 136905372803241)) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 950349690724188172) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 11812470832) (lf 1728659) (lf 1728659)) (lf 140203773452495)) (node (node (lf 79724190736521) (lf 105563719991326) (lf 79724190736521) (lf 79724190736521)) (node (lf 16644571304) (lf 1099005867393450088) (lf 16644571304) (lf 16644571304)) (node (lf 778315) (lf 8707664934791293583398) (lf 778315) (lf 778315)) (lf 8121147447)) (node (node (lf 88521357615247) (lf 139650460008506) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575613) (lf 738678309214519308) (lf 12953575613) (lf 12953575613)) (node (lf 1990887) (lf 8707718984583891894322) (lf 1990887) (lf 1990887)) (lf 14093884494345342271550))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 8265060173910305767468) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793800333) (lf 8707655917696434176020) (lf 121509793800333) (lf 121509793800333)) (lf 16846282987)) (node (node (lf 42334217674757) (lf 3187075) (lf 42334217674757) (lf 42334217674757)) (node (lf 132504104607913) (lf 14966489108) (lf 132504104607913) (lf 132504104607913)) (node (lf 9002984002601856041108) (lf 16375873652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129722499121)) (node (node (lf 1204243) (lf 113260972589096) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 6124985639985762959368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 8707655929791062081578) (lf 1728715) (lf 1728715)) (lf 1693419988264583256)) (node (node (lf 123156108132496) (lf 138551887888456) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747322053) (lf 90169349013516) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 13154877508) (lf 15638241477) (lf 15638241477)) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 139651667968076) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 9003056024455457079316) (lf 113813078204559) (lf 113813078204559)) (lf 139104396091627)) (node (node (lf 918828891447050372) (lf 94567664025616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133053122240658) (lf 1044957720103157796) (lf 133053122240658) (lf 133053122240658)) (node (lf 1777815) (lf 7010555471708161441828) (lf 1777815) (lf 1777815)) (lf 16846332147)) (node (node (lf 116558232961156) (lf 139649520484396) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 90169080578056) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980386013) (lf 9003074050948594499626) (lf 16980386013) (lf 16980386013)) (lf 8523833403)) (node (node (lf 1324114368224616454) (lf 131955623329876) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 13490512007) (lf 8707664920497642422284) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 130855037943876) (lf 16577798375) (lf 16577798375)) (lf 3375385))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812916909) (lf 9298077857433082495048) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434513) (lf 103365234393126) (lf 62127843434513) (lf 62127843434513)) (lf 9298240007368016167116)) (node (node (lf 927828394321764486) (lf 109960827043856) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16577388723) (lf 14966718512) (lf 16577388723) (lf 16577388723)) (node (lf 6510288969) (lf 107763145932836) (lf 6510288969) (lf 6510288969)) (lf 136905641320661)) (node (node (lf 153937533632520) (lf 112162400469046) (lf 153937533632520) (lf 153937533632520)) (node (lf 140200686117023) (lf 12617580552) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 1062946276331094064) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139105067245805)) (node (node (lf 57727649128487) (lf 100066161770526) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 738678309348737038) (lf 110514274869385) (lf 110514274869385)) (lf 108807751456828358694338600) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 139649252048936) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 6272631656766815633428) (lf 1679437) (lf 1679437)) (lf 9150666052579048063144)) (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 116011094343692) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762089264516544363790356) (lf 107764757299268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144046262788374734)) (node (node (lf 97316511015049) (lf 116558836432926) (lf 97316511015049) (lf 97316511015049)) (node (lf 11585104751532957843482) (lf 15839518828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007691) (lf 9002866883166711824422) (lf 1007691) (lf 1007691)) (lf 16712130803)) (node (node (lf 105014166282383) (lf 116561118134336) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 103364831576076) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726437) (lf 11946033202) (lf 7315726437) (lf 7315726437)) (lf 1148555360443678942))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 128654404575370) (lf 102266795671606) (lf 128654404575370) (lf 128654404575370)) (node (lf 990904631520952460) (lf 855787293226024980) (lf 990904631520952460) (lf 990904631520952460)) (lf 15772246187)) (node (node (lf 9887797121270329483274) (lf 3416479) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1080969475564863656) (lf 122607358967856) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 974937) (lf 8560036937906308562980) (lf 974937) (lf 974937)) (lf 132507192107241)) (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (node (lf 9224218816401005428890) (lf 81372987424776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 8707664936990316838954) (lf 1663131) (lf 1663131)) (lf 136905775554793)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 846770197829599244) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 15570796648) (lf 15906676901) (lf 15906676901)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 131956428636256) (lf 97318390292621) (lf 97318390292621)) (node (lf 999912930287337614) (lf 134150351650836) (lf 999912930287337614) (lf 999912930287337614)) (lf 139104127639725)) (node (node (lf 9961376916589078724614) (lf 105562780467216) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7852154917) (lf 1004399485067329574) (lf 7852154917) (lf 7852154917)) (node (lf 1827015) (lf 9002803831672416895012) (lf 1827015) (lf 1827015)) (lf 9224480056519836713138)) (node (node (lf 450583) (lf 1638472) (lf 450583) (lf 450583)) (node (lf 69823350956087) (lf 91268592222216) (lf 69823350956087) (lf 69823350956087)) (node (lf 1135030266232471756) (lf 7010564485504485965872) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16980598971)) (node (node (lf 127004935774343) (lf 131956428636256) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 12617613324) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1071986461069115472) (lf 16040911047) (lf 16040911047)) (lf 3522841))) (node (node (node (lf 110510650499207) (lf 3228003) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 9298276037806919712880) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 103365502828586) (lf 62128917192781) (lf 62128917192781)) (lf 9298226494919463764140)) (node (node (lf 26939175854093) (lf 8855337954478412857360) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282290327) (lf 14161428530) (lf 12282290327) (lf 12282290327)) (node (lf 729161) (lf 127554355527716) (lf 729161) (lf 729161)) (lf 136905641205973)) (node (node (lf 3959676955) (lf 136351656640566) (lf 3959676955) (lf 3959676955)) (node (lf 140200551833759) (lf 9003056017858387312648) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764448) (lf 8781695110963702595632) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527037)) (node (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 90169483231246) (lf 128106595131529) (lf 128106595131529)) (lf 132506789404873) (lf 3326247)))) (node (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289417) (lf 9371954888128416448552) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162573) (lf 90169885884436) (lf 59928820162573) (lf 59928820162573)) (lf 9150666052578913616040)) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333628944) (lf 1044951121422778380) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134704738771093) (lf 12751994942) (lf 134704738771093) (lf 134704738771093)) (lf 62129856946281)) (node (node (lf 97317584773261) (lf 138549069316126) (lf 97317584773261) (lf 97317584773261)) (node (lf 138001528627387) (lf 720652915320127496) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827037) (lf 127554489745446) (lf 1827037) (lf 1827037)) (lf 17114783987)) (node (node (lf 8191210140627843104910) (lf 138551351017536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953460897) (lf 10738565132) (lf 12953460897) (lf 12953460897)) (node (lf 7852630117) (lf 130853829984306) (lf 7852630117) (lf 7852630117)) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 9002866873271107174420) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68727060930605)) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 8855301943827363070096) (lf 134155385176180) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974919) (lf 846770199440212004) (lf 974919) (lf 974919)) (lf 132507124990184)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 139100906021037) (lf 87970057682952) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321749) (lf 1044938479052324906) (lf 6510321749) (lf 6510321749)) (lf 16712114393)) (node (node (lf 125905692598437) (lf 139651667968076) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878649892996) (lf 93467883945996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 9003056047545201262654) (lf 1892455) (lf 1892455)) (lf 3293453))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 9371954895824997842998) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 103365100175396) (lf 44535523156041) (lf 44535523156041)) (lf 132507057823917)) (node (node (lf 87420906365063) (lf 123154966773776) (lf 87420906365063) (lf 87420906365063)) (node (lf 169332575715348) (lf 122608164356138) (lf 169332575715348) (lf 169332575715348)) (node (lf 1630359) (lf 8707664933691781955620) (lf 1630359) (lf 1630359)) (lf 68727597867093)) (node (node (lf 10671546503) (lf 1835104) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 8560081958509419560968) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 855787295105073200) (lf 778271) (lf 778271)) (lf 16846315707)) (node (node (lf 126455112851590) (lf 136355548954736) (lf 126455112851590) (lf 126455112851590)) (node (lf 57729796874309) (lf 9395896332) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8781713156148537688168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695))) (node (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 1004392885984198664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 1098971778305130538) (lf 53331750363153) (lf 53331750363153)) (lf 69826572574799)) (node (node (lf 44533509398543) (lf 9298113855443775946768) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953510057) (lf 1728700) (lf 12953510057) (lf 12953510057)) (node (lf 16711885013) (lf 134151425392676) (lf 16711885013) (lf 16711885013)) (lf 1135043461982863572)) (node (node (lf 12550627475) (lf 109963645616186) (lf 12550627475) (lf 12550627475)) (node (lf 1144019871287656606) (lf 130851011411976) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876645) (lf 9003074054247129382960) (lf 876645) (lf 876645)) (lf 1139548161054703804)) (node (node (lf 92919941079177) (lf 9150539910550412492830) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 9530114062) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 128108608430249) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 11342766217) (lf 100066832859176) (lf 11342766217) (lf 11342766217)) (node (lf 7181279307) (lf 792721505279934484) (lf 7181279307) (lf 7181279307)) (lf 136904835899561)) (node (node (lf 900812294115631238) (lf 3195245) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35737416605737) (lf 14966390792) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 96767761317936) (lf 696403) (lf 696403)) (lf 132507192058063)) (node (node (lf 10035244958226898321416) (lf 1294366) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136352328237224) (lf 14161576004) (lf 136352328237224) (lf 136352328237224)) (node (lf 761931) (lf 96768163708966) (lf 761931) (lf 761931)) (lf 8121147507)) (node (node (lf 10551960982613777399830) (lf 131953878499386) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 8707529812508821061644) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 1098981675117740082) (lf 1925349) (lf 1925349)) (lf 14093884496544902529118))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966025822218) (lf 7600959372857044434988) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 112713566560397) (lf 8707628896098669903892) (lf 112713566560397) (lf 112713566560397)) (lf 16846266603)) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 122606285127700) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406084) (lf 1099008062188847212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129856716849)) (node (node (lf 792721505079378060) (lf 105564391079976) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 138001394393259) (lf 720654014831771656) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827019) (lf 846773498377797674) (lf 1827019) (lf 1827019)) (lf 2039929)) (node (node (lf 123708011454623) (lf 123158724870216) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940561512800755716) (lf 7231862344203410636812) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 1071961177536184382) (lf 6778560549) (lf 6778560549)) (lf 3326211))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 112163608428616) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1098959680724140052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 110016824881924623630434348)) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945163411) (lf 950363985986175012) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827033) (lf 93469494558756) (lf 1827033) (lf 1827033)) (lf 132506990739632)) (node (node (lf 116558232961156) (lf 123156845821996) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551150198956) (lf 7231862342004387381256) (lf 138551150198956) (lf 138551150198956)) (node (lf 8389369933) (lf 107763548586026) (lf 8389369933) (lf 8389369933)) (lf 8389615731)) (node (node (lf 125355869642884) (lf 138552290541646) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736546106405347334) (lf 8707655913298387664908) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449927719) (lf 127556503011396) (lf 7449927719) (lf 7449927719)) (lf 3326223))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8855355995265201438784) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523123217) (lf 11007164452) (lf 44535523123217) (lf 44535523123217)) (lf 139104127590573)) (node (node (lf 711647915559436422) (lf 92368640737296) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819292339) (lf 1004407182319927344) (lf 12819292339) (lf 12819292339)) (node (lf 5973385289) (lf 1098981674178215972) (lf 5973385289) (lf 5973385289)) (lf 8389566549)) (node (node (lf 153937533648916) (lf 102266795671606) (lf 153937533648916) (lf 153937533648916)) (node (lf 140200686117051) (lf 8707664918298619166728) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 8707746005082144538672) (lf 1843297) (lf 1843297)) (lf 1711436586065756252)) (node (node (lf 22542605918217) (lf 139654889193596) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 134149814779916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 130857722298476) (lf 66527500509225) (lf 66527500509225)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 113260972589096) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 1062937482922655764) (lf 15772278987) (lf 15772278987)) (lf 132506789159081)) (node (node (lf 2885787659) (lf 3162479) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446957) (lf 950350790235832332) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 103366039699506) (lf 1744981) (lf 1744981)) (lf 9372026984762366017742)) (node (node (lf 88520417992845) (lf 109961766567966) (lf 88520417992845) (lf 88520417992845)) (node (lf 1531963) (lf 15571083368) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 97867675353126) (lf 680011) (lf 680011)) (lf 8523800691)) (node (node (lf 105014166282395) (lf 109964048269376) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421873) (lf 747685508469276684) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 9002866889763781591090) (lf 1990891) (lf 1990891)) (lf 115457101795695841518534718))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8855355984270085161004) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 96766955749396) (lf 130305886822541) (lf 130305886822541)) (lf 16040943819)) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030800529) (lf 116009483894820) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002017000365523092) (lf 6494001601647080685604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129454063665)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 666607517010395144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 9002803834970951778346) (lf 2056403) (lf 2056403)) (lf 13872496543863466164312)) (node (node (lf 123158188531870) (lf 139651399532616) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840344261) (lf 7231871351402665394188) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 127555966140496) (lf 15638241445) (lf 15638241445)) (lf 3211529))) (node (node (node (lf 4764852231) (lf 3211601) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 123159127523406) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 127553281785876) (lf 131405532717199) (lf 131405532717199)) (lf 132507057873101)) (node (node (lf 918828891648401540) (lf 1179664) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133053390676114) (lf 1071972720797663268) (lf 133053390676114) (lf 133053390676114)) (node (lf 1728711) (lf 792723699739787300) (lf 1728711) (lf 1728711)) (lf 16443662515)) (node (node (lf 14228299908) (lf 1490998) (lf 14228299908) (lf 14228299908)) (node (lf 35738356244511) (lf 6494001586253917896712) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832804045) (lf 129753781469226) (lf 14832804045) (lf 14832804045)) (lf 17114833147)) (node (node (lf 10847144912192706764806) (lf 136353669906516) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15503843527) (lf 97865930522636) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1062977062656868432) (lf 15638257863) (lf 15638257863)) (lf 3408153))) (node (node (node (lf 4899282953) (lf 3514795) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577741) (lf 9150539933640156676168) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 11141382182) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368016167084)) (node (node (lf 927828394254614662) (lf 116557896908816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819292327) (lf 1044951123972915250) (lf 12819292327) (lf 12819292327)) (node (lf 8120967257) (lf 1044925280483409956) (lf 8120967257) (lf 8120967257)) (lf 139104664576213)) (node (node (lf 1269787) (lf 113261912113206) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 104462731952136) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 1071953475720052784) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139105067245757)) (node (node (lf 57727112241161) (lf 102265185058846) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 792721504877281294) (lf 128106595147913) (lf 128106595147913)) (lf 108807751488355205487591464) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 8264979106917989695528) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 6493992585651732906004) (lf 59928820162629) (lf 59928820162629)) (lf 8855486620552901755048)) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 122608164110348) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632852) (lf 129754989854828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144046262788341966)) (node (node (lf 97317584773263) (lf 123155906297886) (lf 97317584773263) (lf 97317584773263)) (node (lf 105016045559987) (lf 15973736558) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 104464745218086) (lf 614427) (lf 614427)) (lf 17114800375)) (node (node (lf 105014032031887) (lf 123158187999296) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559217) (lf 882793497290637324) (lf 12953559217) (lf 12953559217)) (node (lf 7852597349) (lf 8707908135768241799218) (lf 7852597349) (lf 7852597349)) (lf 1148555360443547838))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204810) (lf 131953610063926) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1062962225558880396) (lf 1098981673104474132) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941613)) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1080961228892078224) (lf 122607493185586) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 729111) (lf 91270471270436) (lf 729111) (lf 729111)) (lf 132507192107185)) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 738678308946083848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 97867943788586) (lf 2056347) (lf 2056347)) (lf 16712130805)) (node (node (lf 3020234789) (lf 131955086458956) (lf 3020234789) (lf 3020234789)) (node (lf 117111747289221) (lf 7010528436916257636364) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 15839232108) (lf 16443547845) (lf 16443547845)) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577771) (lf 139653010145376) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071978770998050958) (lf 747687708834709540) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 130307900154029)) (node (node (lf 9961593089371192508422) (lf 109960827043856) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852154901) (lf 1044957720237375526) (lf 7852154901) (lf 7852154901)) (node (lf 2023647) (lf 96768029491236) (lf 2023647) (lf 2023647)) (lf 2007157)) (node (node (lf 3691241495) (lf 1671244) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 846770197561163784) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 8560090987698906873904) (lf 794719) (lf 794719)) (lf 17114816755)) (node (node (lf 127005875298439) (lf 136354475212896) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259987013) (lf 104463000387596) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 15838576720) (lf 16040911015) (lf 16040911015)) (lf 3359007))) (node (node (node (lf 92918464454789) (lf 3309923) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884109) (lf 950336496316022792) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395921) (lf 882798996190953514) (lf 53331750395921) (lf 53331750395921)) (lf 9298240007367613317292)) (node (node (lf 44531361898509) (lf 9298059812248247402512) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 14966734898) (lf 16577388711) (lf 16577388711)) (node (lf 991321) (lf 9003074047650059616292) (lf 991321) (lf 991321)) (lf 139104664461525)) (node (node (lf 10671579283) (lf 138550679928886) (lf 10671579283) (lf 10671579283)) (node (lf 864796144299327646) (lf 127552476479496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709958095008) (lf 9003056039848619868208) (lf 123709958095008) (lf 123709958095008)) (lf 139104664395965)) (node (node (lf 57727649128457) (lf 8264961087021922041886) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 93468018163726) (lf 128107668906121) (lf 128107668906121)) (lf 132506789404841) (lf 3162411)))) (node (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 15637749897) (lf 102266124582956) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 8560036929110215540756) (lf 59928551661581) (lf 59928551661581)) (lf 7449976939)) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 91882494649641645356941328) (lf 1044957718492545036) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134705007206597) (lf 1062957274937262148) (lf 134705007206597) (lf 134705007206597)) (lf 62129856946257)) (node (node (lf 97317584773257) (lf 139648580960286) (lf 97317584773257) (lf 97317584773257)) (node (lf 103916399648939) (lf 6567671468958578475016) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 9003074048749571244070) (lf 1810643) (lf 1810643)) (lf 16577880247)) (node (node (lf 8191210140627843072142) (lf 139650862661696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194305052832) (lf 6272631652368769122316) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693637) (lf 134152364916786) (lf 7315693637) (lf 7315693637)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 131953878499386) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 104463537258516) (lf 1695823) (lf 1695823)) (lf 62129722466349)) (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 1826976) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 7010528450110397169700) (lf 581655) (lf 581655)) (lf 1085498367919587504)) (node (node (lf 5704425491) (lf 102266124582956) (lf 5704425491) (lf 5704425491)) (node (lf 139101174472877) (lf 1062937482117349384) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321741) (lf 1062952877561839658) (lf 6510321741) (lf 6510321741)) (lf 16712016089)) (node (node (lf 94569275629700) (lf 116562057658446) (lf 94569275629700) (lf 94569275629700)) (node (lf 1026937276696404100) (lf 6567833600744187363340) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449944167) (lf 127556100358206) (lf 7449944167) (lf 7449944167)) (lf 3326221))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059277) (lf 9150539925943575281722) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 855774099891798052) (lf 53331750412365) (lf 53331750412365)) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 131951059927056) (lf 113809185431687) (lf 113809185431687)) (node (lf 169332575600660) (lf 14161362986) (lf 169332575600660) (lf 169332575600660)) (node (lf 2023575) (lf 97867541135396) (lf 2023575) (lf 2023575)) (lf 8389599349)) (node (node (lf 12282224791) (lf 1966192) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672799) (lf 8707655911099364409352) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 1044938479454978096) (lf 1843423) (lf 1843423)) (lf 16846250171)) (node (node (lf 1035927981128999046) (lf 138554572243056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535120437257) (lf 127552744914956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 9003074085033454960744) (lf 1908841) (lf 1908841)) (lf 3490079))) (node (node (node (lf 756683911430455428) (lf 3228009) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707709976289488486540) (lf 1004399483054063624) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843385361) (lf 11409817642) (lf 62127843385361) (lf 62127843385361)) (lf 13503521126143666995278)) (node (node (lf 26939175837705) (lf 8855446040869469945872) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711688375) (lf 1540191) (lf 16711688375) (lf 16711688375)) (node (lf 15101272265) (lf 93469628776486) (lf 15101272265) (lf 15101272265)) (lf 1117027414004498644)) (node (node (lf 12550627467) (lf 112162668904506) (lf 12550627467) (lf 12550627467)) (node (lf 1144019321196298398) (lf 134149546344456) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 876647) (lf 129754184122416) (lf 876647) (lf 876647)) (lf 1139548161054572732)) (node (node (lf 128104447402149) (lf 9298113863140357341214) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258696) (lf 129751902421006) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 136905372803301) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3326257) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 102265856147496) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 801728704534691860) (lf 13893214411) (lf 13893214411)) (lf 128108474212521)) (node (node (lf 900812294115631236) (lf 3244397) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 26941055115281) (lf 950340894631034892) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 1044931881311469616) (lf 1745107) (lf 1745107)) (lf 140203907735759)) (node (node (lf 10035389090457605750796) (lf 100066161770526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16644571318) (lf 1062977069569114216) (lf 16644571318) (lf 16644571318)) (node (lf 1007709) (lf 7010564480006927826982) (lf 1007709) (lf 1007709)) (lf 8523817079)) (node (node (lf 10551960982613777367054) (lf 136351925076026) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 9002677717688710758412) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 12617924658) (lf 1990885) (lf 1990885)) (lf 14093884496544902398014))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380184383498) (lf 8265042159511796252716) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 130305886871693) (lf 93468420816916) (lf 130305886871693) (lf 130305886871693)) (lf 15906726091)) (node (node (lf 42332338626571) (lf 3506553) (lf 42332338626571) (lf 42332338626571)) (node (lf 132503030833297) (lf 1062965520469164052) (lf 132503030833297) (lf 132503030833297)) (node (lf 8117540287063797563540) (lf 15839002732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129722695761)) (node (node (lf 792721505079378056) (lf 109962437656616) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015911211163) (lf 78074452492296) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 7010555475006696325162) (lf 2056415) (lf 2056415)) (lf 13872496543863466164312)) (node (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565910847266820) (lf 8560027917512914272268) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 1098982775300456510) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 9932767252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110016824868412175078228012)) (node (node (lf 7527046280383705464964) (lf 86871082516496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102266796662930) (lf 1004407181514620964) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777863) (lf 6567833613938326896676) (lf 1777863) (lf 1777863)) (lf 1990771)) (node (node (lf 14228299922) (lf 131952938975276) (lf 14228299922) (lf 14228299922)) (node (lf 138551351550124) (lf 8560027915313891016712) (lf 138551351550124) (lf 138551351550124)) (node (lf 15101305045) (lf 11409162282) (lf 15101305045) (lf 15101305045)) (lf 8389615723)) (node (node (lf 1324087979945549830) (lf 139651802185806) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13893181639) (lf 96766418878476) (lf 13893181639) (lf 13893181639)) (node (lf 6912794663) (lf 9003074065242245660740) (lf 6912794663) (lf 6912794663)) (lf 3457297))) (node (node (node (lf 2751602697) (lf 3440993) (lf 2751602697) (lf 2751602697)) (node (lf 130304007577765) (lf 8855392024062220468288) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 765703206855852070) (lf 62128917192783) (lf 62128917192783)) (lf 130307497500845)) (node (node (lf 927820697673220230) (lf 7822176171160722800656) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388647) (lf 1044957720908464176) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 12617809956) (lf 8120901717) (lf 8120901717)) (lf 112434676557187077582389332)) (node (node (lf 1261056275651919880) (lf 105565330604086) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691372703) (lf 97865662087176) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 107763951239216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065690716)) (node (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 846758103335731214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 134156257230956) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 1098966279941685268) (lf 13893197963) (lf 13893197963)) (lf 136904835670185)) (node (node (lf 2885804043) (lf 3244399) (lf 2885804043) (lf 2885804043)) (node (lf 62125695672337) (lf 1004393985764278284) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135043605) (lf 855781796473192498) (lf 64327135043605) (lf 64327135043605)) (lf 1144046262788374758)) (node (node (lf 97316511015053) (lf 112160789856286) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638576115755) (lf 1099008065611399276) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 855787294433984550) (lf 1007699) (lf 1007699)) (lf 8523800679)) (node (node (lf 88521357582479) (lf 112163071557696) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575601) (lf 765699906978791436) (lf 12953575601) (lf 12953575601)) (node (lf 133056612319460) (lf 104465550524466) (lf 133056612319460) (lf 133056612319460)) (lf 140204578824383))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 102266125508746) (lf 8265069181109560524844) (lf 102266125508746) (lf 102266125508746)) (node (lf 130306960629901) (lf 846774596413046804) (lf 130306960629901) (lf 130306960629901)) (lf 16040943787)) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607889) (lf 122606553661476) (lf 132504104607889) (lf 132504104607889)) (node (lf 778329) (lf 7010510435711887654948) (lf 778329) (lf 778329)) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 8707529810309797806088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 96768432144426) (lf 1728667) (lf 1728667)) (lf 1693419988264484952)) (node (node (lf 1008911880453079184) (lf 113263388508236) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 91268860657676) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 134153036005456) (lf 16443613413) (lf 16443613413)) (lf 3227913))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292645) (lf 131955220676686) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532684431) (lf 129752305074196) (lf 131405532684431) (lf 131405532684431)) (lf 132507057873069)) (node (node (lf 1171471) (lf 100065222246416) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322962) (lf 14161313828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2023635) (lf 8560081973902582349860) (lf 2023635) (lf 2023635)) (lf 16577880243)) (node (node (lf 1237015) (lf 1523770) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 6567788562548890320904) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353237) (lf 130853293113386) (lf 16980353237) (lf 16980353237)) (lf 16980599027)) (node (node (lf 100616656707719) (lf 138552693194836) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 1044938477039058956) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1071984262045827152) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 9150666041026793046100) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 792727003643379754) (lf 62127843418185) (lf 62127843418185)) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 7527172381168909221904) (lf 1187857) (lf 1187857)) (node (lf 12819292311) (lf 1044957721042681906) (lf 12819292311) (lf 12819292311)) (node (lf 794713) (lf 11006509092) (lf 794713) (lf 794713)) (lf 139104933028069)) (node (node (lf 2080595987) (lf 116560447045686) (lf 2080595987) (lf 2080595987)) (node (lf 140200551866551) (lf 107761266884616) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958095064) (lf 11811815472) (lf 123709958095064) (lf 123709958095064)) (lf 139105067180221)) (node (node (lf 26940786647049) (lf 105563719991326) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906181) (lf 10738581518) (lf 128107668906181) (lf 128107668906181)) (lf 108807751488355205353373736) (lf 3227943)))) (node (node (node (node (lf 80273610948740) (lf 3506487) (lf 80273610948740) (lf 80273610948740)) (node (lf 11879653513) (lf 7822320299542938452008) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 846766899831537684) (lf 44535388872717) (lf 44535388872717)) (lf 9150634525732254580904)) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 950367282910494732) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974708232082422267924) (lf 1540256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1144045712696983758)) (node (node (lf 88520417976457) (lf 131951999451166) (lf 88520417976457) (lf 88520417976457)) (node (lf 105016045559979) (lf 16376291444) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007643) (lf 107763280150566) (lf 1007643) (lf 1007643)) (lf 16712130791)) (node (node (lf 8191075032088930599054) (lf 131954281152576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559201) (lf 1044923083876270092) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 127555295051826) (lf 7047258181) (lf 7047258181)) (lf 1148555359906676926))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 128655344099466) (lf 105565599039546) (lf 128655344099466) (lf 128655344099466)) (node (lf 1062970472097464460) (lf 12617678868) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129722662989)) (node (node (lf 9887797121270329483268) (lf 3506557) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080969475564863632) (lf 122608298491966) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 680007) (lf 6494019616045590200356) (lf 680007) (lf 680007)) (lf 132507192074417)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 765699906710355976) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956932425629850) (lf 882808892466692138) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16712130793)) (node (node (lf 10773348923201055662084) (lf 136353133035596) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1026937276964864197) (lf 7231889365801174908940) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547813) (lf 15973449838) (lf 16443547813) (lf 16443547813)) (lf 3195149))) (node (node (node (lf 13355786375) (lf 3539285) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059301) (lf 139654083887216) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978770998018190) (lf 765702107344224292) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104396091621)) (node (node (lf 87420906365067) (lf 112159850332176) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852040213) (lf 1062965521677123622) (lf 7852040213) (lf 7852040213)) (node (lf 1826967) (lf 846774597486788644) (lf 1826967) (lf 1826967)) (lf 66528306159701)) (node (node (lf 10671546515) (lf 1687630) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 93467615510536) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 8707664940288851722288) (lf 778319) (lf 778319)) (lf 17114816747)) (node (node (lf 100066833784966) (lf 138553498501216) (lf 100066833784966) (lf 100066833784966)) (node (lf 40136939708425) (lf 8781532961585907662860) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 15972810832) (lf 16577781927) (lf 16577781927)) (lf 3408159))) (node (node (node (lf 110510650499205) (lf 3342691) (lf 110510650499205) (lf 110510650499205)) (node (lf 6936768500368374268044) (lf 1004379691844468744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 1044928582776586282) (lf 62127843418129) (lf 62127843418129)) (lf 1957999)) (node (node (lf 26939175854089) (lf 9298077826646756917264) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841255) (lf 116011631607876) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 129753378816036) (lf 15101272277) (lf 15101272277)) (lf 9298276040563618513108)) (node (node (lf 10671579275) (lf 139650191573046) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689398) (lf 9003074032256896827400) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123709958062240) (lf 127555160834096) (lf 123709958062240) (lf 123709958062240)) (lf 139104127525053)) (node (node (lf 97318121824421) (lf 9150404802561591132190) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874296258756) (lf 12617629710) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 136904835915977) (lf 3195179)))) (node (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 105564659515436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947140) (lf 8707610881700160389140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742763)) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 97318390276241) (lf 1098994316951322636) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510330671253) (lf 13154648132) (lf 121510330671253) (lf 121510330671253)) (lf 62129856946225)) (node (node (lf 6493974569610265067656) (lf 1376296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103916399648923) (lf 7231754255613330292744) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 129753513033766) (lf 1810635) (lf 1810635)) (lf 17114783975)) (node (node (lf 8191210140077751713934) (lf 112163608428616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 6493992581253686394892) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 882809993186279486) (lf 7315693605) (lf 7315693605)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 139650460008506) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 8707745989688981749780) (lf 61028331806735) (lf 61028331806735)) (lf 68726792233005)) (node (node (lf 112709673787525) (lf 3441023) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959873587) (lf 1004393987374891044) (lf 3959873587) (lf 3959873587)) (node (lf 974871) (lf 8560054952304818077732) (lf 974871) (lf 974871)) (lf 1085498367919587504)) (node (node (lf 172037) (lf 109962706092076) (lf 172037) (lf 172037)) (node (lf 105565801365676) (lf 10738532360) (lf 105565801365676) (lf 105565801365676)) (node (lf 8389402717) (lf 12617859114) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528)) (node (node (lf 125355869667493) (lf 123159127523406) (lf 125355869667493) (lf 125355869667493)) (node (lf 1026937276964839556) (lf 846773496364531724) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274567) (lf 129755123646526) (lf 7047274567) (lf 7047274567)) (lf 3162383))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 9371954898024021098554) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523155985) (lf 882795697656070180) (lf 44535523155985) (lf 44535523155985)) (lf 139104396091565)) (node (node (lf 113810124972175) (lf 136349106503696) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 14966669354) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 855787294299766820) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528306045013)) (node (node (lf 12282159239) (lf 2031736) (lf 12282159239) (lf 12282159239)) (node (lf 11732696719070832541726) (lf 9002803816279254106120) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1827023) (lf 1062952877964492848) (lf 1827023) (lf 1827023)) (lf 9372081034555501134010)) (node (node (lf 126456052375686) (lf 139654083887216) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 9003074034455920082956) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 129757942218856) (lf 66528037642313) (lf 66528037642313)) (lf 3522847))) (node (node (node (lf 900799099506311300) (lf 3309929) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1044951121154342920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 103365905481776) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735787)) (node (node (lf 44531361882121) (lf 9150666003643397701648) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711606441) (lf 1827004) (lf 16711606441) (lf 16711606441)) (node (lf 16711950553) (lf 792724799251415078) (lf 16711950553) (lf 16711950553)) (lf 1135041812513980628)) (node (node (lf 837756402512576650) (lf 113262180548666) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 78074720927756) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 130853695766576) (lf 942187) (lf 942187)) (lf 1139548160517701820)) (node (node (lf 11879653543) (lf 9371954882630858309662) (lf 11879653543) (lf 11879653543)) (node (lf 1044953874296242312) (lf 130851414065166) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132506789388489) (lf 3178801))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375413) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104447402121) (lf 105564391079976) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 103364831641620) (lf 15772262603) (lf 15772262603)) (lf 136905372803273)) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 122606285062156) (lf 62125695672361) (lf 62125695672361)) (node (lf 1990867) (lf 1062946279820984368) (lf 1990867) (lf 1990867)) (lf 140203773485263)) (node (node (lf 10035389090457605750792) (lf 102265185058846) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16644489384) (lf 1099005866588143720) (lf 16644489384) (lf 16644489384)) (node (lf 761883) (lf 8560090982201348735014) (lf 761883) (lf 761883)) (lf 8121147495)) (node (node (lf 86441664369572064459407374) (lf 138550948364346) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 21475369008) (lf 81373255860236) (lf 21475369008) (lf 21475369008)) (node (lf 1925351) (lf 8560145031993947045938) (lf 1925351) (lf 1925351)) (lf 14093884496544365527102))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965346314) (lf 7600977387255553949740) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 130306960629957) (lf 846773496901402644) (lf 130306960629957) (lf 130306960629957)) (lf 15906726059)) (node (node (lf 42334217707533) (lf 3539321) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751733905) (lf 14161182740) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002018649834406036) (lf 15973220462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129722695729)) (node (node (lf 792721505079361672) (lf 112161460944936) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 138001528610987) (lf 6051198663690790535176) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 7231916403891613597738) (lf 1826971) (lf 1826971)) (lf 1693419988264583272)) (node (node (lf 105563922088080) (lf 136352864600136) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953940565911115702276) (lf 8707601870102859120652) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 12752224318) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3440975) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 131955086458956) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 8707908119275567382548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 110016824881924623227781164)) (node (node (lf 918828891648401546) (lf 92368640737296) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133053390700723) (lf 1044951123033391140) (lf 133053390700723) (lf 133053390700723)) (node (lf 2023641) (lf 846773497975144484) (lf 2023641) (lf 2023641)) (lf 16577896691)) (node (node (lf 116558232961156) (lf 136350985551916) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 9002749773083725561864) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 127554758180906) (lf 15101305037) (lf 15101305037)) (lf 8389615675)) (node (node (lf 1324114369164148775) (lf 123159530176596) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 15503794375) (lf 7010564465713276665868) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 129755526299716) (lf 16040927463) (lf 16040927463)) (lf 3490065))) (node (node (node (lf 4899086345) (lf 3473761) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511117) (lf 8855446067257749012544) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412305) (lf 792724804620124198) (lf 53331750412305) (lf 53331750412305)) (lf 139104127393965)) (node (node (lf 927828394321764490) (lf 7600833256674315042832) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282388631) (lf 14161412144) (lf 12282388631) (lf 12282388631)) (node (lf 729173) (lf 104464611000356) (lf 729173) (lf 729173)) (lf 139104933028083)) (node (node (lf 153937533648904) (lf 109963377180726) (lf 153937533648904) (lf 153937533648904)) (node (lf 140200686117047) (lf 855787292420718600) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 1044931877553176624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436585663037532)) (node (node (lf 26940786663433) (lf 8264898036627138740254) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 81373390077966) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 134156391448686) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 138549740404776) (lf 11342749833) (lf 11342749833)) (node (lf 1053955576194228362) (lf 10738630676) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9150666052579048063176)) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 950357387305697292) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 11946688562) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1080995317913796814)) (node (node (lf 88520417992841) (lf 113260301500446) (lf 88520417992841) (lf 88520417992841)) (node (lf 11585104751532957909018) (lf 15839420524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 679963) (lf 12617826342) (lf 679963) (lf 679963)) (lf 8523800631)) (node (node (lf 105014166282391) (lf 113262583201856) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575585) (lf 792721504743063564) (lf 12953575585) (lf 12953575585)) (node (lf 1876069) (lf 8707746006181656166450) (lf 1876069) (lf 1876069)) (lf 140204310388927))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 128655344107691) (lf 8855364991469339918380) (lf 128655344107691) (lf 128655344107691)) (node (lf 1062970472097464516) (lf 97866467393556) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16846250155)) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446778294416) (lf 122606956314666) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 729159) (lf 747687703466000420) (lf 729159) (lf 729159)) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 9002677715489687502856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 7010564482205951082538) (lf 2056395) (lf 2056395)) (lf 1693419988130267224)) (node (node (lf 123158188531856) (lf 116561923440716) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111478853765) (lf 6494019602851450667020) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1540176) (lf 15906676933) (lf 15906676933)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511147) (lf 136353669906516) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978770998051014) (lf 130851816718356) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104127639757)) (node (node (lf 43432789811215) (lf 102264245534736) (lf 43432789811215) (lf 43432789811215)) (node (lf 3422855189) (lf 14966620196) (lf 3422855189) (lf 3422855189)) (node (lf 1728663) (lf 8707655926492527198244) (lf 1728663) (lf 1728663)) (lf 16846315699)) (node (node (lf 253975) (lf 1572928) (lf 253975) (lf 253975)) (node (lf 35738356211743) (lf 8560036922513145774088) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 134151828045866) (lf 16980353229) (lf 16980353229)) (lf 16980599019)) (node (node (lf 127005875314855) (lf 139652204838996) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177416278150) (lf 1062952875548573708) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577847527) (lf 15570108496) (lf 16577847527) (lf 16577847527)) (lf 3490073))) (node (node (node (lf 92918464454791) (lf 3162467) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884133) (lf 9298239993616737894484) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388905489) (lf 801734202898137130) (lf 44535388905489) (lf 44535388905489)) (lf 9298240007368015970476)) (node (node (lf 9346855575561) (lf 7822320286348798918672) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 1062965522482430002) (lf 16577454263) (lf 16577454263)) (node (lf 8120901705) (lf 8781695104366632828964) (lf 8120901705) (lf 8120901705)) (lf 139104933028053)) (node (node (lf 2080595979) (lf 123157516910646) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866527) (lf 9127460872) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764448) (lf 8707908134668730171440) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527069)) (node (node (lf 57727649128485) (lf 123155906297886) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 846766899428884494) (lf 119310502109321) (lf 119310502109321)) (lf 136905372803303) (lf 3309863)))) (node (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 15637815465) (lf 9150593959243499175976) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 8707601874500905631764) (lf 51132727140365) (lf 51132727140365)) (lf 9150666052579047833768)) (node (node (lf 10403045515) (lf 3228021) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 1004410478438940684) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134704738771141) (lf 1098982773421408318) (lf 134704738771141) (lf 134704738771141)) (lf 1974385)) (node (node (lf 97316510998665) (lf 136350046027806) (lf 97316510998665) (lf 97316510998665)) (node (lf 105016045559963) (lf 16376389748) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608356753915930) (lf 1044926379995037734) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16712130743)) (node (node (lf 8191210140627843104918) (lf 136352327729216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 1062937482385784844) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258149) (lf 129754318340146) (lf 7047258149) (lf 7047258149)) (lf 1148553160883421374))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8560145015501272629268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727060930637)) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 1080969475564830864) (lf 129757338665068) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 778263) (lf 6567806592340562624548) (lf 778263) (lf 778263)) (lf 132507057856689)) (node (node (lf 7748434236364146507923) (lf 1409068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 792721504474628104) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810525) (lf 103365502173226) (lf 1810525) (lf 1810525)) (lf 16712114409)) (node (node (lf 95119098552453) (lf 138552156323916) (lf 95119098552453) (lf 95119098552453)) (node (lf 954875284611965060) (lf 8707628891700623392780) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15369543845) (lf 16376103028) (lf 15369543845) (lf 15369543845)) (lf 3244301))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 8264979114614571089974) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 792723705108496420) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057823949)) (node (node (lf 113809185431691) (lf 113259361976336) (lf 113809185431691) (lf 113809185431691)) (node (lf 169328146415636) (lf 14966636582) (lf 169328146415636) (lf 169328146415636)) (node (lf 2023623) (lf 7010564478907416199204) (lf 2023623) (lf 2023623)) (lf 8389566579)) (node (node (lf 12282159251) (lf 1736788) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 6567833598545164107784) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 97868346441776) (lf 1040479) (lf 1040479)) (lf 17114816699)) (node (node (lf 126456052383911) (lf 139653010145376) (lf 126456052383911) (lf 126456052383911)) (node (lf 57729259986953) (lf 107761535320076) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 16375513168) (lf 15503777959) (lf 15503777959)) (lf 3440927))) (node (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486564) (lf 950349690455752712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 1062942981286101034) (lf 62128917192777) (lf 62128917192777)) (lf 69826572574827)) (node (node (lf 44531361898505) (lf 9150539902853831098384) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 1540179) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 130852890460196) (lf 14564368585) (lf 14564368585)) (lf 1135043461982863588)) (node (node (lf 12550660251) (lf 105565599039546) (lf 12550660251) (lf 12550660251)) (node (lf 1144019871287689374) (lf 129751499767816) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 843877) (lf 8781713125362212110384) (lf 843877) (lf 843877)) (lf 1139548161054703836)) (node (node (lf 11342766245) (lf 8264979101420431556638) (lf 11342766245) (lf 11342766245)) (node (lf 972888033719779464) (lf 107761669537806) (lf 972888033719779464) (lf 972888033719779464)) (lf 136904835915945) (lf 3244331)))) (node (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 91269397528596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449960491)) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833321) (lf 14161117196) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007206549) (lf 1310800) (lf 134705007206549) (lf 134705007206549)) (lf 62129856913489)) (node (node (lf 720655664502898824) (lf 100066832859176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393267) (lf 9002641686692668473352) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056413) (lf 134151559610406) (lf 2056413) (lf 2056413)) (lf 17114783927)) (node (node (lf 106113677910161) (lf 113263120072776) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412161093) (lf 846766899294666764) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1044939579771912254) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 131954281152576) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 9002893894868871446548) (lf 61028197523471) (lf 61028197523471)) (lf 110016824881924623630630956)) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619585683) (lf 1004399484933111844) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038938879508502) (lf 8707628904894762926116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507124990128)) (node (node (lf 696341) (lf 112161729380396) (lf 696341) (lf 696341)) (node (lf 138551351550138) (lf 6125057697579801018376) (lf 138551351550138) (lf 138551351550138)) (node (lf 6241820749) (lf 104465013653546) (lf 6241820749) (lf 6241820749)) (lf 2056315)) (node (node (lf 1026915284316102788) (lf 131955220676686) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630279) (lf 7010555458514021908492) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 134153170223166) (lf 7047274535) (lf 7047274535)) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 9298276008120105762874) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 1062939682751217700) (lf 53331750412361) (lf 53331750412361)) (lf 132507057627309)) (node (node (lf 113810124955787) (lf 138548129792016) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307680295) (lf 122608164405296) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1044938478649671716) (lf 1777753) (lf 1777753)) (lf 8121131093)) (node (node (lf 819742003734659206) (lf 2064508) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405495) (lf 96766150443016) (lf 106115691405495) (lf 106115691405495)) (node (lf 2089183) (lf 12617908272) (lf 2089183) (lf 2089183)) (lf 2072701)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 129751768203276) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 130857453863016) (lf 66528037642281) (lf 66528037642281)) (lf 3178789))) (node (node (node (lf 7379454313395251101828) (lf 3342697) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 1044957718224109576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 855780696961564720) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192090831)) (node (node (lf 44533509398541) (lf 9298275985030361579536) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711688361) (lf 1044957721847988286) (lf 16711688361) (lf 16711688361)) (node (lf 16711885001) (lf 8560081975002093977638) (lf 16711885001) (lf 16711885001)) (lf 1135043461982748884)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 6051198665889813790732) (lf 175926223028272) (lf 175926223028272)) (node (lf 1594336947366314084) (lf 134152230699056) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 9335178535360133824700)) (node (node (lf 97318121824393) (lf 9298275992726942973982) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 738678309751390228) (lf 1663051) (lf 1663051)) (lf 132506789388457) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p30426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15841b28f7782b6065a79fc56910c222e43e988b71e7d15c62ad85709eeb05d406a81949e87139c2418f42902f20b440b4f739bee3dc61c0885190d221ac41447cb8906139c0a7813f02c61f243e588b911621f4c42881830a0e124a7a3c5391e8d3dbe4308f6d917222da7b5c6070d853da63a88f678a9e196c3be4f658aae1c3c1a887849e8f04fc7a34f638aae1c3c1ad87849ec30dac0ad8dfc9ebf181c3604f5d89da15a22b8c4f90a8a15c27adc7851eb322dc45c8f5790420e027aac1710e8e15640a982bd06aa0c3c40d88b10faa060a7a9c70f06a23d1279cc55b1e713d461e283fa9e9f38a43b14f4d916222ba7a5c559069605c40c14f4990a621ac45a87629e8f120c27084931c5a37da7a2c5570e823c8c3c288af116222ea7a1c49302c63d0642888b10f953cfe0c184bd0f093cf63ab87131e77157c1b187929e7313f47974f378b8e1e4279ac7630ad238a671488ae9e671c4c2af85ef0b1a1d5433e87909e631b9c376858c8fb721ac3ed4f2f8a9215c2796c7291e5721a443588a49e530e04793c7d31e4b22e44104f238e821d8a339c55b0ce53c860ba81969e3f00a40da4f1d8a960ea42524f1b89e6059a78cc0931cad1fa603687e911521ea22eac5d70baa137278bc62d0d193c563ab8f138e3e1e4a75bc5d71d6d3ad675a82f31dc713742eb8ee29d6b075c18187151d693c462c5813505953c3e2c38f0d80a60762785c03301913c2645287cf90d61f3a783c5b309421bfa782c5a50c213c0e2d2866c9e0304340604ea584e63a9277fc6270126097c1194efd8ee216b43384efb8ba61a32065c09d0a69031e063800b01953be627f84dc9def189c1174ef58d6e16942e682010c213bce2d986f69de3188413e4eef8c3e3b9a776c5cd04023a5a775c0e300ae1372720c4c5098e3902774c5c70d193b9e04682229dcb15142534ee380be0762770c09904613b7e20d83a69d4b00cc0648ea50689108e29a8ded0846032276ece710fbd3b6e36582c8906b217c41a4ed99d261f7a76bc425085a14d276ac39304d23b4e3b883449da304c4767c03302813b361288ecb812608b2322c61d0c893b262e4858c9d8f0e3415b4ec587920052761c08b01653b0624683a49d7f022407880aa9d7b13dc26e4ebb9c76184a75cc6b10c253ade02f81da9d6b175c26e4e31807638c243dc89910f53ace310866a9d6305ec0bc80148f6b22ac3da4eaf8fee1e7c7284ead8b161a323cdc79b000d3aae2dd86a10bc93aa631785349d4f22644424ea58eea1db46f642999d120a62751c42b07793a862cf848d074d3a7e21384210a691f460b387a78f4e1f423c0c52f08691de63bc851f0f013a7602f84dc9d37171c30848899112220a74cc03504da06ea3f9c7f3115220ba74bc05903b13a563da888991561ffa3d2c7a511113a4e45487e89cab022c20d8e5504493a4601e85b703811fb62cc802308360e9c37186448f3f1e7c3f648758afe1e9443a4e8f80b611342e883ce9d1b19a4745c6230c4a14d2744c7e911521ff2743c5b50d96070c00682c89d0b1b2c37b4e83811608ec1104e818fd61fd645587f4887307d474081bf0b02160c21c4e818012002c0ec8e7f8b0e08c273ec627046139ee73887b29cf300f42db83b89cef00f473ac5b7077539ce27c84a89ce322a43f9443983b2003c1184433887214742194e6f8c8a39b60598e6b910e1ee642f87b89cd31edc733c8991065399636582ca9cc700f42db81be9cc322143f1c8990fc5397e318809f0465397609886cb06360b2a72dc5b50d960b2c00681c290e31e7c438857e9cb3026472bc62d0461395632087f311522202729c2c5058e00342c281c28ce7151427a856e8cdf19bc2c186729ca301240e44e4f91721f4a074c5af0eed039e073800f01d123fe36586fa91ef23dc37188fe9c9339246f04e4d808a392e2df81c89c93379434c8de69c8f1634341866c9c8b174c31086949c87227c45088249c83156c3c8852f089d20fe44a883e9c7f156c27d856e8c3300242d983ba8c2f18642c08616968f156c24284f509b92d160f481e116892cbe2ad84fd0ae12c9e5938b2f059e2d1a593c2d305a22c9a711c55b1c45387e2ae8e1e9c7b024c12880c09c770fb41f384dc9c7318b43474e37866238d63ad87590b1938ce702819d07fb05d400a43f987fa13141fc4e31894216cc1de4e2f8c5618a429a4e2d90c617b645888508bd717b42bb85ea9c5705d40504e299162218a640cc5d04123202713cb8904122e3a70ec4fb0ab6387428e856c896f12f425b87849c4b15741e28e23880a1142710c55b1c3f0f1422a4e1d878a156c2284e1b8eae1e5270cc55b0a8e15b270bc7510efd3856202842e9c271d5c36782ca8d2718b411a46918d26161c3484e1182ce383e3e988b90f9138363c287db10d62302705c6310a693826190809d04650cae41888ab10950ca619585330651381e2dd861f0cf538160aa81730339380e2d3860e9c03193c330858c9bff1944331858c9bfb05dc0cb4dfb857a0b826fcc151027e059216cc2bd05b114062798728895b120c2568501092537de2a984e10a7215a26fac19702e605026f9c153030537c62a9847d09da15aa6f7c4ed0ac937b604880950a6937ae2c18ba38072070a5a1c13105912c765a1802100362c725a1cba3002e2d0a6f4c0330185) (ReplayFast.packedGroup 6 0x217e45588828f8b22543e244bf914212fa421c8a1113d202e450880a8a2f22c428b481f9162210a404c8b11011206645c88188f47207c3d1485d903e223a42dc81f10fd20de40f88368787217c1e147c190be1f023d7c85f0f5d15fe454857e90b322a444547bd91521ef22bfc86f0afd20ee439857e8a2f217428b44bf90b212fa41cc85b097d0f0e41c83c28f4720ec1e140078f46001a3cec79d000d420e38290058e9205c480245658aa61592840c153030715640c1507f89da159e2a98566a0fb1b2c09982e705913e4627b854b1f211e262ab8788a0f71c24280500b8a9a402a79bc55f1e6d3c862b08f20a0f306947f14ea1804e3a8283bc5b511fd386e2af8e1a8da3121c3684137891204da2b7c55b0add12ae24284aa894b121425244a9890a12a2228c55d08a115d62ad857488a71574229444f8aba113a22ac55d08a9115e2ae84568f33157c3cc47918abe1e423cac55f0f29066e2b0819a832b15840ca4dfd8ac237f20cbc561032d06662b081988f27157c3c947978abe1e5a800c36b200141d63a59008a0e70d9c7f54f9b8e323e6a21cc24d087141c627d8e189c0b1584702419d8ac20672837c3c709b941b60c08513088541ae0088146a0d305446f7c4ed0aa6059c7d98deea0cf13b43e88df6a0cb101421a47d18fa221b27d0c14f1f41418e27f90618c0e1cf282fcfd70e514176015807aa0171214379900a9e6f1c7479b505b8de61bac7be50598e963c4a815c13f205540a63248fd49eeb15741e284dc9d4f15847ba48339d4e20ca7aec853116921a62d586128f9b154c7ae886910ca21ac45088a50f9a40a282bc0d501b20052814c4f300d6178c81445698aa615a282ac7090e51414e3a38f34a0a322bc3b14ff3829e3fca827c4f300d6178c826c1671e121cb2825c6db1e961d8a816c5592059412609c8f92a08f1d3c3a6858c907b228441e50459f66058280bd01702cd40fe32a903ea0871f34450882507013d9e3a58f66a08315242b645738a9215ca814d02902cd40fe324858ca07b15247e94a2988b228a27b3c33d1ecd3f962ab87491fc940ee396889b116f22e42ab88b70f093cbe2ad8f2ea0733cac39650378e92155c1ab870f0f093cfe79f84b3096238322b9c55b034215ca81ac55f0d0a1e443ca871f06e53e5e2b083c51f2d40ce384872c9e2715841b88f12a063158434280dd0f22135c22a502f817a0052248c4830921128e2518f91075a19b2816c14f030540ae36f8f42a05312f439650278c423f52253c4f9094d1e86003885f0f413ede2ac8fb6a04b053c0b1502380ca059a6f9c55906b637ca7f3c55f1fcd404e39686792026228a429c86b10a540862a4901f89fa15b62ad856c908b22e4422501d9c5e171c3454169805603020b0c1690966058280dc73d1f363cca80cc163202f3ec441244a7890a129a7c8c4851f213c762428f1ca02b20ac1c350138d5e224e44a8892a023153c32d87769a2314d43bb8fbb0cb6103a682c7150bde1cf2656cd051a220b44656500f89ba1cf430383cea01b153c3bb500b875a128a804c55f0e261e4a253c6ef094d3fce3a3870520093ca62ac8f289e971ca4457cff3115d3c9e1a5814f07023c9c7a550079e9a208a802c3591c1b155c7064ff589e63fd2801cfe10e513d6e2ab8f5a9fff1d047ff50018ac2056c0bb819c9fff1b6c79a4ffd8bba0f927fdc4050a693fe6375858c9fef13ac6fb86df1e593f262a9853d0e823f227fac1631e121ca278ac35f0ab63c527f9c8b111393fc60a78f429fdf1d1c7f6c6db0ec53ef67de87249c1b38340c14feb8e3e3f462af8fd09fd3147c290832c9ec315847b04fe786da3c527f2c705069a3d6a792cf2507053dde29085191eed3f8e2ad85729fc317b444e4fdf8dbe1ca27eec1711fb93cd62a984eb0a7a3cd27eec2e110270c3c409881b9162206a7edc483073e123a408c8b910213f6644e87289faf3db444d48579172215c25f4fd58e321c742c64f638a2a3d8a7e9c55b09f615b2415c82d1055212644a88489fa31d2c3c94fcf80ce059a7e6c6db0e513f2e3848dfa9f931e147b785689f8f0d241c04fc58ac20dbc6fe4fc389de1774396456589d211dc2b24fc1890e14d27dfc5cd0c253ef625c83e48bf717ec7dd858c9f4f0cdc7d34fbb8c921d3c3bb4fb98b5606f27bfc56106c237f2253c54d094d1f4e4108829117221ac3e988691efe060a772c4851dc93ede7ae814f10da060c3eec82d0fb93ed6299877a9f6721947d8c8a10f993ebe3718f429f5b1c54388858c9e533ca40c14fab916222bc3b24fa98e823d627d3c7510ef53e964108829117221ac3e988690306141c2b44f5986a23d647b24f259e4a22da44bc899112d3e8e2af8369032e14cc3c94f7b9ef61f4a7d0c4ed0aa605c470781829f3f1d543a9858c9f3b00cc0a0801301913e6e24387530da13e662a9846b0acd39ce2428e729f2f03742284f95890a152c2534f93890a129a7c8c3a909453e3e20284309f1b169433543ff87fe10da7c5c48509453e2643588689f0f18843588f029f0b04c41624e0f9c1e058a042c3c909b9020e041800901093e0e3ab874b06813cce2fd8f329d73171c2d28eb89eff12cc2b446ed8e26157c37386ed0e963dfa7c0c7470ec5360615e8d809eff1e447bec67d0d02163279fc5571e7d3dee45c88609ef3)) (q (ReplayFast.packedGroup 6 0x45f609f917ca35f162c33651ad8fb62052829c6db20a546ae1aa8fcaa35314f47a54f498a823d0a249cf490925469e3aa8798a34b375c6c882d119d9468e3f187b6a2eb45d416c51a18c160fe27a5c6db1e95467e32e827ea25f44bc8d0919f1a45468611c82451761467e11f8bbca25f331c8978cb8a33b08e41238d3aa33709046ae512f84762e7a835c00920d53fc601c89e98b6a070a427c84f13d20d64518484f86ae0d6c4f5472b8016004c0a343d58a723fc20b2c48307aa213c42a85ed10ae1e9c44e816507ae1caa85fc65d04ed383e0a78e0f205937be01d83bc895b019c6f743d5890612b424a83d502ca1f243d38857114e42fa1eac3d507ba44ba8ccc5050ad1465e29f84928b97172c2e484dca32b14e4249515d8b4e45728c9c23910e546466db8d8505a2339245bc70f116e159a8c7c5b104e2070a8c6c5610abe0dea8c5c15102c546260b18fb30ad1461e36f853f21ed46161cf84909ebb3d74791505f8db61d0482f8784a3071ca48c0cf2b0acd45fe27988431f621cb425e81629f5f002c11849f58a821b8c7d78f43029e27d28bec5411f5d45ee0468220a2f3097c73e51778a0e14147064817902e230a8bac853101945ce1ab8fcaa2e320543e781629e973d2c7f747f58fea1ffa8b7c34f02a622541c05153a2a60fd28b6c7a50c8145ae7388222a2d3196c70a51678cea1aea45bc8b710c13dee7bd9150829701940b04145829600340a251658db21ca27d7c1511f5d458e16086fca2c30a4c6af515f806a03028aec5a50ef1456e28e856c91ff16b447f5159827e058a8abc093046145567b18860a0bb014c82e515380620ef28a8c5390acd453e36c90b8a29b171c7cf514b89b606728a4cf9f0f2142061aa817110c2393c84051478c62027c1185145829e04fc0b18f430f92141c7278df29e7f05c41ac87491e7d450e01a81c28f471c1439446058bf218142c640078f46001a8a0c5ad0df544fe2d686210b1944f6795907aa27739a41d151398bbe1cba87ac17121e944de31b893ea26b01948345133906e1f9a344cd65091a30aa343c6890d0e1632898c5af07710f3e1e784dca127054c849512f8e4a44b641c88a4a25712fc45e51298db636da893c5890ded44962d983b4a2471f7445351219f1215a288fc6c90ded447604780c0a237210c3945119878a113a814c6552051445e38886d0a22b196c3615113806e0eda888c3c11ca9427629c84e108d60e7c84e510f80b20772886c74b22171c4c3c851078ac2135c2659106a2130b0436851078f32062c29a46038c0616327dec83d10863ef2882c5b70779440e4248866a203116c72a50ff86aa05c484050fd8cea1e6287dc6210cd943e61b88196a1ef400c24950f586b240b2879c037077143c626d819691530f0406788a921df20f41f250b58a8204fc371849287c742d41f150ed8a5e10da875c1cf0e421762874c03100f9439e30686030771424e0b89092a1cb013c03e50d18e0a4342871c36f21b9438603e90df8022050286ec7570f25436e3c98791068e19d40c284450fb321243ec408580ae021286cc13f1e85435e8238534a1ab058c869c4bd0e51434633c8782a19f085436150cd806200ac21950cb885e00dc1dd50c9806603027a0cf4102c1431e203858c9c033804203842ea18b14443c150c38a2a1e127b1ce4f1eda3d8c6f94ff58dbe04fc7fa48ab89ea22aa42fc61b0b22179c320885f10f143063828782a17f0f4c39250bd82ee067285dc013028122a63eb8847115142e685690b79e1241ea85ac4bb02cd42ce3a490b18e0a1e12824c6d32091112e717844b081d42be68290470ef542b60a88166a15700c41db4fbd8db217747de50a98b5a19aa853c2ab00f2182c093812507f200dc852c08f0191428e27e857482af05740ab50a18c661af2716ce2d091d427e3b685349edf3dbc2b4509d892217b443185669ffb0f047fe509b82aa005284cc7410f091ab631b86aca12f216c2f250958b660ee237fc405089d1be637f85850df13f662498f430bda12f47ec50938e920d5470650918e12139c24186d90a8241ec44d889d10ae17b41ea848ea11f165c0da508d8ace38b4249413782aa04da845c5d303b94226717868e8f431e8441d50878e3e1e4a842c3d710ad41b60878073111d40c604980c887c3210c1f09031073a1b4c2554ff39fe6059a82dc03d206b16dc0e14ff39f623fca818c5dd0e5d3fce432856a87c320f442185dd07c212e43964fa58d0a3c7e3a587909dbf416c3c84e5588021102726c03b0771391e20284509c673d042484df98b520ed26fac7e50f7202d25a2c8a10d8122e601680310949015602a84dc91630ec47c548ab8a8a15b20abc157002917ee2f785fa9153155483644a3890a128a450c6211c8d227e2cd8e54913340c481a48958aa63e923e9c5530fa5223e2b08e32911715846fa488382e23fca3e5c5590f9521fe2738df890e7168c78f486f8b363b7a435c1e7168920b60f58e4c8ad7154c2b5449589061252221c5550885124e2418492891f120c24747858aae1e120c3c559030d06062ac8180830b15640c247878aae1e1a3c1c5570f051e2e2ab878a888f155422344418aaa1102222c5550889203e416880e907321ac41c47c790d61f1a3cec8990f391eb644c87ac8f3722ac3cd4831915620c23f0c8ab0fc1) (ReplayFast.packedGroup 6 0x3a62a680e8969b341c0f881e51699341e68381e316c148960168080a437486c6724cd1a44a33445d88241173d33461218cd0a44b2f3c670823f1a75488e275847123053c163588f04a443062404b80e29b43356466e82471b41487e2d881bea11b1384846521d861a34f27bdc4e11ef5486e5e8823f1a79485e2da81bca4274574308509b919e029c4bd4cf3a0ea41cc42a4cd1849632e249cc035037521560b5830681d321547e884c70e961e5483a909b0efa03a48134855872a24e2074c54d0de603a47c5480f90aa203c16d4cc1998233cc11e8cd0a4230b446284a1b99a62ea41248cf4927324e450d4e09994a090c63d4dbd861a31ea49cc393242e24e49088fd1066e0cec266874b0f2a41cc2af816b0a9a34fc7048dbd12c5382672f862d1c1214d26decbd3061a34b466182d1048e353c3b88d4a9a7f153426391ef0386160c9094bd39a7e358411c823d0476339c6de84ad17a546068c0872ca43318b41175217a4220af419b894ca42715343a58fd50de6484c3bb4a1ba0ea41cc1834939866e0cec49c8a1a995707ac6554939867641cc90882bd127148564c282bd12e1336610581ba998b355c66d82471b2d32de65b8cc51aaa08e466c4cc5847a09046624cb79a6234841238cb6a427131c7c585af1fa9484619b907323be323a907c0dd0d1d48362d881bca21f174c887520ba34606d2904c3f504360fda903c4eb0ad148162a686550de61dda901c1391e3948063ca87970e3a3e7a8ffc53b0acd47f61b4883aa3f714ec23885669f3314ec7cc51f9811e030a8fbc093018547d6276847900ce15ac7d990aca3e700e425551f1871232528f7c039007a12928f6c1dd0e3a174c3cc517782a61c24275835b22ab45dc8aa85689dbf1df476f877aa093210c7d89048a3d713dc7a851e9915605aa824c4f3209241ea8f3c511088141268248162a3cb1b2c8f1c5ad0ded47667c591d91f2547861ca856ea3bf0b1c36786cd0f2547760bb81a8a3b73e4c7c5813123b300ec0a051d78a3e14841974fd78e523f5c3c151d5a08e447a8e9c5d503b9474670291cf033a223c29883cd08a1473e26c815908a247362068014a397115422984d90a62067278ec4f71e394726312840ea38f13dc1fd51c5846218b431386bea31f161c3075029806600dc252483b9f9620ea76fc74b20523b7a82bc5a5043920ee82b83fd9f96066c0cc815907f9142e7ea879680e701cc0378014895b00d48c74403811e03921e1c4790959011e28584010806215c41d80470785470e27685689e771d5c79d51c18bce46ae42d87e6a343067c1b0839aa14f470485351898a5e10ba7ecc177033123fe1e680db08a105ae47f816b09e6255c36f8539027e3f628b9c58b0df545c603c91a0980f322c60382cf18b142de81b881722e53f263848f4a91ff0bfc47f89ca98871c3c7e448ff82d60bfc62188fe9f9705cc0aa819691ff0bfc17c89710a7213840a8918882d705ac17f88ff13a5204e89983a2826f05cc09b47db82e21d1c409418786aa054c8d58171102a1f6c0c34f4386c20662606c1551efd301639488af0ecd23fe0b5814505fe0be485b8c05138e1b7c09f8c0d0ea20cdc4b7891302a20d840bb8f43065a14dc47f8fa6981b27546068f48980b271c09f84f3180a30340b187c9102225bc4eb9173130130360a8896e980b1b7c606813f180a0d1c1b489f313ee05448b88fca981b04fc37c8c0d072a30ca602c13f1fa225bc4c0871902a20af41638f43180a14dc1ca909aa16f05ac17c90b7138d23fe47f877ca16f25bc09f814f0dbe13cc85b8162a383197436151bb8a9e46b6333877ca237179c0368ff58f5e21f261cc1730a6930c6164832c93eb13cc86a487f8cba1df20b5c2f905fe051443f8395071e27d40d18c31187205ac3af86db0df2470c0a98ff51e92273a7fac35b1b7d30e64888905123613cc8df86df027e1c242ab8f4302ca14fc4859071121905ae2ac816b12da25d427286df027e46fc3828f4302ca14fc4b3907112d105ae6c5816b0da61b7c4e691c112fd05ae27981530e1215647fa8549187205ac09f91451e86059429f89ab20e226e20b5c54909e6362c38489cf12fe1d443be85ad0df61b2c196816b1be6446c3eb4d8ba35646b487f4c399f4e1dec3a682c71872273c4bf835b057a362a61cc13f228a30e41aa89889feb278c8a289cc98630be417f814510fe0e541c789f5034630c47fa8919139a25cc2ac84f3237e1b7c09f87091e86059429f89a920e226da7fac6db23863fd48dd8910a38725b48ddd1bf1e9304fc7a44ff582a61c247fa8956a2831d441964c318a92426a4fac1a3188627d42a4909b12e2278448b835b1861426e7e8874b0e321dec8a0877c93eb310c4e589f513bd310e09f89ca987f056484d487f85f20bfc0a291bb139625c443f86e3236e277a43fc9cb027e139c8dc91b1136a269c8cb88550f4e21fc7f18c430a921be41cf83df187d310e6218fe290270af41aa8813235547062a48fa69887152437c8c42a37f05440a78904a37b1c243828974a25b37e42b78fa3898e13247d150f1a25a1cb26fcc5210a3e0da48788c4986d21e4a61fcc3f1bf231228ddc957027e1b7c0a282ff236e1be460651b98a8e3f8a8dbc5491fc546d632e8778a36718dc3a38764a36313ec2ba5003a006123a8d5c1532355))) (q (q (ReplayFast.packedGroup 6 0x3ec496352ff879a115a97ec38f19294bee3829004a5f315741e28ebca5ef0e5465452f586c6386a7c0ce291f014bce0d98ce4a5e308e463152ef8c9a1632976c35921654356275856910ca210c7d890d49bdf16bc6f752eb878a4aba716c39f1c5a159a974c5b50ded469e2d69239234e19a2973c05303b94b960d98c62a2e7160c8b944a389ee128a971c53b23854b8681292df9f66470a802c14f20094b761c08f29104614547a68feca5b7461c25e902aa5b3002400580e28fb313ec7a844438802033c0c087d908853d5e1a98f57259f393c7b692cea5af0d4c79485151eb54b5616582f6a05714fc81552d38db64b4631b8760a59f0d4c8cbd0b10a2a40b2826c4f30e5936e6279904c9b0f17cc2ff8f9e9ac708cc2c181c29a83350422d899e9a9302dc05d80149a83116423589bc986f361c61b82d31b7134ae5f182d1179533066608d2b048e08e46a44d2b9af20904695480f901e465a693cd27049208ec6a04d279ac6090c69352cda41a06f42da8776a5971c148014b7f97062dfc1238b80a0270fec1fb85a907793f7e027802b00fd1cbe2728fde8c6b1c1480943a188da18d41d0841c8e4f1c9c258872ea00713bc29f839f0dbe400a7a2c70506a63d12964c71f0e320b228c3c4f3027e461a2b7c56f098a132422892438a6206528c2c53f2309426e0f492429277426c49d4f498dc63d228d9c54323654b1e2799022a17313cc85c513989e644e2225c51d08954ac631392b0a58b08ec91d52c3805a01ea846c5392119466e11c919aa06713cc8194f6589e642b2301c5b30c053c163a08f64961707fc5854e2b8b8e3c12206c40d1c5534e60498d3899b300bc66c52c1813208b287cc15b21f142d627390b4a57f094c77b486f804621ba56fc4f515bd44b60d1912ca01713dc80552bd8e920d3485851cd88aa114c1e691cca5771c7438c8f9f1efa1e5275ec4851d79110622f83c108814ae629a844b8136112a914c1770ac21d442a78534a44705dc0ca4dcd8e9248a2249c6e30925372e27a85451f1532c66e58d670d3a37325acc20b037d2d3e299877c967f14ec911486b967e2d644358cb103da2d3a95bc3590f0b1e140c1c4bd03050c961928534a56b3f5c13b4cff8ea21df25accb3f16b233340f18cfea547083495152b389f212927bdcf7b03054ac6129866c82bf057c26e4ff78e0a3fda957c0d7081a1142956d2390cd2188c3c846ad88ea1ab256fc5450949180e25083ba8bef17dc30147678b8e18a42c647618ec214143b34ad98a0a14547db4ac195be2b0456c52aba53a29e2751c0370b5e3a8a954c55d0ac24a9e004800b01d54a96116822f00164a928bcc09322f14906368858ca0bb01249204b0b822e417253dc05300f529e653c8a7a95af46ac2f24a8394022b5c57481e103ce07a45678a8325262c2a560c2391581487e01a921ea54b160c0df4aaf955a2ac411c8aaea54716ac950c035037d2ade5568ab7048e2ac256ecadd047e2a8294fc2eb06f14a762e681d695272a4c560824515bd4a6e1258b10a5331eb43fb529795d22a8411d8adca52b05c481652938b56084c01781bea51f081c947529180da492e3d787e495cb161c3364ac98476492a53fc0ef11950ae635b82b894f329e453f81ed159129e60f78a78957f174c0ed4a7b957e29ec0f88ae4a51f173402981da93db187411149eb93d627b2826c14f209929e60f98a78a51b174c0eb516b8c3e45aa945c67912a9016602c81d493e3186c32049eb8abe15844f88a3d06a627aa4f8c55f0ac20d2c1a689f0a51310f47034ad380a60752568c0530b9a076255ecad125122af40f78ad2a51307a40f08ac895a32afc57281e515a14a1e292851910fd424e3879092a50b468c0554a358f7202aa4f6c55f0ac228d44f6835914814a0e0229266a50307fc93fc05324fb174c0ec527b8ffe0a5a93cc3df0bcd49de2ae855f0d2149d63ef8e93038d49ce30f8222a4e31a84937c5bb0bcd49b60808296a4d701249335269940a28441ac89e4a4cf170c0e446538ca61632932c0491c9549862ae855f0c5a4982931c0990d2545462709150a4c3174c34a525f80da1eb4400525d8392496e2f3925990b61fc292bc5d31d2d495627f8080a4a7008c1d18e690159494600d81b4a49f017c02c8450a49b189c1298ee0a38316ec8e0524b8116491a8e0c5972382492601081b4a48f187c14b87f504452d2e2e98e57208e002c04e809f169614d2921c0492485491614b8e95015d490e2df9241852e3a240e4523f8aee15ec320523d80da20dc3d8523b8116088a8fcc02b021247e291cc6210cd148de27c854d0dde3e2a91ac6830796113a32bc54b080a195c919c3b1085d38ae06f8e2aa1af153c86b523187e216a401883baa45f16942d6873ca45b13a422f8566a3db01648f6522b82b60d940cf819aa453119433c84af0f0612c425c85672207440c22044af917e23044248f89088212bc2b34f719ee215a2913cbbd198e092c6ae4fd7845e08d4049827e877300c42d483f10771356e31385b104b219b269cc257006a0322683c259241933ce3828fd690cf224c4334b4b8a9a153c1de4b418b5e16cc3bc4b3f968207bc0f481f3167d2d065a081f103ca2d2a655ccf31abd2d066558b4099e733941228bd081d303a46794cdf9a72337c11c8d5a979b337c5e682451ab5) (ReplayFast.packedGroup 6 0x3db43c387890a2a060a25bc353104220a444a8f6d1f12466425b53b984f64c7c13a4b9f84922e7a8d6c75123592396472806714294ede2d686fc876327a41d881c28ecb1d043b253b58912121c164516f89da45ba816c7c91f62393c432902ca5ff101497f53b388fa44d2816d1c30a0e40b28aac4ed029e0d6c38791549f2b13e47ca48f589da23d2834c06b20d14dc60a78184a32f13b49b64ad995b2053c2758705232e4dc29d6c5fd27594ec62759024a75f201414b4fef8a7a3fba9d6c5f10b19028620480a0a75711f42b553a9998633d41218ba8a74f121c37d53a58cce1dfa9d1c7470a7a4db48bfce290ec93fee20284529fe715747fd447988f2019c7f943e189d6177478d847710ca45fc1f053a1906221e29cfc40522313f062c68e351f814e7638f83670f2d4e6e3058e62a733046436153978efa1dec32a86faa0570f2c22a43d5827e0f5245dc14f20550c4618888ba9ecf3f9c7b35395879613727cdcf9b1ef94e4e33c898e91331d2c44c4e0180f20a749bb46058a9e01e47c883a90dd60fe42fc8e010c094e4625f8864a5773e4c25584f71cf1435695d8792903714e409f86df21a90c4640d8310a6f716bc1de535d848231c20b1c163129d4b8e63181e118d54b3e01c81488c07053c794450d9e6e183c701877687af00ec301416382c64b8c4b0814f09de15643828353259e143444d87c90a1e14541eb872ca5c71c8c8c1937ca5bf092c643512b8dbe1f2a858c70912953c6e23b856a87af3c6c85883d72255448670790250a0e4b7a744c2971d12071287ec85d0fe142561a98380894b129484a8f92a14f448441444b5869612d2720c54f017e199c8324e0d807206ea286c14f09de156438292cf06a6383444d87c9205a14343968f1b1c821f5a805cb3d18c6078c6354a3785821632433c8670d5d058e0b1935d0a9238fc3918a3723063d5c4d54a37a6ba058c2a48e3f146d058e0b189588f331bac884468783ce4a0a0b1c95126f64df40b1896086db04fc4e74163a6ba13ac39190a721fa4b8c6fb856b12ae402c3a8895b12a6058c2328f9112962554375871f06da1a1c3cc50fd89d621947d8902521fa440609f8956a1fb13ac0a788651f62059c03190250272210c3a8854d09ee412478e8f930da61ca439387010972176c7a88861108a252c4a9895506da43f488050a786120aac3059115214d28de7938a36a71f1d2c808538d8aba101432b92351c6a14d49c5c8ff1d614e264cd8fe712c94e1e2d785ad1f154e1636d9054a1e313cc38490f0a707135c26393418c164d029aed35d129d23e61aa88f8a5c34b844525381917a210c39252e19f124de21d9c3b30861124e2a084929f6f0ea421848f98a7a3eda47ac53d25c123ce47c88f3073e23d21d8c3b1095545fe09c917ea2cb3c9c4c14fab89ca45921c1c29507050d3e1a781530a8618dc7d5537f934211644dd537d9e4e253245cc079024d0ebe1d788b9205247bc01f444388861a1428e851f089e135c3c8537b89d60d4c382814f259e2b649b8c86126e238329bcc4eb26d94dae2f18726a6bb4dac9bc936b26ba25829bccf5713c54dde05f8126a6eb083c74c53739d6214d29b8c5070ad14dae9b5936f86fa4d929b6c53d0ad1440e1e0845f2205405629e9014a6d70df49b4c72323073f9c182501589d6460a453d015114d4d9e0a78f48a5bb1b6c1c088251086434c96e85071e51434e25990d2a65f0a549974ef3894a3bcc7c95365867e32529b1c5430eca144420e536199122cf40f68c62a6bf0a441c3535d8e0a0d4c3a08f5aa6b71c8483753598b5e0ed29abc74b06e61e4a9aacd8d18760b3c67353538f3e1eda9a8c631081d4d3e14a8386a65f20941c34ee589ea3b928a9c4fb078a0fda720c3d7097d1f661e284fb22a61f6251ec7b50f551f5641283848a2f13cc3828353265d12d61a98a3c88871a14720856c8303156420080cf08ba110c0c084b50a2e1f526e5c39d0da6372a9a6c60b0d79124e09f8492a69708e4672460f8b4a183a9a4c82d008a1fa29a3c283070d3eae1c08f29104614547d540db81b600520b1c34f029e058c1c051979c9e3db48cb41638e1213cc41088251022210c7d882e120f60b4c0b153458e9621fa06dc157039a01bc06d9343879a01829a0c07907f54cfe32c85b504f14cf601a9302a24f16048934a6f8db61b7c537531d8b024c7287bc4e521ed4cee0479339809e038a99bcacf15520b3c5795105807a441299ac705230d4cce5a083b4a0771c143a4835920754cc601c81c0a65f1ca444d8e4f1eda430c8164db980ca36e2996c039260d4cae09882caa6531c8438d8dfea64f07540eb805d0ba90a3631d828d014e2f0a992c15709b94c8e04f8234a35f0f2475e4a5d8b0a46ba52cc6270465295e52b835906aa296252bca5d06b6295a891d07b224643fa990d3210b5e14d43ad8668a64316bc3128668a63f16c40e0531d8b0e19a2827c705029e413a98dc6c90eb94c662c1858b0ded4c5e98591e2a62b013c03d508786ce421a950c5b504c64a82062c25101891bd698586f4a627329c64486a119414c4638f8796a61f130c29a530d8b5a16bc255530b8b0a162c334530988b647fa983c5b10385031604980c4a60b08a419750db88ba436a981c5b5038128e652983591471417e382905e8deb16b437a53018fae)) (q (ReplayFast.packedGroup 6 0x521447680fd193d521611b8039041206ea476d47f046e23b470453ff9926090c63848ed84121c8c73184a909ee4ffc64e8ca1193e0f7420a88eca9071b6c46f5481a9022e3411c8b88a903091411d8c54a8ff51dca3ecb99191208ec63d547b8b1619c2a3cc48d11d6029c4d746fd974627a437e93c9092e47baa3bc237018d51d6a3a8249048631b2a3acc770476321aa39cb8f172e08f45c6547180ce11ec2ee8385104a20f47d883e587ca5022a37ce63095151b60d08f60a0930544824546b869605c4707418386a6060a8adc4fb22b64462a34c5a3074a44ce8998872a3e700f48f95467867621faa32cc3f09b93dbe7b79150a0371c4c80d513da27a481aa2bc54f28ad518e2a68485094e1bbc91b877700763a7c8985461834a2cbaa2fc73d0bee0c02a2ec4fd034615d2a2dc71321c551662a68534a8af199ca184e0f827e383a3eacfb10fa938460a78e108f8f1f1c41454558b521cf2a29c5810b8e1bf439e545189fe3dd2a27c4ff07f551362da9330a35316548d4544b82ee1d5c1b7832ea81f170c30f940ea8933a4c7388e510af63b9aa23c4d1098a136426585cb04320fac3095445842e184aa21c1c924b217925bccb791bbe0f746e454418cba50c2a1fc5a50cd143de2a583a9085d4116235915094bf41142b446358dbe43da065ce5f0c4e032c119446988d218d252dca5b14bd50f630e808b016627fe73d822293f7121c165409b813603924fcc9fb13fe1b8c4fc49fb8db61b7c4fd4cb59cd202ca538c3dd24a529b65368c5694df090c65a4a6d98da08fc5c748f791ee1b7c4754a3194de29c43718a6c861b0c3416f8a30a33b1c143974db98bbe36e277cc5db0e7917262e485cb1c760eec27c86168c23184c30887171df1466e08c810d03293386670919d2336348a670ccc719c208f465c538181ba48aa708c06509ce384494a52ed8e0a4e04976543b841a3ee2a1cd24d0ef150de1b180e8a60b3ac4982542184125082a1ac26119b14af6016821502224c5275aceb5264d47fe2ce824b24913d0e0d18f429cab21147b68e5509721e0a861c02d029138a671491fe9edf111443047d389d63dbc95e44b7904212dc3e98f6d0962430aa19c7051eb550c63a883390ef93d0609f8f409d5f3abc77347978e261e5aa17d30d09563e4c21584f721e523be2e68e9691cb2394035806511dd50b62d483baa8571874773542988260f6c1d154278c2e169c83e86cb0c22172c27b86faa84b08dc33654238d3610f423f41db89920bc40ed4eb585e23ad2a10c2610379507e0458d838c3a0892671c65f0865076e75b81db00ba137266ac5c303c2417215cc269057131a6007800b00fd30ce12c9292985b316463e81e118d130566168c1519c60b4c66a4c2d9b0630b41688c329b070b541678d82a83b003c005807aa837307c0f08c2aa8331a6c4f8541785e64a3aa0ac3f30105492e00e924b00d9504e06987c10ff150463f887fb281f07240028222a81b14cc0ce540b834246c28a4c6851faa4522a04c4f11f9d501e1b480e89fbf013c201417382e606527a0cf411fbd501609f8f41216936f664c8dbd191d500e1c48304a803090432253ff8d6e185a9fec1e303da340a9fdcc0f059e323a9fccce5186a0b3c6c253f796d20f746d447318b4e1cc437b53f58022004c07248f18d560f7c47853ef80164fba9f9c12f02f94fc629c853b135d4fbe04c93b8a7db0cec3bc53eb8e121802925d24b10e546062759180a02b1b6c3849014a5574aac99353e98db640529f3c36f02ee437470d84db1cb206729f2c2211d02071a9f1d31f04f606ea392c4eb0bba159479587249b770b7c6474d139ac2344c0f481e703c236ec5b58ce727c300bc9efc5ab03814f7624484850291427e3ba909ea7b74f6c6ba869f1ad94f6e35186a11b9d481636582c69ff315349028ff90eed4f66021801701de01b29ebc5910b7e0f7c35285e6a7ab165441693d38746452e41887ea98bb085403d479b8b4620c43cd4b9f813208d203ec04f00fa002c07244bb98ba2e7a259d2b922950f9625984bb07c90ebe27b83aea7a318bc11953cfa76a2bc29e6c4eb0ad511164228f6d08894f2e2278453079a038a9e4c6fd25661bda913c1ef2491318604480ae98bb31749138245179d3176125824717792e7e6708b9f244d2ffe6308bff091a31721e7c5d5079d4f1e317822ea78b15343a58776a18b04bc0a04447890a121c37e416386fa058a222c447088a12e4862456f81ba15bc0d0851d0a4211449e1c4d903294f063ab87908f3704fc1d240a58fd61fbc418879b0f5e0e8c052806ca6470034005831b04aa08cc2c582caa4c3005c2c8841b23530f741d1519584b24c1a8c2c54d0dde3e9a782c3511e4a3c12884c6271dc1180627591a88beb18042fa8f9e91631bc427c88b090ab2154182456f834215ba225c53108953da619b8f6889c313848ca500f8e3644227efc4e3230918c60848fde8a1318c499140478a12011a682cd05201d059627881649f7b138c7de509182a242425a5d2611695473e0aa91cea29f13948a7514589ce45127c0c53d1f024db29dfc6cb0df945fe29e917ea77b1bbc3bc52b782e23db47278749256d296e3718a5aa7770d4c33c8182a70717d41e383f4a33313fc303873d27060c0244ac3c10e1e37cc28788568f131f2485641839c9e) (ReplayFast.packedGroup 6 0x338a65dc3711e26056ca064bb38e1e0d5c6fd4ba19766332465d823b174152be07d8ac8a95b14cc3bb4181829e0602a55ce7b13d952a61b89074a94b139c24953e184264f829aed35d18b132060cf8c809cc314ac29284dc8a33146428d85ca9a4b02f403a8126977f186c2ce863f1cc249425d9cbb3048a08fc6924bb3977e08e45d94b4f8a422d3aa51c7511fd21df2a50c261242d52762a68f8a9153053c4545497866e0cd433752ef8cb24bbaa45c5a70c21217642e87fa8f87186c3e1548984aa0c6c6b15487849a2d62a3cc20f260551ae31b8952a873008c05951f1a6061cf28f3c95112a60e7c4ab518180ca28260338a08a1330e3c8f85037a6da12c484c4c8589f23212621c4ed1885293623b845f14993f0e32f86be9eff177c2329180990305dc3a88f7f06c20cdc0cc832d065e32048d04f6f88ca19e47b7481786ae205a451c2ab0c121b0a40bc70f102e40da286c74b0a1920fe1e084610cf2479c86043e580ce177423d8fc31146229441f87cf07c9504e59882f901054b0e298842e902f205c6fd508582a21c2481990851ec937ee0a88dfaa4c3402c500525d827e1b7c0b2525b819a4002792cf250f0d3b6676c9250829300cc0a451a98342428a8bac13f204945a61b89310a29b47bc4f448a989e2019c45443cf9d3a0f3a61cc4891871382e7058332a27f081c56851358a9e45a2514c153145143863658b42a15f1b0c89f86c0a06b00b48705023811e37a27eec01d23513d06371813f22ea42d23eac1510faa502276fc7130f2e45343c94ec18e7621aa713cf750c253606175928c972b1c3c0a88b94992313b40a89022990b48dc377854d168242ba640d07d287131e6961802d21bd066e0cd819909b614cc62443fd80b2075400483fc98eb0e3c0744c7388e644d2637d20d242e1de2636d21723e606ea633c19f21f131961a48d809803139ca354beb80ce3d025cac74914530af47ee4a258a9a1d2c76f4a219442117c5144a21944a116c5104b938b4a1ac43354b8b86260b1a59cc6210d6619b2211c03708452c662d490f2844f023421e9413044d166658c8599048608f4a45823716723164648948918f92ce66318b391726389c7314b39a2863a642db8c80966f16ec2f388771d2620b2591c5bf03d649723e1c69b0b8610f4069867b10ba1f0a58cc599048608f4a458237192a2c646318b23171e529c6424b23841250ec74c8b94963332542cc8243047a522c11b8b2307ba0f6459c8b371d3206ec0178b18966f082459b4b3998ae2e245998393292e045c59c4b23992a1664121823d29162c8c5c58c571d322e3a5c5cb23192a16645f58243046e3a640dd9435037a002458c858103b22cd45c54be9822e031a59ac1eb16692c8e2cc948b164600745f48c01042a2cca600c20917d308f462b8b37841e2cda591c599047a522c59185bf18020824a458b230b7e07f46294b238b3208f4a458be9164630041048beba916318a5f4c1df17d2166411e948b1ca22fac600cc5703ee319a5f5c20918c52fa62cd87eb28f21fc2591c1df166a1664121823d291608dc5918beb04162e245f4802b022e44725f5c23718ae2e3c5f5802f29392c8e11b8b33166e2c6459180351e012cd62df83dd003a166c9ea882d0c76496a2ccd03518e6166c2cc948b18aa18cc11b94871802083c1048211166a51d46368c75294651cc63794a4980331e42cd83d1037606f40068039005e16142d58c01166a31d4013882f1d263192637c879180200d46374027804e3b0281ad48b18aa2e3601e823720691666a458c550b3208245c64c6f906252aa5c6c5992916315411b8b8d287631d25c6d48b18aa08dc70694a1166a522c62a82371cc631cc6008939171a49844178e930376003490b81bd18f21614632c2d318de0b2416e82e518ca072e02285bf03d6072a73ac54b23e51666a458c550c6608dca3a9473006a06ec11b948b18aa18cca3a9473006a31b44f48c790b32528459a8e75174616ac2db8c7518e652a4a55c01d07ba0e948d4848b082205260a480131e1539d611b948b18aa18cca3a9473006a528459a8c01294631cc73c8e7508520ec2a51c23729163154319947528e600d463689e918f21664a5194a9906a21f4a5254a78b56450aa52c1df03ee08446328c750b7e0f7435385e6a947006411b948b18aa18cca3a9473006a27a463c85991d820f741088c74a943522c62a949f841e526aa4ec1092239526e11b9499805e06eaa4bc215055d5256028807aa9270794a48c5bf24bb012492e4fbf84023efaa47c217291b1cdc1844f01811e3c02a45c24118f5521e11b92170b6a450ca43820928e9521e1049472a8f320c442d83a30c76179aa21c48d19394d769ae8c929e071adc7814f118b7e510a59dc215061112a678884a928fe08dca3c8cd91676090c59a5479895251fc11b85b1167a2d660178b58a7ff00c489844a989523c4663d823f18c5328e18e8f1098e31c4416442b98726085c15c44a989524ffca3f8c0b846e3822254cc71095251fca4294871816326e2da94209817090c6059105193651e46514c7198e251fc11b820907260aba704c209241912a625485b528fe08dc10481bc91db1dc498c8670895351fc11b88ed1c124ffc25488dd014e26d2254c4f9265a12a4a44c2091cc53826a3f8e09290f16c4a1048eda8fe)))) (q (q (q (ReplayFast.packedGroup 6 0xdf419f834b0ea60b1c1718da6889b25743a5875706fa0cfc686834b0e7e0e044118f4d1fda150c2a086db0ec2209442194ff25ba1d4c182830903be11341b88902889b1b6c39385911b4a368c37b92e90d32186c2dd85b319ba36741d3882f106a15fc43e87030bce13bc7e6434b86fa0d2c3a5875726c90d2e6328adf05fa0d1c632871f0696056c56f874b0eae0df419f8753089a23dc99582f7039e08140fb81fd215e464247bc44d068e31941a5815b0a66067456f837d0ea61d2c28f88f71de6131427a81af0226361c4fc90eb0d7a4c347cf49f98ea6147c7be930d0d8523de686874b0eae0df419f86f91b6e1b6c3718a4e889b0d2c1be874b0eae0cfc686834718ca28c46fd81a10e3e056c299819d15be14ac2af931113f2296c70988ab27ea1be42268db709ba36bc36d86e311ee13ec5354dfb82b614cc0ce8755035e044c06e93111abe36bc34786ab0b8e36c2518cc650696056c1a38533033a2b7c0ef871f0e961d5c1be833f0ea61d5428f931124c637ec0d780ed0226042c08780dd0d1e16040e791270b8e0bdc10e8e132656003451881c3257608dc2088b691abe34f461a8bd10032022c9224dfb8e961d5c1be833f0ea6147c4fc8a3109ea3bca518c6f9146236da52dc71f0e960bdc0fb88ab29a927e645581448697319456f837d03560bf4686874b0eae0cfc4fc84f50df20d2a4fcc37d0356147c2b6434b9b6e1b6c4fc834b14b52b7e3a5875706fa0cfc56f848b028a2d1e09f8c3495bf31941a3874b0eae0df419f87530eaa37ec709932b002600340998adf1c0a2d1c0d782350226042c9f193b91dcb44bc49b4b4786fa53f256fc71f068e0df43a987550eae06aca818ee515be2d1c2d9858d0ba24c426fdcc65068e1d2c3ab837d067e4dbc0d58dfb2a062b7c74893f8aa0725fc1a58910a6df14cc0ad936f033937ee1be81ab0a3e37ec0a254fd8a3e53f29b7c71f26dd31963a5875706fa0cfc3a982c72a020d1c632894aaa031d5c4a654ff8f1a369aa7ed01f0611367e6cf81aaa6df0bdc92b9310a0af16c482b521da43a36126cfceb509fa0c226acc7570e964dba686c74b12bd2d9e6868d5903c207a40f38cdd1b3e4f845b349fb891227ea865c40521964192a7dca1106b62792a7cc77121514ebe3d293ae9d2b3a5414b4ac7954a2c342468b0094fb2b1c0f781ed14f92b1e53b81f3158d53de29484850a3610d4882526583d24992a7ac1f71b010bd617a908aa9d753ac3ef54f38af6088a0e3c2dd038d53c60c881aaa9df170c0e354ed8fbe39c411054eb9ce227b2a74ce7b015d539e9d085e6a9cb043c98a54e384224f7a53dc20314f55386018937aa9bf165c0f285bf0bcd53762468ea1004e11ac4e354db8d460a5a9eac3dd27a9536635986210d1d4c3e01584cb09820fd404050fd808603d40364ad183fe2b426aec03327b9348e3b894d8997f121424490c288ff1304987432b87460cac23f484d81ee21323e1c0f30f852136209884c977b170c93590fd0cf52ede3f787c101a52e9e6ae8bbd0486348a5cdcb9b048a092411d8cbe97372e6c5d38239176d2e6e11e8247173553662d68446a9af16042c1868ca9ab1be460a4fdb89c63f6a47bc8f708f628c2a69d4d317ae370420c8dc68893157426584490a69534ea698dd3082a2f7aa69c41308362f62a68c1910722044c0d354cfa97a06b2778c68d1e2e3bc2a40c5470a9248e2193c61f25063a041114325864e0c92a11c01701fa01b23e1c0490f852136a1483db1cce2134a1147c381121f0a764c71b1d91050e0988142a2ff0f64409456ba2fe15aa536d48114d9533613482b4a8ab0ed48929454a91320ac9a743a587ba0e9225bc353096d076e26d81da91e3040447851fd833e47f29eac01d27a91e6e012879aa7df023c9f7447989e211e2409c029102551a6279918a98e714ec639419b86d2066aa15c02928d150a62cd942898bb046c62e54018b3a5002913c245244d46b62a791ac913f090c44f43a78b460e9aa0ac23d28554cee9919488972718845c94b8b85c62e2a3ccc1092675167e10d9414804f167c01347318d8e1cc23acc7590f31112e294844aa8f300bca3c52a384c64a8a90fc271243d4d4604f93509163152c45854cb9d2e161c7704f67a0e63d9a1d8c54b076146b619b91aca24313cc7e64f1b89da44826a0c5631a81227e30e889e89d313a478d47998e361e627dbc54b1f6d21fe2a4887e874f00a41d34e9da31a077402e8e9ca993081c786511d80564472807c759201d531e1089302a8df485ca3748138b46204c43954c5a1320dd28e3c0371d4610ac8e391309ccb16740da4d1799fa468c8ff4cfd8042106407980ae826b0c7409a8e649947328c7174ceb848e09245c44bc79aa2335c1228bc699970b3c1698cf88d131a246bf4caf995e33f466581e919d533f60f281e11acd32be68b8cfd03de32baa61c6271df948469088c18a983167492854bf836a15dc72854418a925102a5ec549034e3f8a45ec4db21c5211e42388bd107d52ee38494baa78306948d84e558e264f02257c53b080212bc72a878310c212c42b354bb82a2215a959c54b25653d0e0bb8f42a973069433954b78e924342a5ad099073552ce1c480e8a1e3054487854b199ea2f7c11f8d4aa81b06848dc4dfb89ea15b2671cd3d1abe08f46d94cc9817e) (ReplayFast.packedGroup 6 0x1c8400682ad07360cec17c920d012e0cdc7fc92d509b217642f880eb0c6229b49d242c38caa0ab41cd876d0ee2025c17c82fb207e1c6c36882e501d601d430a86c081d70ab41cd833b05f248349d2891d03662ccc62b81e718a5035e16882d31831025e65193cd261e0ab417c839b066e0cec04b80d701d64dbc0aecfb90d8503ae341855d0eea1dc43b6865b0caa03ac0be92b9099a27ec64340eb91421c6c16186d0812f41cc15682f9279a328c675930f24ae0e6c19b833b0d2a16042e381bd222a4dbc3ba876d012e4b54008801301d5025e26784d502ba4ae404b80ea99d70ab41cd833b0b0619240de936e99474f3415682f9261e495c1cd833b066e0bec7fc90730ac23f2c7bc8f7702b64e0429692d50d2a328c7dd917310760bdc2638ceaa79b0ab417c930f24ae0e6c19d93a4a5ab162439092d4a74b28046448c6b25c607a47dc8ca0a5c74b8c644530f855a0e6c19d82f926ca4c3c9cec93726df0ab41cd833706764dba987c7750ee21db432d86550d62048c0928f9d005650bc1de80c9001e024404a8081261e11fc29a84d107e94dbe7fc8b96a6cb3a640dd802f02394d2669682471a954b7e6618c1719a5321e3b8876d190d3fe676592c1024533ae2a6833b20524cfc8ec877114dd321e368903e98ef411c7fc4c5f87160e5464c4b978b32317c5cb8c8698bf166463b4b978472317a5c7cb8f19d6317c1228b96971f315c96f8b8e97370e545364a6f973629ba99fc54d20b64534a4e52f78a9a12aa5c0cb810476090c6144b81970208f45c14f8ba29a3e2a60bc239047a33d25e1c239048a2ee25d7d2f719a52e7631086b11dd129be5e18b9d049629ba5cecb9d04822eba608cc11047a305a988c08b29d647fa986c24718994bde696823f17894b866bd8d5184962f125e3cbc71aa14b760498f0a9b132ea4669823b198534be016814099af17bc7984bc799ae2f1c12382391b123bfc6974c218b6a450a119c2c7058a162c00982329823308c61082471821491601b942ca4670a0450d8247048a2f7a90ecca5072e35ea1b1c363073544a617283289e573cac9e640e5809e50740724ead8b123ab287bc54f274928461769086940b280c5028357142143ae38982ed0f25437ea7d8a02a1770e4c64a50978a9613e47c549e58cce10ca47cc9e51406248447c892ca0a314146794d298dda425a45bc351116d333e38283e497872e6c6678d29047e2f0a7d5c5410e821c1436c90511f5540de7b68f89206d08be1189147045e05ec29a4fe1a86e08ba397d47528e5125636f872f1fc2125268bc24b1a2d12ce26684b2a1534ae40ce509789fe1c4c830508d8d962e2a82ac39519110f8e278883d1f620f8a4f8c69913e13f362cd80230745217e34c885e9f6f02640724f938242049c0c880ea9e6b165c0f881b49e6701140f1806c95cb16045724dfb83d637ea193c08b03c608fc1934e9d8dce1b42714c66729c1384e2a784349bf7005c9a44403821a100a6d2c4470e79368e2cc8b9718ee08fc62f4d9f8a963fca6cec4f909b936162a590649ab3534c4a94a478b5608343094a439ab2291c23b8a429ab311ac23988e89a1b07ec92b47e9808a20b41ef80190fd12e8e2d8826f1745337611e80f5282a1fd63fa8296991747e45b44c67a3b20512632c52f0a3e48ca56fc39919291d4e90e8da68a171d4c3aa8f7d0a1529ae00490de94b702fc21a48f788e238a48d94797801642ea378d317225117d627c85a70de21cf2186c30d18d515fe27586db25c24152249cf55122d0d9e4b8905312dd0bb6176849306ce54046868959225a23da249c2fb0afd0d9e3ab894d0afe0bec2bf8d0d092623dc1b38f4106d20af42fa89570f2e1c4c3a984f9245e3df44ad45f58eae1d4c163895b0ea61d2c3ab8f330d860a8c1a1839919150d9e2bf83690f2e1d5c3a982c71a1a28cc2fa83670d0a1b8c09f88cd12d6119c84648f792063d544a545f592da28cc27c88f689271cfc68684ed09261a5c2bf8f810da6255c389852b0a3e157c27c8f931f161cf48ec82ff007617d42d3812d149f172430943678eae1d4c1b382c706d21e5c7be87550e9614cc0cf91fd055a06647d1839b173e406c1a180bb267d15fe527857f12b1293e3a588ab0df20bb46868a4f0db64bdc6db4a4f9a1a22ac39f94a513950bb6176894e932304fc4c848f982e223e22bfcd0d12ba1b6c39f8f3486cf4e7434283670e3e14cc633815b0afe06749fa8e1291ef3df4378901a8ec7412443247039b1624622d3c5a90b4e3e2a2bfc15b05ee067417c925689df0e546c2444d9f6e43dc7c880bf21510e0e1a48382869706ac64a42ed8e961d5c1be833f0696369c2bf874b0eae0df419f8d0d0696356422682ed060213bc389852b0abe1e3438181a7035e064427e876303be1c8c1c08db517ea23dc68788230da61cdc2e1926b1e9a1d846d887f10b221a6484b47638baa3a72381c74b0eae0df419f8d0d0696356422682ed060213bc389873f1b0a0e044118f4d0e0606844fc87630da60b4c47b8c35146313e40a249f98a7a256247bc73d04224642381c75706e515fe3ab837d1ab20bb42bf818f06e515fe3a5875706fa0cfc1a58da685db13bc3a5875706fa0cfc1a58d59089a15fc1768da68aff0bf4389851f0afe0dc480f81aa8aff14ac2af82f726de367a277c74b0eae)) (q (ReplayFast.packedGroup 6 0x159c7bd886110c6144c28a816d02de393c7b68857103e107c0c2878b083a02a402585c1087e0e7c00340478a761b4c7f082ad1236244402389171f5a418c485846b20d20bfc480404789061c3c29d84ed0aa61b7490386d520ce2184431886510ae207c4218fb120664214a3485bd1216011c2468895083a116c48743d589aa28841e986d30cb615347d389ef14b10f4e26a8a210c923f8432d88bb09da024415683d312d214ec1ea8971190a25b451388630bda04fc2704a27a08a4c244b3889512d50f5627691bd1e5a481a1e9c4d5144219247f0865b13f6067c1e983d50a1d225697591c48a1f24348bb89b887ab14ec89e43d389aa28843248fe10cb618cc04889fb033e46fc45d84ed0aa60f542ed8895144e245c4d389b513c214ec235870f0ace21844318e4f103e37cc287851310ae0f4c20e4a279176321451083d50bb622545134a399cb2451c2284a2789aa0ab43608e590c9208c478c800f001604840b58080912b192432a865b12ba321427f8fad20c63cc41e3944f29c20fd21eac4d5144227ec0cf88bb055a22545138917128e19241ea89cb012e13dc9d6933f22f22f32513c607126e1b0417f8d071e322f3244ac4d5144219247f0865b13f6067c45d8091112a289c4da890d137232148a289ae944f135451086491fc202444fd819f237e22ec513846b121626ac8a28a2c944f14ec3248fe10caa196c2768a270ace218443185ed1472321454184ed0aa626844d584830e1e215c1df92af04612a0e276853b0ace218c2f690691fb605ac4954a398aba269c7ed8ac3139612142a6822e912b46fc2768553087628dc6a0930910c2393c6d68dab19ae245c4d3889513c128de2a989b5133a26e4642845f07821c3c9f889af0ace120c9c84a2d934e32144d04a27938226b44cf8c850a7638b44dd4a2191762882511cfaf037d288626a82ad0d7e1b0c72c8f1902424a4c25d89369417025c2c649fb89aa0ab44fd86bf1cb23c6409149fb855a135432491790462026409148bb855a135419b83951ff11d6619b8cfe89ab0ab432e833b09aa4684a209437286214dc2a689590122252c32e833b0ef21b4c3ac89cf07aa246a3acc091067619748df87790da61d6486c89108eb31de4369914512ad135615684d50eb122860cf8767a98a0e6a26ac33b05fe13523acc33b055a19743bc809110aa1d6412b947916651d662a694670e9e0cec32e82ad1fad135632e87790e6e1aec3168693256a002c98142e78d7e171c36140978a9a1d34375877a812322ec17d854d09aa025c0d28395055a0e3c17c87670cba196c32a864901220c2c3a88fa70eb227ec19783290a4e14c417482e705ca2284087810b225e28044358a0b25f248d430a4a0ba75a28846d748a1890a1a5c2c688a114161ac42e88ebd09ba125c51b886b195e04548978a21944228b4513846b144528de500912f19be04546728d0f0b2e2fd49fb9492941703b451b8bf51b6a36bc6af8d0f087a07845054a3799ee330c5f88ced19660124113c61f044d2286450845293f722ec2a68091012e0e541c787510ece192432e82f9090a1354156823102f6024c196822f05ca2a4c54140918ece197477b809093df1e5c009800b0a9a476497b84f7226102463b3865b1176153426a8097072a02443bd874d23224cac8ed82cb25ee13dc0069130881f3e74a1740918ece192432a865b0cba025c45d854d090a13540cf8395055a1da43758937012244bc5608ded0a6a28e42074767812e22ec2a684d5072a0ab43bc877d0de61bac3a8874f1fae27bc89793990ece1afa4f7c277126d22ee17d80971176067c4f789570dbe25724f7d07301960f544ab40cb922e246c7fb8910812308dc290852d0a4e14cc5a780cb225e02444fd817c9177025c0d289ef05f628dc7b488ba946f0bec04b838f13de13540cf81a5072a41cc1568a37176224dc32e919f04ee02dc34986be9763368432d88ba9473196c3248ef7225e042c450902b0b1927be04b819f034a27ba45dc9d3136222ec4e34a37947227ba26ac09709aa197451b93990176538a51bc2ad012e135432e8ba7072a1de42da827b055a1b0c35f8b330b8e18b41af8a3729452e9e9f086c29667048493186be89ab025c1ca84d495c308ec5e84ac38a5e48d482340eb974e03ac561823b179d2b0e69d80eb849208f45d84097812e0e240754aaf802627ee00680c88be33044609411d8ee22e5a075c9fb012e03ac15682f90be219743bc9479260602ec08e40eb81d60ab404b82e306be08dc7fc85f126ba0ab411b8ff9225e196c55749fb812e27ec11b85f106be4b041c482e3055a4d7432d912f046e2abe7ce8c06955731dc0a2415da41a05724fdc2ad01d627ec32e833b0ef20be4a3c93030176049a4fdc0eb012e17c61c484d585f231ba075c09706be0ab426a82f901d51356156865d06764a1c5a7877904ee0bec95a91730a121d3c161c48528b103ae50082eb25c5025e15682f907360cec04b80eb0d763ee49ce40eb855a0e6c19d833705f23fe483987750eda196c90680eb245624dc26a926903662abc55582c314d913561568ba109aa2ad416144d595b62b0c11c8ae085870ab41cd833b1bda0324015812481d70ab41cd833b126e0ab41cd833b05f2483419b8ff90cb603ac8528a6c81d70ab404b82c301d6173436040eb8586) (ReplayFast.packedGroup 6 0x1a5c07680dd02ba02440cf80db023a077c155803306b601cc090840b0d0a1ac48bc821d089608dc6a480bb0082073447f83cd23a20dd42978531238e0c2c1988edb1b6e12ec2a9850f184e0b54663455397de0b545f244bb9a6a32e45a985531a6d112e06e807305560874090844b0b7a077417293f888170aac06e812108963fec8e58453239a1474297840b017612ec2c686710ef61b2c9fc44bb8b0a415c2d682eb059230521adc4ad00e6048208ec091033e04741804033828234bc0198120823b024406d811d01ba112c0cf83090e2e0d6c8e584530d820b8c297840b0b4a1cdc920435b82ba024406d811d01ba400422586b10d2612ec1ad856f0c92045433f85c10b7a005233fc649017606145004649a25e09d4500456f90d604548978275126d0d6e1ad931e897707646c0800923a1112e341902a86b7483401785c0823b067c06e82a50d661adc7fd845308aa102c26284d707960c2439e922f1e6219c206dc091033e057406e856f023a036c225828102320a9435a943b1ff6472c2298e1f068e451c668835b1439112e35f84bb01ba048422584c3806a4f7a225c67f01ba130c22589368977046c08a93e1097609fc49b40db823a086c15580dd024204742ff80db03f617048a145f19a9224da06dc2ab01ba04840ae80db089708dc67091471e32114a06dc0dd0556048449b80bb0122067c06d844a8a1f1fd48bd44c3854a037413f92b5022a400428785c086b70e144148f89128624fc49e84ed1f310476048815d27321ae4361811b054a0aac72b811d19a2280414ccb6919ca07c46d8411da0b610cca698a1f17a236cc1218d3c8123057406e811d0d06024400484c307fa0a943598e5703b20a642618cd9006a047a14cc299023e334401890cd29a624fa14cc02b26ba49820aec0dd02ba0d6c04884c3054a0a640ad83fd0601130e092802b02450ff6155807302490d6e0ae80dd098640041ad83fc8aa70f6c925444b91460c121fec55302ba112c1a280dd098640041fe85f100e604842e08273040a4e622f8ca07140624cc7d489348b83037409080bb1a92473c9a1455381ba130c80081df02ba0c02287d28d1d6e1152225c4c30672057428781150b7a005401a83390b7a03748008553060a1824225821c8b7b23fc20284d48aa7037480083008a1f130c06e900102ba048403983008987057406e833d067e0a9432e84c323a2472c05d8693024200bc13c44c382ba0cf419f865d054a0ff406e818f0986143c1368ba70241143e1ba8693067a0cfc32e82a504f204546a483cd05d60182261c65d054a1afa1fec0dd0d0a472c1b78899067d0d6e155830085c313b452f4299a4460cf20aec0dd055a067c09281230056024208ec0dd08a6115429893c28123037400a91cf248623fa003c2ad01220cec00390bf0cba1de413d80bb298e143a048c091126d035e65482d5181d0246170815d000e0ab45cd80d705c20474048865b0eea103c0b5409181220b8419b811d06b6035c0ae8007055a330465b82d105a617c40b58f9d006640440a082e718ca16f208ec2e102ba0e5400382ad0239035e1708091055a035c3b883070e6e1b0a06bc15d000e024415680d7028a15347dd82991f3a196c80882e718ca2aaa14cc14514de0c1c0bec6550cb648dc7d6803b20c644c206bc15d01ae001c1568b9b05c1035e1568553222a0b840ae8395066e001c048837d0d2e03b41ad8aaf07120c1c07480d70caa19243ba876d1f5a3a7439e8b450982130c6f680c91a2200ac0be83fd10d628146568c37178e2c9c14c8c7e8aa70b840ae8395066e001c04882ad0aa60d6c18385ef0e6a321c06bccc101ae32da2decaaf208e40421adc35b058d154e537812702460c1c39a804f20c617bc040800d058a321a1adc2c50e9a004c006901101910576156835b02b910765ee82d317910d6e1ad82e1066e0244729905b072a001c1568697042205ac1c49115083a36f46528b9918f6227c64e441d8a9a19249838efd23e50d6e170905b055a3a648a18c210b5644547ce841c85c30d6c17080350a474c1c4f487788a1f0ab425686c2853307cc14c882c89c3471c1fc44d58012003c064444f808a16fc88d444ba1161b0220fc07304390d6e00382ad1dca001c156835b01d624da1adc41f0b6a070c01782ad024e0ab41ad9115083e16d40e1800b005e112c3b7876918de00340488e87000e067c227817d071e0ca2225c5230d82112c090444f88fe45340b5441fa0b61de4996841e887f1d44198441f98de107697b816a87ab0f746fd43d39abe0efe5708d3c86b70b841088c6e85c30ab40038937030b34f49a58d5e800f001c4fd81a512b102a60498eff27a21df2025ca5713e627dc1ab89fc808f1d449e340078aa6135404884ed117627ec0cf91bf1442196c32a86491fc20f4c369894b000e24344dc850f06b61c3c4da8c851f5a26bc8318483146e02a44d640078122135445d89fb033e28841e9894b0da619247f086550c6646fc1ea8937008e258431984ed055a0d6c38791770096272c003846b08b6269c44a89c0809745dc29d86490caa13b40258fad20c628b4235906905fe24aa025c70f06b6192432a86330aa6120c003804b1f5a02a6561877b0a3a48d481f8e9d057602a41df8839102a0b82054ca39089d012e6a08fad20c5001e241853b0aa6))) (q (q (ReplayFast.packedGroup 6 0xa8c36a80c717a224ec1ac89608dbb36bc31ec0ff01f2040431e435586aa240a299c34b12b2240c221884706ab039c5fa80cf9196033c4aa434b8a660d541a585491fa61b7445593331b521c3c486890b073e244236ec6dd0a923f4c81085490a1a36c43aa91651e4e26142ee89788eab245448b85dd12151b764558145132230d21aac5330eaa25644e08e7b05f61524a308fd306aa259c46789630dba25e24b3c14f0a92518484992b7200a23344b387c909623f3a1aac98912ea0d5469a4e7b920e246c40b82fb120927063aa89031cf6258233cc9d90cf2270273dc14f129a420c4ae484f86f6369c427898906aa25d24a1d2811a1d1d5629992fd01d11c3e1bb8da7096b12d44a746f1928626c446c80c7014e2f42299cc950a66229c48981a5122a2434462863b88ea36ba299c8a70c7625644af895b12a618dc6d9870f0a661bc44c245338c6e36cc3878639046e2be457e91b3115a393c87f895d1cf6147c29987551d1a50fc2d885ad0b5e36c46728db71b52177c2ee86d9285539ee843894a8c7319bc31c8db2914f240c9be894e8e1f1c4c27e870e8c7718ec4534e53931a26644ca8957131618dc1cf8e099b664d646d448a79c12229c25a891b069a241a704c909131a26644ca89771c12266a723c5430ec9322e1008d0e908f069464a463b8c76322c4c189b3122a276c42389dc9917254c4af8903129a38244b0463d97ea322c5e8463b8c76260c48a89db13ba424c4418a3305f6276231dd46b12bd18e631c8945136618f44ed46398c7224dc31d89b68c7318e489b48478a864adc4234e438a123aa2716c66f046e356c2d88d3d2472022c6da80ab1c2f39ec9394e0f8d4e16447884e09a3664adc4564df382323252649c599192531661228c589b97079c6594a4b8cf2292a6d6c54509ea47826d5c19f1ec136862c2947a9a9310149c58ff29a771b7c6db4d3795be357a69ad2fd1b4d345e7489190947f4e4c51f4d138dde0512438c8ab12ad20760d1839a8feb4f845b447458ac242a23a1ce2f0fe91c1e6ab82cf19a50d763a2874306ba1c1c3938761103a16444384d118cb61af250fca1f079d111633c844499ff0a949bb48a786ee369a448d4d715551abe23085dd0d5d20fe45387288d5f19e43578891108a3db441f4cfda0b20c12280c3811c861402257c45b095d28a61aa8a2899d7170c33d4665855619924f8c59113e133861c9905493cb02fc4f24cdf84824c42426c01d10990e962ca83a499af022468b4cc79c1a51ba62bc24b18ad133e34f928883b7133c0ed4cc183d64f5a50ec757143932e612d92dc996f006c79a4caf88363f32656c1092239328e12e94c2992f09947044c8d803a50a2643c597244d029600b80a48b9316042e44b3783d62cda514c747145132162738e0e98ff1cdca134c7783be344a632cd5d1d49316e27994ba98af022467e46fd8b6a1bf2476c5ad11d9313e14a94708c6b04fc31a485f8b76217a454c463115130de21e8bbc964b05ec2048fc081e303c45924a559e260c1251dca3b1fca2952613c3a924111c862ae87212729305681491ef04f1304e1768f1298231bcc70b4c079ec20c125f7cdcb25a12f9671a8e0b0b192f7664b8c5b05a23232527ce3b149d17d625386ef0a9a13e43899075221a1d2c9e285f50e7a1dec3108f3717ba3a742c64bdd86263e125e7c1df01212f369fa8e04978f3ea45194ba78e2e13e42428ba697634abc0194b539eb60e0425e84b12031128e24293871d1905f625386ef0a9a12142b081770ea22d4c3bd877706723a2c0be84a2974f0bdc17e8eb49737079c6874b538ac205dc3a89462968b3a2c3354b3382e600ca593c5211f692b8638a871125dd2b0e19c82ae9583153c7c743ab8ca610cc21a83ab218d2aae2a390ca9507208c9a74a5f8b52184a068c7c101a1295e3a094a4946f311462786a3185528b619c91b48ccb182c36146538cca194a451c29f1145289e2d783f8944338141644a1f8226438c1b784db217928761b781770665281e0158c690185281613b84c304f5280e13b933d04f50dce1b9850a93fb3d3c9b649f78b1227da4fdc521032927de2c5868e93e7199c80649af81ba3fea45ec0dd1c8d22ee821918a914719642ff86c28f8f019c2318b6e820701941c387c70205226606c8060912b06841e74847915a1d9241ec47b108e20f442b46198342186242bc4f300ce3ff225cc4b921dd20e63488de2902b47dc13b47f585ce1a522fec6590bfa1b0a3c4c33519291c3e91792ac8dc31474297877a8dbb13c40338f630f111b5e361842f248a10d2285c50b21a91b566af83911b4d19fe84093aa8b7b1c7c2af874b271e3e947b385bd0f25186687c85331e2516f632f82a5017e332470985bd0d8614a42048f931c761862324c6bf05ce101c34a45c1867632522dec65f199248c4361456f85460cec1cd455385da442a287c2411af512ee65584b3a2f20612222c4650889112e05c902e88170d44276838108163d62224c50521a1102e28290a6879f22f47e243cd8eae05dc2b0836f21c612cc70d435b829e0d4c3a090950dae1b844108823104a3d6c7948e4f03063d347d884b10e1a05b40b793710eca059c812861b008600643d0415d85e60bc41e7411d86460c849a8853481b7151c7f9409b80b6132c29a84490135024689983a68067) (ReplayFast.packedGroup 6 0x45464a427582c6357c6d788e30de226cc6d986ab0d4636c43078db48287058c6af806901da01f41858b690dba0f4427d8fd32362410428f85210a8a36bc31c823704ea042c05d8bf51c3a404c02183c707921bd469e91d7066245ec11381430fee36d461a87ad05ea00645cd90fc8deb097c71c8db31b6a1aa4334c43d137d09d66d78b691abe01a4076807d17a2005c3788db30cd238b411582748cd319a4a1f8a268de3106435489b28dbb2da41aa8bd102c6357c4558daf222636a41ed89a50d561a8c3548db11b6a36cc307c5a50b8e183c31090210cd1171604580ab0b8a1eca236cfe712950d56471895282c701a403e83550236044408b8673236215d48518daf1fc62f4426489670a92488c48689b5108e058c729435580d203b403e830b16d20d547e991b10a92044c08c8daf0c722fd470e8bd10086254c20c8db304a64c7469e94d9044e36d21aac06900fa0d5431c85490ea21dec49b877d0b5a4ac469e8c9719ca08fc5e881191fc50d565b4806900fa0c2c11b835517a2046408680bb04a209ac3398daf17ea0edc69e8db31b52023464687f31b050d56034829d16d20d2e471899d00d6249a03bc077082a36cca708da8844b43f494c917a80d3232c03486dd1abd01a603e80690de208941a5821506a90e46382883e86ab3f4c290851f0a3a46c415781a3072250741aa8e09065d0d2e11280690de2031c5e888ab1b5e42ac4b38da9133a0f646d882190105089603480c717a22da46d780fd119501a6034895880ef10646d7406980d20a7c11b869715f22bf403b822507a213ec7e9854508da1acc35b826b04ca53846da8db107ea2f4467291c103ca0d2a236c069044a36bc03b829f1b6611b41288bd10c7710644a9422580ee01a414f808280ef01a414f807d16d201dc7e991b11b5e08945e88e8701fa36cc46386b704ca0a62112cb6904a2475ca688bf501ee232a03bcb6900d20a7c112807704d622ac525407780d20a7c5b482251b6601dc5e882630c760a6458c8e7a8c770a7c48e40779dca36ca034c06913a226c431d88d880d301f40348639018e15243a8877b17a224dc3be85ad256234f411f8c9719c901a63ac806904a601dc03e86f51fa61d66034826500ee020c5b482290bd32da4672829903c616947df8d0e84532824463406980ee01f411480690bd21bd68eb82b7072246c22f4cfd300d111b61e8807d061611b4015941d018511b669e8db3046e2f4413e808b1b061fdc7338caf1b5222ac8824069845201dc03e830b08da2f445038b69044a36cc15b80691d8e475a236cd3d1b6608dc051808b04fa360c73c87f91b521ee420d9438845336cc03b823700fa09341148251056e33945e8846d1fa615242a28ee50bd236a41dc8daf1b62106435289b28bd3255c1e88021083632bc4db88370f7602cc37180891b6e2fd437c945d267111b61288bd100ee36cc0418ee480d31d64752863711be24cc03489a8844b23544938069133901de11b807d0616077c236825304d6099469e8bd119ca022c7888fd30a3e14842a4854523ae0cc498e807716d208949bd85af001252046da915b064e0d54687836b03b908966d4915310e653643ef8db51ce2187c112407787a2077c10c81ff00ee53840a18db11a1e36a461a85970b7e21cca15848d0fce36dc42d86f50e4617a2788cd3d03be01f41858af915fa3c445b48f2d1b5244c49ac80090ce629fc2a28bf529a24884197875126413cb6010808b10e61f943dc80b3082a36ba788cd3d0116077c10c8db10b2e53b492448e39156259c6d7446d80fa0c2c23688e304123aa45b48d3d1b66077c11b8ce504fa53043ef8e711b06021c04680c317ea002401b91530805238e2368db303be09341288ce517a247fc3f3885b11c63b965b48daf1d0f106474348e387a208640ff8db11a1e36bc35294de88db36cc471807d061611b477248e384c639e45e88da911c6106c4ce4ee59d522da469e8db303be08dc672827d29821f7c3f28e71106a360c0438eb7818600dc6d48c8d1b5d3aa66d98d3d0c3a077c11b8219041607fc6d8827d1a1e47e42df8eaf17e911b61288bd1042a2da42368ea591b6019c4d2446d88da36ba74ec08901de02aa236c46d1d0f03f446a4e7b9b5e104c6d448e3841608344714e099cae44622e2ce711d0501362e2804d03910d6e1ad8f23200e4252525cdaf17a2259e20c84151c111f569268bf48697136426b8ee31a1d01f61a5896712b2292c03e445992a6255422c895080fb01f422ecd5f1b5e18f4465407d992a068c3ea81911b4e24ec4e084431e2645a428f86b51fa636bc6d8807d16d20f7c469899f08ba26723eac281192a068c4a9894d1196253c73d87d512a232ec033893b12c22da43a4943301060bf44ae4e7b9c3a36bc22e89549a6b426c6874a5380564c524b3c34b12b2259c525c1a11929259e4b3895a9383253c4a683491295259e6d7895308ea232a49dc94f11d325341a6896091c74fdc6d847d5929e2534465895112960d243ea48a7929e0a54465446d88ea11b4469484f9b6a1d5694589608c5f18bc5cf470f83be085c10a820903fa36c45b48ce51a1e165c92891ab29bd1b565258a5286970d2c453453391d201ac471434b8a660d2c48182fb109d0d2e299834b192a25640d289030daa357c36e88dd11c24bec46746d58502)) (q (ReplayFast.packedGroup 6 0x11cc4934225818e098c11b80c51b5d023e04783c908b9023e6af8db316d209dc69c80351a7a023c6d786a90f8236c40f98cdd04491f0613b80350f82077c9ef47c19b66357c5b482771a7234f46718035011e36bc35480ed19ba2fd43e08d0d1a1e0114478829707a220043fe87ad1ce201b400189ec8f8336cc6af8daf0d520ef635f895a811f01a40618087011e2fd407a8043282a23543fc87c101a6116c6d7427796d2357c6d98ce5003607b412394c10fca20d43d782771abe0ef41e88bbda1fa089213bcb691b66357c672824703da53043f28835018e09dc0498eb6911b165c6d78bf51b6a1a7c21e861f1c0e223443d8bbd03be50725dec5bb177a179c68783d103fe31a264bc25f1a7a08dc0158af915fa0ee46d48c971b6a1ac452183eb07e632bc0ef8e2b0e6a32d2657ca4307a20ee46d4881308e232ba64bc02b15f22bf43518c9707a20fac1f98caf03be07846879417196b525426e4cafa326204c3f0847324f5325e015870f03be078403f80531a1d1c3e8c987df1d2639c4a078eef1a1e2fd410386308cdb16946d780050cda43ec3128db522321a8c3874c8d83da492c0218224800b0f440f6801b0d2e1ac43058db51402097c69e9247052e001492f4bb7a2122fd2517c2f309b928ae3528dae91e339e41138da9003a48f4646470f9456116c51744fb8b7e179c42d9410877b357c6d98daf044e323487e8da917ea2c6464a8db10d86042c47841db8d3249ba062cce516d22be457e8bb71b5200dc06281df0532078c58c83ed07ce343c80985cd03b63af41799326818b00dc2ce8b69003653043f287e70f5e1e9442d80c5077a16042d48db107be1a94660806d1a1e010438781d8877b00dc5b490f3077a0f4427b806d0082010c0228bf51a1e3bb47a88402818b03b4239847d018a13ec3204bb799ca16745b48af915fa0f6c2098c8d102620d40ef829903c6221c68794190b9a36d40ed86b5253a0764172805f291646425cdc29710021ff443d8e71044615e42bd85e696b302ac23980b28b8b005c3dc87af0b8a02aa538c0171d3a28f487e4a2797a22da42d783d11496289c07e8dae949733945b48237047e2ce469e8db50c4e49349588f0317ea1a5c6d882990b2e16ec9ec8ff50bcd289e5e882f519ca005c05587b70f661f8c3d68e71196e36c45138bf51dda3ccc6874a278d6e4ac469e8ce517a24f6477781df03c636d46878e9b0b8e2ce46c08edf1de12826045861d186a190400f8e6c940b357c5e88daf01fe281411b83d32526356c6d886c106aa39640448bf4940b105407f8023109602d42bc85950f6636c47388c33136348ec69e49678b6209945ac48e38112211a434c24d1cb1212e01180ff082a44ec05a484781e60d5241fc023196a0e8a1cec3d116d203ec3f98db300460e746d783f9082a02d43db87b31cce39c41d18579247634f46ad860b1a0d1fce0118249083632bc73480b48fd32f446af80fb0046339465581ed10e6492c3f2800514691f56132839d28760fe23cdc0fd082a494a37ac08924ca01245db46dd8046050c36e87b70f66399c73886f51b6216543acc3d907451bd63588c331b6a1bc669e808b24e518566728873190e077c0f08db11a1e169494785cd0c2a0b9439b91908c1f022c01180ff0dba0d543d98db11ce2183c9398db48dbb03fc0a180b48c7307e493f460f8b8e084c43445fd97a2005c6af80fb19ca32ac0f685a3241602d22e2c005284513ee30e8d3c86ab0f641aa4481816a39aca0c4355882a0d2e2ca92528663164420d8a7085eb022c04487d51a7909d62d790f2844f0f7c1ed8db1163236a2112cbf5021632520b1c11b1929050e20c84151b664ffc6d4407d8d6e36c2034c95900d203b403e830b02861a5c4558daf02c63f4c8d8851f0a4209d408c81150216357c5b48bf50086089426a8149186a0d2c69e91d70662089c6da82f51a1e079c3f48cdd1b621ac46d9434b80d2058c8d88275022a2da44558225029230d400c810b17ea04646af83d1012634e40648ce5006e07b46d490fd0f361eaa112c16300d246c413a8143022a2da408c8d5f00fa36bc45585fd01760ef46d4917107f20d2c1128a0484eb01a40b191b1034a0f440a18daf11561a5c0768bd104ea046c03c810f00ee357c5fa8481131a249c044884b05061ed4058427597a201a40a180ed00fa0c2c5b4801704ea0d546af812109f634f41df85c489f702648e2435580d2058c8d881431b5e22ac155811317ea38744a98419082a36cc6d486b30d6e44146da8299087a24a213acbd116d2005c03481631fa61474a0583d1028636bc455869701da08dc15285fd024209d46d48415090202d43da884a84eb13ec88283bd04fe4a9c2219119173a3d420b1c06902c62da41e482748697097c4a984131b65058e0b18d5f00d2050c6d788ab00fa0d2c5e891131b520f6c4ce89a1082636cc1128149168d08966d783db003a1a5c076830b046e02ec32c825f04e234f467281ed044a492c5fa8041000a01140858eb1248e343c7f18db50ba6475c17a8e368697050c6d788ab0696238c4ce83df07b636c46d485ff0769058e034816316d2045c13ac35517a1058e0a1806905560d2c6f98bd0828701a40b18d5f028609d47e991b100f215140d281151b5e2f4403b89b3131a0a444934275828601a413a8bd10793) (q (ReplayFast.packedGroup 6 0x1edc3d987b91b5e1f8c3cf8e711006321c9288db10aee15e42d08db700fa023c6da8b9313622be472c8b4b17ea3944687408f81f6536a03ecdaf1abe01dc5e880fb195633940f6866729b636d42e386530d964fe439b8f0680ef357c67281ed003610442158daf1b52168c1ed8813074608dc0c288370f6243f45db40699abe36cc672824716d2006c0f68e650fc21ffc6d786a924d900160478005044a259c112808f000a089c5e882f519ca36bc03e8277073a36c4034823f1a7a49345fa80f3108e36a42d78b391b6a387c21e816311ad01a613b8daf00fa0f446728225011e00141138bd105ea01a4062893f02860f1423980771b5223241d68111167211521cecdaf00fa0f446728225011e00141138bd105ea1adc2d283b9256236a469e823f028509de6d7807d07a233940478005044a089c5e8802105ea01a457c8afd046e094c5ac8d3d0f6e1ecc3f18859028636a41dc803107de36c42cb924903be079468792811b6a133c5fa81111d2e52542ea41438b46105441f407d811e0014112822717a201a49ff81431b52267423b83d900fa26ca113c26b17d10896002808f00d2357c11285b1005e09dc6d88daf0c7a1aac113839d07a228146d483e9078e06fc03c88c911aa236c1df845b0d8228e446b43c7844a089c002808f073a0f445e88d5f04ee36c46d786ab0c7a00bc11b82591a7a022c5cd81df27710e761138bd11b5e09dc6d88225000a39e40a18da907b22672113c277044a00140478271243e089c03c80c68537083c0df4277844a357c002808f18664a4c1dc8d3d046e09c46d48bd11b5e28141e886dd0c1d08966af8005011e01a457c8afd19ca36bc1128bd11956008413b8da9077216bca7093ff006236c427b83d107d2165c3558c8703de47043f287e71b6a1ee442d86211d7e2d64a6f85e717ea021c68785b9221e163438d932484ef3394010863d000a023c2d18415109602d41e887b70fc61852112cd5f1b5e18f46728005011e01a48fc802b17ea08946d885970d5607bc11383d10536031c064807925d609da14dc23704be34f4046829710021ff443d8e7129e6179a113cdaf1b62001404793ff1b520f644a84225800a36bc6728d5f011e01a41e48c97018d00160478b69000a0894132822717a236bc07e83ed07a21f546d48e63041a07d46d88dfb1a1d089e2d88265167236d469c8035243e4a8c69e8f0103be07d46d88daf0c3e2fd4687869f186d08960028b69011e01a46728daf044a2f4417a829b1b62089c1e88a271b52168c3cd429b96d236bc1128bd101fa001404782f519ca0f7c1aa81791b5216bc52542278d6e16947df92b11486343c69e83271b6a3e1c14e8eb8844b36bc5b48ce500360014047826b018e03b40868bf5008608941e882271b620a641fc806d006e16bc3d480c9167221640498db5099e34f2113cbf51b5e023c03486b71f0e36d470f843d135a11c44df4225811e001413580c71b5e2da40348227133a11c44d286b705560a64492417980364a1465b400596d2023c0348d5f000a08945e88daf07da0e746d883f903e61aac88284f71ea20fec1e3829b02f2031431383be85370fb41e880fb046e171414d439d96d200141128bd1011e357c209812107ce0e7488483be873b36bc6af808f07ce3e1c6da86a316d200141128bd107da0e744a2939b1b510f9e5b48005044a2f446d783ed1abe03ec00b808f0b6208dc12c83e7073a34f43d98da9011639c488292731b6a1ac42e39239012e37fa209cdaf07da357c07d808f00d2235420a84711b52236c01e860b263d0fb673c8da9082a0f6c4ce43e7846e0964055808b1a79089600284ad011d05e62d88a0b0ce1031649f845b128100166af8b69011e2be457e8ce503da0314076822507a236bc0028bd119561fa42e28da90fca16bc64392491b6216841f683e71b6e38c49fc86cb0e6e41f437d84dd0b96126c174858d059248140bc8e8a800b2da4062822507a233946af80051b620fe401b8413046e40c40c2441383da006c2098cb6800b357c04780690966001213bc92708b624a2002c3d101da33940f6801b15f22bf4002866d04ee36a420992510b4236dc71893f90d9631fc39b85f91bfe4c5a209c7e50f5e2ef213bc0ed1919089606280ed16d2357c67281ed1b5e08945e88cab024209dc6d883df190e17143f2427799562f440768d5f19ca07b40348277133a1714238829b90060a5a13bc08f0b4a03b40f6801b00d211ac22f847707b6249c05a893f135a26cc6d487b90c9a197406e85f30c1239344019149136e24344da8c3505aa0a6c4dc853d1e8908966d78b69044e2542062cb691abe33940f68069018a2f4465580fb11aa231c11283d11b5e171423887e511b6321c3058db0844b01a446a88d308d636ba062cce51abe2da40478069018e08dc0628daf0c7a235422d847111ae236c1e2800509c103166af8b691b5e18f411388d2811f023c6d98bd10c7636ba047cdb300d2023c112810d022e36bc5fa8b69018a098c9518db10b221a941ef8b231a1e07d47318da907f2104c4ce40c596d233940628237048234f40498e57019236d401b884d1b5108960478db300d2031c12882631a7a339411291f900563aa40618a07012a36bc13b845d1b6207944a1888c88bb36bc03483b907d636a42288413135a119c46a4277918e) (ReplayFast.packedGroup 6 0x1de6d980770fea01349518bd1000a104400b8225041a09347dc40779b6636d40268005082233940478b6900ee2f4401081c9044b50f469e41f9a95602ca0e4c005009a36d46d9808f16d201dc5e88ad11a1e07245fa87c31b5d072610c8111009e3edc9cf808280ef0864672859d0822031469e80770b3a18c41e883f11b5e36a4a0c802910660e8a062c117005638f2047cce50b3a36d40478bd1018a343c672801b0b3a013400284111dda2fd407784811b5d023e2ce8db5009a00140348d3d011e343c062c04503c6170c76c81c8811f16742088eed00ef2fd477787fb0f4a50646d74069809a094449b404d809a01dc047802f0b6201a411b829a80d3357c6d780c51b621aac047806900ee01340028411044a2f4407f81f91a7a022c05887b30f7239c44018e83052e077c0f48d0f00a62afca7a82e50ea507e62d8802f04b239640df8bf503f234d2112cd5f0d561044215921f1b52077c0fc859507b2343c2df85e710ee21e47498831039200041d140c5875a023e03b84bb19ca357c0478db103de36bc03b800508220892047cce500ee01a431080050b8e1ac40478237195606145c98e59085a3bfc3a8868f0ef638947988e02811f357c002804d00ee01a40628d0f03c236bc208808f1a7a089c5e8802101fe02d43db87b30fc639c40da85792589089e6af80c51a1e0784208842b005636a443988130fbe0f44a248bf502124392047c0691b5e01dc0268d5f000a10448bc8bd1004203fc05a87b70fc61e7c0478bf5018a343c0f094be818b171ca64408f95f22bf40279263018a2e74687875703c221cc6d480311d623a7a034cdaf00ee01346af8db50d4601a411b84bb005e16c40df81df03f2343c0478d3d07a6187c1f3408f8b6200bc0df81f91a1e4a4c6d8917917a203fc8848bf5087a1bd2034cdaf1abe36d43518077009a00142088069044e36c41388d3d0c3e023c215921f1b52077c0fc83d90b2a13ec68742719b6a01a411386c100ee36bc6af86a304b22512113cdaf00ee01346af8005082230cc9498d3d04e2023e30f8bd1247603fc045808f0ff101a66d780771abe00142088ce500d236c40f7822584ee2f4421580f9a2fe36a2034cce51b5e357c6da86a3044a2fd407c806919aa343a112cdaf1abe36d43518077009a001420882251a1e07841138bd1085645e46d48d3d10260f443874227804203fc74a80b4844b031402642078116385c05940c5840e23ba03bc04d1abe00142088db3018a0ee46d886a71b5e1b0c03b8bd1049203fc1128db50c72343c84d8bf511b6043c64a42258b2227c424088870006023e3dc80b080ef36bc6d983b91b6216446af86a7018a0134002841100ee18e468781e90b7e0efc113822517ea34f412b8e5880ef0ee43618daf1abe36cc6d886a7018a01346da861b011e08dc67180771a1e07a41f3cc37079332b45fa40779b6a36bc00281f9299601da047cdb31b6a186c1dc86c31b5e357c6d886a7009a03140028411011e27c408488810f4a216440283c91a1e07a4675885f08c60a5a1e4c02f03f24c521e3ce911b510efe11b8f1919c50ee606283ada7c201321cece6729b909de07f80211bea321a062cd5f018a1b0c6d98daf0d52256a112c61d22da5042062cdb31abe36bc3548ce5048e16740268005082203145e8827f086603fc0109231016a12042a587bb1b6a10d43d284090c82187472b8d3c818b36cc6af8daf0d52013400290cd19ca091c2ce841100d2343c0f080c51b6a089c5fa82251a7a18743208881110a39c43f189ed00063992112c2251cb1089e35480f920ba0a5c444923e844b001405f804d04364c52062c1e1048e1674a0c8881110a3a4c3f1926700023992047cdb51b5e001403bcbf51ff619a2034d13f009b357c002841116d201a403b808f046e36bc08080c517a20efc313804d1b6207cc1ef81631dc22fd20b1c01701124f6451e80ac809b2da40028d5f00d201dc04782371b5e03145e88017077e04042088af715f6176c0b18d0f008a079c1128db50d622e4c72c8bf50242022405687b70f661e7c3d687bd009a0714a1180d321e2118422f88fd204223ea112c005018a2f4400b810108221a1c3f587b5015a021c73e41638c4e16c40fd8a22818b0404215921f1b52077c00e83db294e36c43558595089e07dc687408f80ee01a45b48d5f000a10446d78101011e2f4400b80b50f6e1ecc3d68e71018a058c6d881f307be508c538804517ea343c0fb925682c7001403480771abe2da40478bd1002e10446d78101016a1edc3cf87b31ce203140b18d3d247615ec1128d0f008a079c0e442258d62171c3108d0d03f63ae40edce250d1d058e03b80690287096449b40c597a236d43788db51abe2da46d7810104b244245fa81211ff610f4473408f96d236bc0808005082210ac138921f1b520f6c04783f91279023e00e81df03f6343c022806d0f521eac7498831074615dc0e4407780d22da46af8005082236cc03b8bd1002e092407d80b50f6e1eec43d87a51b5e10cc354923f011e36c42c881f324f1023e01e94e280ef36cc0348d5f00ee08dc6718f191b6a416c6d4859b16d2001420894a71b6207cc03ed3f71fba4e840ed4077926e357c5b48daf0202001405f88ca80d32da46af80050822339400d81ed00d201dc5e88cab0bfa03ec6d480b50b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13403481ff17a200846d9824b03be171c35a84111c7202645fa8e250092022430980b30b521edc0948da8813338e42028f170222013c04c82b701c610d41cc8df884030014026806900ee343c0ff8bd10b8e1ad46d9820119ca16ac1068a47049a34f4112827196d20fc42194225800a10440228017044a1edc128424d849a18b451142518116090c059422587a21eb4a118dae84030014026806900ee343c0ff8bd10b8e1ad46d98411049600848ff87e50f72089c05a8d3d1c7236146d7843301fa48c45b441ff8b8e1ad46d984112546339403e8d3d0c3a09040ff81df03c62da41128bf50092023477387f7025208046d44129805204a2112c11714a507fe9518ce500fa34f412085c70d6a07fc5fa94490fbe53044398b691b520864100c3f114bd07fe35a810d042e0adc07cc399217501f6316808e80ef01a42e3804d0d6a001457c8afd04024a340ec805f00ba18442c1868f080a493a034c04d000a10446da807700d2259c5b4807d1b6203e468781eb03fe2f4417a801725061fac3da8daf01fa02b20ffc5bb16d210442158daf1b524fdc34f859529ce3f7207cc07d1b62013403b806912ce2da413281f5243e398c5e88da927ee0bd42ca879b1b5d01f6026807700d20994a1d406980ee36d4026800519ca01a403e8db101f2343c0ff8bf5249a34f411f8bd1085607246d78da9106a1a7c1ec887d29bd07fe672807d1b6203e468781e500ee36d40268005082249ac3f587b5106207245e882f5004209c405641c98b2e10442158daf1b5200a43ac40f99b6a01f46d885bb19ca165c0348077009a001420880f91a7a08fc5e8842b1b5e36a434f802907b20e8c417883510b221f426785e717ea089414c40f980fa01a467281c900ee36d4026924d17ea45e48a38bd101a607fc78685d708ae36bc21e81b31251034e6d8800508222da414c80ef02c60f7c6d7407d80d233940e480771b6a013400284110d6e01f468780d31a7a08fc5e8842b1b5e36a407c8b690432094207cc5a30052078c02283db27a6499a069c005009a01dc67281c900d201f46878db5082249345fa804901f22f4417a802104e202b43d987bd01a610f46d7427181e636ba07cd17900ed01f62d286b71b6a10447768fbf17ea0f4403e8d3d047e02345e8842b1b5e36a421e80290b460e8c41787bd018a2c2c5b440c5808603dc069407d9dea173410085a50d6e189c95f8f8d0b1a4a74798900e80d3339403b8005082201a46d88597018a34f403e8d0f03ca03e45e882272346492207cc411085603e46d7407d80ee04ec5b48db50c3e07240268005082201f4112802b022e2234060413b800a104465b87e50f7220d41138fdd0275031667280691b62165c0e480771b6a0134002924d17ea031468781e524d61fac3f08873249204ee6d4842b17a103166728db10b2e001420891791cfa2f44007800b0026021c01080b30f6e1f8c0da81df03aa0b940a093f880d333940e480771b6a013400284110d6e01a469e861f018a077c09d8d0f03c62da4128807d97a20bd403e4251822e0aca09dc0770b4a013435b8db5000a10447768fbf17ea0f4477787f70ff2399c3dc822717a210ac6d480290b460e8a062cd3d1b6a280410c820116d2343c193928317a21fac21587e110e636a2034c04d00ee33946da8005082249345fa806915a2343c02480c517a20bd401080b30f661ef46d7843d01e6034a094ce67074e1e7424581290276430c61a4069800a01dc67281c9009a1adc3138f8d0a9e49345fa85a51b6a2bf45b4801b00d22f4474e87b70f3e09440f18d0f257e17345928e7c84a328049358c8a839301dc6da804d000a104411b826b04a62f4469e82f50c3e01f64ff822680ef01346d98077046e01f40e48d3d0482336467241c9846e33646d98ce5049603145e8407d80ee08dc6da8db3009a00142088b690392094469e824317a200d49518db10b221a64138807d04ef077c0dd4271a54636c473181f51b5e343c1ef8b3684a32da46d9804d000a104421c8d0f04a236c42c881eb00fa398c104804c84a350ec02641c996d201dc11b8db51b66186c0268005082233942ce824b17a2072468781e304e236c434c807d04a236bc61b8bf484e3078c02682171239094601b8f00839336cc03b8ce5048234f412582371b6a013400281c91b621a641288bf51b5e3fec35c866880fb2da403e8da884a32f4404982310b0e07f474b41c980ee08dc6d982411a7a092c5e88093009a08c42c38db5000a3bb41008bf503b24bfc6d7843d12a901de6da8db30c360134002841100ee36c42dd869913e222044428e7110b2399c0e4825116d209c469e8eef24e619ec5fa808b0876013c2018bd084e3082ca43824d0b6a16dc6db8da91d42383461a4251839236d4002841113e2221c3dc88851cce22047498fdd1b5209444168d0e84a30134002841103ea10e47318d3d04c62f440458017016507266da8005082227c444387b9110a1f8c4408e711d2601346728cb716d2072469e8eef17ea089c5e882251a1e0794a07422780423b0a112c1ff009e100c9cf86308393001420889f1110a1f8c6728cb716d2221c3dc88811d2601340e48d0f03ca47fc9358bd117ea094465641c999ca32dc5b4804d000a10440ff8f0f15a6023c5e88021016602245fa82e5257a4fe2047c25122ad) (ReplayFast.packedGroup 6 0x4334219840724620eec06986b88bfb177c81d443d8a8210f22f4c2951e49173e27987050c6a1b7c828438392e2173c1c143a18742257a2e7c151202d0e8634b83a0803300644f145c588c23ef22e1c42f04e610c22bdc57b13bd169622584328b4717744544591922a4bec4c1457b94ae27822bbc9e1130a0d6448b45338b06463a28aca3f14810c463a483108a2713cc602434f936a245c1a7897089f74d3c4118f4d25a513864ec89b325b627221c1c8dd070625c20b6c7411eb205b448244cf82da240a258c28b052a23221d0c37d03923c144a541838c6e3d345f7881f1e9a4d8a0b6c35302d905be31b8e4682db0d6c283860280330d4c0a792d71e520e04258870b0e1a141c289851502da05bc4108823104a2d4c72793bb0306207c7d89371138619d433b8167019a010c00c8e211ff61e844d483a1136d13365248fe512f512ee7f28f57120d12064d58fe512f1119e7d8884308ce273a235c8e11fca233a233c6df027e27d222ec7410e0a412a22bcfab12ad11567d58910889f150c7a9443d8a86291221cc9e31eae2462213c3531205104e47088df1f5623aa201c06b134d0fee0458178874b188477d42f185e228ba00ec01d07490fb60848fde87d304cc1624041932201021f3d0470da237fa1e4c4f90dd21cf20b9c15502e50eb601783ac805700ac2ec43c78bb23cc2024c02d00910efe01781c08007000c93943b98b9a484a1d6d25523e10e9e42e84ce846308dc11843a38c8615e43234331a982011494842578126095c8af43258a6a0c9404e869285eb1d2c8dd42b5a8921f7a159c02f26050a6e29092c2853304c46974277837a06ec2c18fae84e313e427f8e7684d7147c3c042538a3e43b2128c38d05f630c2126c4ff010501f603e92f51d99089e07e8eea844b0194479420da30214ca105c5bf0b2e17948d59248840307540eb800f1cfd07fe2cb81f115ae32da0fcc4851b3907d603389aa83b718b471c92eb04690726453895a827739e46c28e76825316242e7945281fb1584a3240f7987e0672013ce67004d034e2c08694816b033c48140b38dfe131470c40b191f224ca044c035007a10da043c0b1000602d203bc73d0e2e0c02034ce1b0f2a48040dc93d0809b13342958790809341ac03d404194c62994530909d14cd00ae262873c805339c4a074005809a01a4024802912ce09942d88b69287636c400281df03d606fc687800924f900160268069009200a4132943b1b62259c5b48005082200ac5e882f5002e010468780451b5e03f41ef80ad147a01b2015c209243d00a6034804d00921acc002841115f22bf4672807703be02245b492811a1e07946d885a5288e3ae471583d107e60fc439a8daf1b52137404380290b460e8c69e88370f7600ac5e88099847e089a015c02b022e5252044cce50c421acc03181e3053217a468785c71dda076a03bcce5009201a40268005082201dc5b48daf010e34f40448bd1004208fc11387b70fc606d443985971b5236c410c83f11d7102269408d0f19ca09ac08b808917ea02646d885bf0392452c72840998d660864159408984d632b2043c04900d201340028af915fa094c92691791cfa02245fa8bd1010e153c21380f3172636a41aa8db08113188435982531dee08bc3a8875729ae19aa03bcce500d2013402486b3000a104403180771a1e01146d780891a7a02645e8823f044e04ec3db8db10f5a16942e3942307a2511204cc04500361acc208842b04d636a42d183db074620dc3d8806d01da32541cc82b481130124034804d000a2be457e8253249a45e473e914717ea2f4404e80d30b4a171c86b8b9280ef01a4024804d000a174ca6c8405249e07f40ec404980d2013400284111b6601246d8859100ee2f4404c80b303be02245b48daf08661a942db8e63290e4cc411b8a091a7902ce04c8005009a01a46d980491b6201dc2c8841101122da4940820b005e343c2df8daf08661a942db8e63290e08dc69e861d1d5e19045fa88850222013c43d807f07a2179a044c0491b6202cc6878005009a01a46d9807717a2005c208812917ea022407780f7015904a60268069000a36cc0248db100ee2f4400b8099082221a469e825101ef1edc3cf882c8167001402680691b6601246d8807717a202640fa925708722fd469e808d01de0cc41e34099809236c4034804d19ca026414c81e512850266002804d00d236cc0248db100ee2f44010824b082247fc3f287b9016602d40448bf51b5e03f45b48c95009e433462e407780ee339401a826304ee01dc67282630b2202645b481172502082c6878e631b520acc34b8daf07b252441e4409980ee339413184110082343c6d78cc110f220c41048fdd1cc636a2020c0630ba607d492b81d91cc62fd40208da927ee3f7400e88370f6201b407b8dae80ef01f469e861d0822090403b8b692502343c0f292811a1e16fc03e8d3d048218742c88eaf17ea36bc3528641110a1f8c7328025257a30d203bc591082232dc3f387a514561902024cdb300d2013400286b50b8e01dc68781ff17a208040248a4704e2013403481df0b56093469e824301160014208801703f1012610081df000a013403480771a1e07fc5e886b51b661044672824b03c62da40248d3d04fa187411387b31ce23b9c5fa81110565012603b8d0f040233940f18b69000a)) (q (ReplayFast.packedGroup 6 0x41e446a933511c102ce0b28067006e02cca5c88d511c2520c46f85430e0a3c8c457912081670594033803712ae1be40b480b302c2278a059d3c112ae1c140599187136d05a64708fab11bd059601b816502d215247e988ab0306292496d89ce83071c140c1898d230e255a0c1c705030606240a792d68313242c801891083073d5c486416982ca05a445582de82c31b6c0b0416580ce00dc465940b034219cc2b9833f28da46f40b28a49139e400c4d54165a8160684339857302ca0684339845682cb26a44f189b725962732059c9570db2139421e8f23116a214c8f3848e80cf02cc6d6806681c3303ca218ca880cf019c4ae40a793be0e548db4067816603b401b806701c20cec1ca8f2f028a031c49b895709be029c36f813f101e2e141c981b10ee22dfa070c95701c21be44f186d902c305141b68c5081c3255c382918700cf00dc52280b301da03842a48395028a38fc36f89b9133a04fc2ab870500ce05940a8941312d1038601b89b9006e291452b89b6816702cc4cb80e101672574059803702c21334455903d09022fac4e78fe512fd0586059833e820b060c54140b38166265c05980e1806e263496d887081672574059803701c213ec4a940e181660a540768037070e209c3e2895f0a920ce40638937020a3f4c070899c820b03b423a80a717320414182925b034d02ce05988ab139615ec01b89b5207a2fac4d340b3806e058427980b314924b6c45589ce82c300dc0c48339126e058414483871156119c4124189936e4b6c45589cc82c303b401b855b068a031c49b85490ea20a241c38825104e210c3e28161014e2a7c5e28b99060a0c2410a81fd0412069c80081df16422eb40bb80cd257204145f0821717520114237926717b64964a6f41619156467452240b3915610f422e4037806e386427e895c806f062401b8e1909fa132426391b9034206944558161067a199c05f843304d6384c4f984070b661bec2c481f50706255c24180b2870712ec1c141f59c823c7c0fa868e870726244e78c011235058601b88ab028a062470c84df098e13048dc81a1034a151c8389457126e05844ab8909131604fc36f8559029e05943828709271105863a883831fce43741a383171fe60584895895682c346fc4858911120a0584487438387060e447ab89ce87231b7c28b89608707244448d813f0dbe0e442e78c5105020a2c33a87710d7e2452059d1b903420694484814f0ab241c44c589771c32137c25a899b252a1c143a487d70fba12fc46183c10f1602cc4c741f58b7a4d5a0c4c0371c3213f48dc81a1115606244e589df26ce245a0c4c0372372069419f8e1909fa131c26081a11156151c83881f505be3f9c3ab90dd068e0c5c7f9818912ad0b7e4ab85410db20b7c0a790d885bf115448d41f5a30605a2059c6750165062636c8189131e25944c585552122453a0c4d0b10a0105a621c894e81c3019c27880e082c31c242aa925c81bf516c19f40378a8e407c01b40db932a2f1c4ee40d38eaa35f2060c2ed210e215201bc037072a46e201bc54720e2156c06d8037018202cc2028e191fc622aca6784c1098a131c711819103123f4484f8890818300dc06d90710182263c4c588d1132e265416f846310ae019c41e884113361e9c82c8f6512c9030606094bd01b503064558547006e036c83880c101a6236c46e88d311ae17742308dcf0a1a11aa069ce1909be41c44a8806701a627644c280df13c241641c140df8e9217a2069c0d320b227040e48c4f06fe26fc4e48a33104215541e0848318b5034e51d80d308f620f42e240c19c32137c263803701b641c48719457126e257406088db11a6235c47084b10d5d03060a282890182034c23180df027e311206fc9c9107a273a069c9bf199e2712060c9a71356268436f8390806f036c2a390711c32196c8dc84c509ea533c0698405226a419471186d7006e037c13380c081a7253c4ae80db01a646e4a67816119fa11aa0b0c0db2372533c67e80d31c3213d4838848102d23f940b0897e82d3019c70c84f50cb641c44e28463028a0db459580830b3e433a0b0d07109020584474838082c3019c32d8821104a3db44218fb12812058425e90d3209a1b4c24685db20220f8c35c873f08c619d43c189c481a746e4a678e1909ea137c26384c10cb6151c83894312452438c3a889370812403436980d3028a05a447088d311d61c1409f8c45092a0f6c5984169828a0a241c889ab06da27140fa84631655034e0b480d285bf262c4688997131e26542d1890881c311ec9a783e50bba12e441240db81b646e470c81a7098e438c19f40db81b6266c06d88ab12ae295c4cc40db8a8e41c42ad83bb082602cc2028e191fc622ac26084c5034e388c070922103220724a6b8ead01b638bc555875d0d1a2d141d294cd173a0c2c191831f0b7208dc2e1826f04e635846ab8d2d178a340c874886b01160b7c9f245e993b2261446e8679069a17a22e2c9ab13c223844e289dd10ae52244204413a0e20eec45585c50826180a2e2c60b00c6104c4d589e111c2273c4e289dd0b8a4cba209c60b082615ee2bd89ca88271c142098fab13920f944d0460b93b6277c4f189a911be20f44e143bb877622ac83883450612197c4518aaa8c0726ac47087c713890eee83888ab0a8e0d1432f8309053e192436b40d3886a) (ReplayFast.packedGroup 6 0x1c14890445d88ba25821b6c95908ba0db417d8463920625848aa894a86db0f0448e845d12be118c150836d122e3ffc48d436d88da14f44f088f5087a470c36d87cd06da018c43289ab108613dc89c872713ba176c0f981eb0d861b047a88e451a0511b67ff895c88cf24d44809155123d118e23189d313be2374233891688c72564231891b1ffe2462231c95f09d614f49bc88651086118c36d87a288c7118c470407595a64aaa038c07500e2055c00a82bf05ed003e007800b260911ae526895088bb3f9c22e44678a7a118e032843c88bb3cf4221c307078305ac45582f905fe110ca1b83c128ae1b4c4ac895d237a115e2758729114a3e242b484558a76254a1e2c905122a246438486db0a7a4fa43928b3f08ca242c486890f09ee0f14613444388860bfc4ae444385f225644a5857f12bd0f061e0816a887b13b40a787d123850eae217917908610ea61d48f9106b61ba41d5415389da054a21cd4a90be9108e1528f6a883f205413f4417802a3b1444c44138aca11dc2f08866880311f480a43e599c234da1f1c6991ad50f3638a906e8793131c38c8ef2878315347d343bb8c5e14245cf82c322e50ede70282ca815306140548caa876b15346ff8c110b190e962428d9e87430da4875819f1f96501c17682ad1bf2421c624819b1f460c1c42a871901aa47b48ec92e90e62107a1cfc39f09b205545d8439f81ba3a9c59943918a9e22f42658ff2870f043c0d743838b52293a1bfc36921d5082e0f2820a82c703bc0b142078476081a1bec2a51f850d6e27f938286a71c441e4434f8212294a1a0c01910fd09d6215827485bf0bec5d3429580de41b2147c75b1c15026e268809a851313dc824416d86a605b2112c429084507f611b8a6d14b22e3a0faca1b2466354490e41a7a4664b8450d4189975e2f0c6c44187846e0d020c1d309245a26e469289aa830322b481b88b482df2ee41258cc282db208425b8e4f1eda141c282878482d34bec48c4165a70225520b0c1ab1931054e29e89fc8253121427c8ee2820f13e439e40cf80322562060c62f0339029e2cc8ca480cf08ec6a5403785da295200cc03700ce00640b094b90181019e0339021129e029c00c803700ce0c1430c8feb068e240c4ae88ab1e4e44ac4bf40a7a3060062033c10700ce054c4af88ab1e92255a033c33f003200dc44a8902806f006403380a7006e033c09482ed210e44b40b089df122e26147aa897082c30e2487540cf866a3cf44a34037814e033c01b40f19fa6269a067d02112b900de46580370032029c19f80f11fce0bb4067895302c243ac88583470cea07244a7837f104e224c4af86ad12b505864cb89df069e2762067c0a7020e00dc00c82ed0886254c0b280cf02a625744aa871302c1059600c833f006e03c448141618802436a083c01908da0cfa078cfe728b60f344ef89710a8a05447a489ca814f019c00c82ed014e44b4843812901e2041c46f88cf118a1f6c4664129867624da083c01905da029c843912d006e03c4083812912961c240b081651452257a0b2c9190a8613cc7a541618e12260c4c386370a861b6c2894129806e0064053912d05da421c0788107088604a40b08165019e061a0b2d12d12050586078894c82530bb48968443210e25cc482896312d6150c0b887470301041e4db897b121a1f6c4b440f1814e019c19a8936814f029c19f94bd014e0cfc00c872319f9029e9b4801880cf08dc0788067067a0d0c3af8549072a2cbc05340f1846e0064176872300ce0cf41a19087280603a2033c01900ce3cec26383950ae9019e4a78019046e00dc1be8345067a15241e694bc8033019c8518395003102168008a208033019c8108961129e00dc0338085020e254c0948019115605b44b98919139a451407886d3233226a2094c1070252006626780188253019c27e8717006e041c4a9856d115614dc0948a5706b62442094c9cd12320d4c3e580f10da641844d44107810a46a403341058272129c4c84103869a1d2409f8b52810b019c810808481e313c40b440db81e22c82059cb6d1642106c5bb408592c2253c0598067006e02140d386732362036c0b281608033276c00c891881b71c5c33984fd23620bf4041945502522cf464e822514ae2392042c0b300ce021408183a101b6276a081c33f2002033417e810311be236c463816f200e4d7a081c103125e24cc09484750209040e147806502060e1c41188271e9a1f140838475082e10643b289da825324cc52b892a810b021446f8a57115623aa042c345067e02cc0338085025222ac0b2c1651eb21d044e68beb135105964b98a5712d904a603384fd006e3f4c303854506020a7c45186c30d821f6432681290d2902160bb803702b640041b582fd010a020c0b288ab0e2e13f4a2a91e716d905960328228810b1c5c27e855b1fa6181c28d851f0a8a1cf49ad80851eea3edc19982c122c64edc85785b304ce534a0b0c8df1f522332059c03712a5019e01b8067016623740b2816082d314fc09f839f1c6645d20b2c5491fa622ac4d389b51396051409f839f1882449488283b5076e4d646288c190b0a00343bb82d10ea20b2c6174161936a277c2a189e102c24f04a5c89a713960e7c27186e31eba123a0b0c9df0a8627844cb857b06b619cc0d0891681670594033803701660e5433989570a92))) (q (q (ReplayFast.packedGroup 6 0x2d41b2815b0ac2003c06082278cba1de45a78a0307760672060c05901b602d40ef830702b60cec06088d913a2275c03284f30bbe0a4c6ba8ae716be11a4909861707e61c844de40c181b6232c11387050181089e4ee8335044d03064ad84eb0bbe40e49d540b592ba036c0d481df060e016419d80c107360bac05a865d0ef2097e0ef8c8918d64b8c0f382b3167902d60d480b5122623641b189d6816b097c382832d200a0d7c05a8914865b4bec462425f91c2277419a80b48183077c18380db00b20cec0078989130a26044678ff712ae1534196836502b6097c32e94670ef22d3c0608a0284bf097c4c1432d930226144c481a9120e0d3c56c83470add036e02c907301d231d41c680db0bea05144ab836d00b7016c196436d8cba1bb49f6432d827e300a13fc01904fd036e50880da80b30164007832d05f60e3c1cc857112ae257c0ef848306d90ed648d8f5512e90ebe48d881712090e3e1d78059065a13f417d80190ab6077c00784b7076a0e3c07c8b66876b00643b3436d86da233a1d7c059065a0bec007912d21d60d1c1c7857112ae25344af836d1c223d04482436d9e822332196c059065a0e644ae867312ae006437c8d3a86c743d40a7930086c32844183432d865a01621afc8c5052624521a7c985119e26244c189070e0a36e219ac8e105262772196c01901b6284423a827f86ca207207cc0c31295016607c805884bf0a4c113c47d1ad908368de86008347068c46741d393c6205c4b941a3930a261c4b1840113050166007805912b20bec073c94d12be414c4ae40b588fa320a02cc959001e016406d81a3071e53142a983690d0a039c05a8bec8347036c00781df21d6118c2b0894b018631dc56984b716d613fc10640db83be0c1a061c94d06ae258202cc05900b63382038c91313aa25bc4c087db13a5016602d8d36807f022c9f2400f8782036c17d8059066a068c150835f007e003ca1b893101861b4c113892d126a1c1422b403f834a0e6a007c3350782068c02c82a1000e030c06d8dab06be0bec11386d304fe0e6c4ac854d001e4c0ca2683af120612f41a7400f8a9a50c499486eb1bfe12143a8800f00e2097c481834f00c629e443582e50bae074c178832d0932125c01f8eb0869f115421e425f822a097c894886a80e30ee4038861684ff255c7a38958844f515c0d140db80b2068c22180db034a3ce206dd18512ae32044ac91bf01b637da0afc14501c101c6038825881cb114422983cb1e2d036e27388651f624562061c33503463e9c2a68145168e255a04dcf09258d016e02d895a80b301641cc878880b3068c02c82fb0186026c2a494310cc622ac1af833502bd026e072805906be0cd41cd81a328ae030c3a882fb0352477419686cb01361974a33854d0df64574361409b80b2068c3a8833506be0cb417282e90d960cbc11583c105f624c40ad90010ac250dc06d84850a9a026c1da40db81b6255a072c0e51156089a12cc495091e4ff46e5422783460cd402c835f01ca1524a18866301860bec0afc1450df60b04194825927f1039602c835f066a0e6c0d1945701860bec3a883c1035247742b0900102b60cbc196822b0d960ba417280e5090a15341da946701371d1404d8c7f0bb1039636590770df64574331886b069e09fa061c05905f60d7c0d18751286e0f0419a90f7145a2c9c7d38779065e0cb42a4854d04b20b944ab80c301c724c406dc9351fee24b2061c779028a030c02d84e08187123c714868880b70a4c465405981f2068c3a883c1066a01647b4865d28ce28b402d800d1db63fa41b0836280b74c0c20f405980b20f0448e405983461d441e0833501b60164071856102ee0d84183832f065a46149da839b028a0634072805b001a0b2476d85850b121b343bc825904be21ac75d803e80b70f0406d80e306c20c1c0d18751066a05dc196839b031a03949da91ad065e4fbc02c80c300b6057c331825910d61cdc39d87351f4e1464713415f8ef24c0c13f405ba76a158402c8bcd1f6e0b2402d85850d9a0704760822681cb4ed404194e501ca13fc7ba800d18e1038e19a83c101b64fbc02c81a3286e4b6407180e700b6515c06193b904560c1c81081a902be0db419a86e127950db639b8733078d036e0d1875107820cd41b1856102ee0d847a190bd1c0a0c1c197832d099205348c28edb12ae1de412c825f11960db425a806501b50db6031906712b10d8e22181a306c60e3c8c284ba82bf535c93b875104563c5c7d685d1185a09640e087790efa002400687390a36057a1b1c1a3066a110c1cd90210351068e1b1836d03460cd41b090bb07350d8e1b684b9034a428c1b144bd80d625421b1c33506da12e415081a506c652e44ab895f12c23eac4ae44b98782247425c82fb06da3c5423ac8cb1206257c0a7896108ea257225dc957028a04fc60744b986da22ac4ab91bf1e92257a25bc1d7253a4c9c2c087151b4912d62478ae7264d12c65bd8b6d091a2cc224ac48f169207845a8448f96be4ff46694483890624cc8be891e8907257c032940489033f5486e40e3a7de038a23dc585059111d69638f0908dd07560eb81d50b120044164445d80ea21ac55e8055a92a015403d436d92b211741b6895f01f20f0448e836105f60cd44a584ed26da21947d88c911196067c1cd445d88ba11b6236895e88df) (ReplayFast.packedGroup 6 0x416c7c54165928e3ffc4a4415398c632941258b98829f003c49b414b8e82054a080ca1325f6279a078c0bf0a960ea2073c92708e224ba06dc6e9201d030e29585250183172c82340b59c8608d2058cb1516061234553409b9bee218c2f690b480e313fc1e6405b919e238419688dc80b304fc170400f801e016405882ff02d60be406180072972016c03883a10136074c060814f041a02d204dc98512c6026c4c3407180e2039c08080f127d61c0a061c059016205aca5c800f0296067c06182f902d60bfc06d414b8b82052a0a7c971102e27820a5c00f016201640b594b905f20bfc150805b01b6052c4a681d3018202d4a5a80f907123f2c1628d8d041a48520a5c00f01620bfc17c805902d652e406d82ed06d23f2c3ca8fa3189237e40cd871d23b24c6490740db80e2039c06d810192e2124c4ef40db80e2036c078d05312e5039e4c289630afe261a061c33b00090306a5c89f8816b25bc7e489d28163016405881a500320a84a5a40b1923a256402c80b1000e02d406082fb018625844ad895d2456033427587050bbe1cb444d844502c9030e00780590162001c05a80c105f6030c19d80e701e2245497d89d881e3003c02c80070186016c07889170aee05c479f814f205a3c6c642853b02ce04e44ab89b51e3a100a078c7050bbe1cb481d889b114a3db47c494b723f6243c720890c81cf277448d89e11036255c2a683e1135613dc07388a522721b4c8ed8d172939039e2758f890f9e47ec9d892031371030e4c48983130a016c38285df0e5a226c4528f6d1f1247ec4bd8e4112fa11247bf40c1929602d402c80b106760a8400788a1018625344b08b95120502d64ac80b101d20d1c8399407001e253418380f1120604fc7d040b181620164150800f016a030417d837f03a61d1c2b094a512ae121427c8961102e247c07c9327213231da060c0b505f602c406081d301ce068c4b740e7875e14f479f83b4818302d484c90ea816b02c402c82a1060e02d40cf8365270228444ae895912be14f42758fef0c0222d43828f89138a060c41d40b5816202d44ef89d3122e14f41b08f3f13c102d60588361016a27544eb8883122502d6829816913c502c6007894c80b301648f480b481372624061905e80b302c402c809b125a0be44b7409b8162026c151800f09da030417f816b05f225c44b1905312e60cec32e854d144a1de4a3389750da61bcc0a540c18162026c1518059001e247c49082fb142224c449a90531fee24cc4ab833b0cba15343bc94670de60b9c8ea40b192b2026c151800f09da02c417f816b01ce0cec32e854d012e1de49a294670de6030416e82c70da60af440b8d5713c2238485c907b02023caa060c73f0da62614060898881cf02c417f800f01cd02c604d8059001e231c49080b1067619743bc86d302a211e449281a9280e205c49a41a985ba240423391231a5224c2058c00f12420b7449980b1035224d41ab8c4283530da4875830682971cfc060d1d519e617cc8b3409b816a0be44a580b505fe026c00780c11302274c0a594070347205c4eb414b9b16244a060c0b505fe016c04d816b0a9a0be4007814b0182068c4ec88170cfe2784a0389168347362c2a6881723ea06a4a0389dd034626aa0d4d1f5122a242c0d1cdf109ee1d8a060c8dd0182362c47094071189052e4c288cf13064eac1f08865051225e205ac0591239026e007805901360bfc17c80b502960d9c4b9414b801e016404d82ff05f202d402d816b02a2052c4ef89d311ba276429e83c31f0223dc4d386d31f2226d20a5c00f00b2054404d82ff05f202d402d816b0e1242dc06d814b13aa275c36d93851e960bb4624889d0a6e20241e4813905b1052e0a890b7057a4fac4f1836923be13bc64740db80e2362c1e240b58346260204dc8c7124224cc496892f0e8e414c2768df112623e0447b94a510ca0bec369892712ae3ec448f8f91045242b202dc4ed09e6274a02cc0590136408402d805901360cec0ef800f054619743bc87370e721ccc50186bb0c5a1a4c95a800b23e1016e02c809b01e20bec06d800f00b60e341cc80b481e30cec4ab848509f215343779237094e025c3bd877923b200ec6ff85250cce44c409683cc816b03e42458145027e302202dc05901b6026c17d8227001e02d419d81df00b606a42b080f10916051409f80c102961f24408827f176628ca13fc2931855089e19d89d711c225d44ee8c73276626e429c8667277a255a02dc0590676026c1cd800f01b60bec1bd918d00b6026c17d80590676077c078c957090a13e42a686ef246e129c04b877b0ef247645a08e91007637fc3a781551f5a172422e405b8916051402d40c1902e233205ac981119e260c4b184ed19223ecc9d5409b81360a0402c833b1a6d026e06d805903be003c18380b50a9209fc04d89e1130a237448b814f21ea1f5c7d8940901e1026e0ef830700b202d413f80db0676003c060865d068240f43bc873f0da6089c159809b09e633cc33a86be8137246c4d5814f01364daa159c8e1118a234c27985e325d9089e4c48907209e25e2060c1df060e09fc2a4834f01820acc03292fb06be089a159c1df066a0194113cb5f1fa6020a060c8db11c2231427985fc816b077c18380590676003c05a8365018223740ad856103be458411389d88183016419d81df060e)) (q (ReplayFast.packedGroup 6 0x8dc112437d86fa24da13bc23704ed0f9e1f38936840308dc10042f585ea24da27fc237127113f611b90c889f733fc49b44f7982a24da27acae1126d13ce329893689e308dc73e44ef914624da274c9f3126d13968dd893689c708dc85244e1846e148a26ac237155d133e11b84d4897f08dc9b244bd846e2b9225dc237184108be11b822e8973390449b44b793ca24da119c237046512d611b8eca895f08dca7c449ba5de24da24bc2371c19125611b8fb88927332449b448f846e1bf2246c2371e05120e11b90fa88fb08dc7694479846e23b223ac2371df911bea2b893688d308dca1d4467846e485a231c2372285117611b8f8288af08dc9f34455846e4f42224c237228d0ec611b83b0888708dc4f4443d9c0224da20fc237260d103e11b932c881308dc77b4403846e2972200c2371ac50fce11b92cc87c708dc94943e1846e34fa1e4c23724310f1e11b8e58878b08dc72b43c3846e48321e0c2371fe10eee11b8f9c877308dc78543b5846e398a1d7c2371cbd0ea611b8e5a8743194449b439b846e37aa137c26f126d09961328936836f06dc49b41c3846e070a134c269126d0986130893684e709cc49b426d84da24da19cc339126d096e12d893684c7098c49b426784ce24da12ec25d126d095612a8936845708ac49b424f849e24da0dec237037906fe11b81be837708dc0dd42af846e0aba158c237056108b611b822c871f193449b42a5854a24da14fc29f126d0e2e32f8936870308dc337437f846e19c2064c237019109e613c893686f7198c49b41b9837224da1b6c659126d0d0e11b8342868b08dc1a2433d846e0cf214ec29d126d02de05b8936817702ec49b4367a1ee24da1b2c667126d0d8e0ad935a817f02fc49b400f801e089c63743599cc6483449c8358844f0e4c1ca833706c6003c113893686c7003c49b920d12724a9439742859dee4f1c3bb40c7801e012c00380c681cf1a5c7b98381125620a47c484e9124a3c7449380e70a7641fa014ce93005105c60b8828486c329ac912435f8c5a1632120c54b090a4e320b7d4b1275209040b7435d87120cca1acc253259901f6007807c86af05040a2803b2939025e2c58585001e025c338434f890a3a7c24d9320869316b49df43178abe469c18b84a286632b6c573823b153d0c3664c830d191d0a8e67c823f17c5078e1cb800f061e24da0d1cbdb19e208fc6a341658a964acc8f184aa80fb29b449b401b8036078c198404b80960e54007807d126e166469c8153801e24dc1c981a319110526590824916bd04066aa8bc9047634c207ccb811845012e0258395194901f6025800f126e0e54053800f020224dc025807d034e3e741ca831b029101f6025810118be03e41cb838b0032003c49b82a302a604347ec92e5001e24dc0b2807d014d059686f816514190b2e24f85508547012c00780c702a503e600782a7018e03e20fac00f126e0a8c537410180960404007893707260e545cb4101820203e20a4ccc518c60b3c9868c2a81f30e4c07c4101801e3b2a07cc1f50097003ca4b8ef7001e19bca598349059603e40078937292e006402582fb029206cc50c8101142d05261c9800f069248343378395126e1dc43ba8a6d081e05247518bff12ad012e0078349059603e433783950ee2525c52e82c70032012c007920d07122f721a4c2cb01f2003c33787710eea525c00c893707260e240b582f901d20d24207804b17410b2e07c800f0cde525c52e9407072a00644c089d7102e25bc1b28fcb059636f207cc00f0cde0d5c4ab80f91746416c1ca877101c103e6a4b800f1dee0d3c1ab9497001e297402d82c70cde05241c480e901f24d521abc00f0cde1dd43b88349292e27bc2078a59069f003c49b839303110d265d192ba868301c4798433b8e261c5c1ba43358cba24da196c4ed1ee10c4650e833e861f31ec631823f17310c1e6318c8f05a232a2178cccb24210b6606c883b002a0b8c09b42bd8a3e46220a9c00f126e07d41cb81528567106c52241f5801e07d449b42a3872e368a075c0eb04f709ec49b427d84fa334449b427f86923f1c15e8821105220647c4827f0ad10a86276936d10da20ac1c088651086218c7a6853d22421b6c7f6857f06b905460a8915882db05b484a4289a7f6318a143c53b05c10a161ac8311216509fe2838505061d038e14080e30305092e02f82f0845302e42048e12841b096c8ab41fd83fa359c6b7869b1ae107f60fe86a50d3e35da0fec3e31ad1060e65886a30d523762071c6a10d563742054cadd159d026e567929b1541016e04d895f029e016c0ad836502ca0be417d90730306001c1f285630152255c106828501c502a6140800f0a9a31b40548c631e4208e412381fd18f63bfc652418385f224741f2828712b5016e0b282f905f641cc02d82290306247202dc00700b60f94142891c845327742c889d88153003c1ca83990151089e63181b3123905960b282f9123a0cdc0078c6f25e624da106c8dd1fee23820b2c95f0137059404d895682d31d042574165801e0bec508816505f205a20e9d05b08661b0c2ff9142835312142a580bd26e505a650882fb02d206961ca800482d305a4276936d10ca210c00781a5198e526427b8b3d00d6100c23789aa834b4b940b441a384922e620cdc2431a59060e14383e482d324d47ff893082cf) (ReplayFast.packedGroup 6 0x1c6037895b00e219d44d7875480e32584072894f00e21d04037895b281a039408280cd09b2056c45e89590a7a25544a584ed08ca22da082d40d12b21d040bb893b0f0e23047c49196819b034c4ad80cd10c2465a066c7411eda1e1c1a3819d019a0374222895481a750344ac407180e2257a05cc69129ae3ab445e90650796141c2794071a81a01bc4ad819f0a9e1d7c03883650972041413080d31d2202e2069c071033e041413084b9017e0d94037895b0822048c0b1869101a5058e076816317be021c04587b31ce249cc41c416381da1a7430e869117c2021c04589fe824734b46a586a70422351a05cc0bf0ac2104421b85290a62048c05c8d2d1a961a9c34e8d47203a353205cc0ed010e1ecc738808b017227b46e341238a6214a45e28bdf0d4e1a745ed901d17c102e6076808700461eec3d280ad1af6081c41c40ad8b361912038c07100de256c0cf854f01ca03b4208828b171a001419e875102ee02e41c881231a5a2f145738d650486008c04592291af602b4203840f083e12bc3db8d6d185635fc8f9839c82472e344ad80ed286a11a4348875517c235346e48ddf16f2022c1a5410586ca02fc272827b04a60a74748407192b201bc4ad819f0a9e0394208899b00e2144439f874912ee05dc2378391171a08dc4c781df08ca02e4219840f083e0034017810525ee255c0ca8f6f09620f440b18bd8820b05dc3b8843f065e0dac76d40b9897612b480640718a9e03940378071171a08dc08280b9017a118c2568c3f09c216042c185ab1c2a1a2c091410592b62b044c781a108ca265c91b8105028a3112038c0711d2212da038c06f01ca067c0df84e908de12e405f83650a9e06dc0d089970dde01c40c08e7707fd06fe25c80bf06ca1d343a782530b6e3a4414e81a101d6265c3b585f704e23eb439e41a189d6266c4ad8515131e430423288bf118221247c491510ace255c28186050882262a0cfc06f033e12e412a895b0d22213a0cfc54f08922e341d540e580de0394348819f12b61d5465340e5833e01bc06e8405117a23fc07281730142143426c89fa832b255c4c9898f1316145488191508307060c4de84611345060e23b8465133d01c62a7806f0ac20d9425b80bf0972140411485b704d6256c2948407187e3eb41a080711c760d9c345826101c506064ad895712ee264c4cd898f0a723732080cd210202090c5dd412392b60cf40bb919b01c707f407186a7030501be0e9806f054a0e2c05f8121024601bc28c41259f5a07e2091c2130d8501be037865b02462e342194123971a01bc32d81d302460b9c2a79135085e101c25d938f038616042d586951a21048e2a7865b05560ed421982bd25423a643bf406f80de0aac1da8123024a466c90f829a824b01bc15681d305560ed421986b7068a2fd46d78db11b52238c5e8412380de0aac1da815902aa0f0c2d2406f83a601bc0cf8173024604941f181d3032901be4af81d3068a06fc173806f085a24ec1e48961014230fc0ca81a103022562050c0b902ea02820cac12303f6065490f83b50535060629e81810eca18cc671442d83a610b40d0900100de253c4ac844b92c2102c4a5442d82e6048c092922307c7014422541bf83a60b9c0df83e30a2510a6214842d08bf27544eb8fa912dd10b627683fd26da14f443188651e9a3ec43b290ad12e910a64c9899b1332263c4c584ed0e82117c2b543e383a60b9c0df81fb033e0f8c0bb86bf0c9616c42b0842d084a3f042f986c083f7048c05c81fa87c7074c17381bf00de0f8c05c81fb034225644af853d129a253c4b087d309da25749d1860921410f8e0e9812107c61b021fec9e3081625ca173c035005e04820dfc4fb037e16ac35e41fb82e60ff2037c2e700de1afc173806f017a47f405c867d04620d14671406f817a02e40e985610b6210b427d842500de1a047be850b1f3e121c28b85350022062c1fe406f89f630fc0fd806f1b0e1b02037c1d30a2e00440378061220e0ff20fdc1fb0d810b9e0e981210ac20b9c214849308660ed403c8e768927115c2044429889212142a584350c9610243ab822e85cf074c091819f068a048401780eb041e13ea0e9c0d505ce0e2c27881d30a9e10a40cf8345022610b41e9442985ce0e2c0e9842d0b6210a41558127005e070a214c2e707860e2a173c1d30a960b9c06c854f092610a40858113086603ac1da8e77078e4d32214c2e703a6152c2918429076a39dc29fc2ab1171148e06c81d30a9e0b9c2498433021a1afc1e38c9289270d141a18b8d033e30342d242e783a6152c2498e770cca14620e9c1d305ce1466748849285cf074c173800d09f60ed40df84330b56043436144fb8b6206fc1c542e783a6035406c8015089600f424983c30865074e28c82ab03a6084435e41d38a320aac17385190a46074c0dc82ab01ba1a54361850b27c2064427d41d38556074a291c0d501b218ac31485168a3303541c584f10cb60aac256841f005e049c0cf834507a5145e2b08c390a1b0054225850c8a27083c090450d807a10c2251cbcb170e0b4c5f143b39856355c1698d7e8483152c32b840511fe48d42ae8e35048206a41d9435989f2128a11bc23706b10a1611b8284808f08dc0234507846e3aca282c2371b41140652d893683a708dc0e940f181e224da0b3c23702cd108e2118936844b)))) (q (q (q (ReplayFast.packedGroup 6 0x4d0446b4169933626644c6899302d2263a110c14f00820cd419f41db8ac2056c16f836b067d07260cf812900820db419a825d029e447c0e9833f06660dac182419f84de0a240c5c019029e06aa094c26f034101be1b6849b1c6a1b42020c041025201bc12e826f04d2053c04c833f143a256c11481c9034216b40df86a3033e062c67b419f8c421a343489239079622f20c5ca37059e366209ec025059e34cc5e58d9501164a1464340998ee20682020c1290ac201bc13782690032053c0ed81af01320d1c171818f17160c4c0c594f1276a500c18085890d9a1b2c367833f06ea01e43ba8365094e442c8449451033e086c0dc813d0d5629444e48f73008104f66788c4b05aa378204cc019029e076c0d781290ac209a404c87710b5a41f41a48135067e3a140ce831f28b61cdc08780dd069e256c1fc93db0d220a8204cc019029e06bc076812900de0974137827304d201e40fc81d512b6253c148809918322e1c62885a10042022c94281b4813300640a7895909da06bc076826f04e604fc09e822119f22f8c04c84711bad088600c814f12b209bc139863305aa2ea404580ab0f6e1ecc44b8e710442088c18593a30af215f44e082950dc9075666181d51849076e094806f04de059406b41d585aa353a0b2d07d0d9604d45c58196825301bc13782690032053c0d58abb0512303c63182d519521dc42d683490d9604d419f8e85063e1cdc1a7816503b502e617281d480f3334c61582d51afd01be0a7828f00f201bc38b815b05fa05142b0812904de09a40a7829b039202e419f82591ec102e627c84850ee21dd48ed80b884b30bf412c90008537304c17e801905363d8480081af04b3043c12c891c80df01e40a7806f051d0a6e19f893b0ee2358417180fc80df05fc00c814f12b2253c4ae829506160ce44af8fff00dd0a564a7833f129a1db47f28f1312c10a3e4a7827181a6240a103c90101a6248a097c29b279d03f66698d7f05a2355a05cc3a106f63eb4138873c80f3053c0a28305060213e403c877106ca0dec1d092371f5a00ec873873c80f305140a7830509f202e419f8a6b003201e4290812f1d6205dc633802d035603f205cc14521c22d0c8ed854b261501e60a7833f0602077c0a2848509160c1412e826f04e609a400c8079051e06ac0d7856128b6256c14a85ad0942127c74684110172081c4d780910eaa33da14ac14f04ba09bc1398269052a04820b0c161057a0b446998bcb16ca0c9c68542bd9a9e2f8c68f832716f50a564ad8561067e00640c880dd0666469428f852f0c46060c2268358851f09bc07e830682c336641688de681fb053c182825d04de09cc1348737051501e60a2814f060a13e424283010f2e29ac1378019005a086c00a8353025a01e40d7903515760c1c1e685ad093e13cc74640798f2e29ac0168015025a053c180821b00c60cfc18281450c66006403c80fd0356043c14a856128b60c6421483a506b21474165845109ae041a07ec26f060e053c18080790f2e29ac0168015025a080c10d833f03be051418284f9090a09a400c85ad0e66128424f8161051e488c07e895b01ba3a3c9ed82a183063752147c14f060a1ccc19f830103be13e4245826f06f2318c64e8317082202420b0c25d04e600640a783331bfa058471a8e610ba231ac6dd828e85372b341688b14851f31ec5cc8c6b194e022ca778e8124e50a2e63d8b3d1732318c6448ca101f60fea13dc30d18f509c62e583e68133008404c426b83560a22103cb1d1aca350c6e4820717ad026604580990f6e1ecc3f18e71036a15e4111425395e62b3c1688b16848b1b2c9e44233803206aa114c7071855084e71a833283fb0bac18041fb8e3e0bda0d0c2f119b606846cd41f99b7e339c16a8c3a81af035c63141db8b5a48e4989895a83a705dc19f41bf99da31141678d90837333b46eb82d51889068616a8c2e833f09a41398120832b2ab455182cf1565060618d823282db34cc1688d4e81a73c9c0694105955a2ac41228a8681a7033c08280d31fce25320b1cdf710a24d1a069c0d31295050e3af833e82470ce44ea410582da2582072cd1f19660b4468540d3a2de033a066c1b904f101be00c895f12b20a844ae4037806e01c403785b10c423f548718072814330fc44c801480df00dc038806f0142034c1a2845d21d6153c06687770f2627dc2da83e10df5034e01b807101a6115ca2540d3814201c40728cbb1382369a050c03700e20dbc039c33d000900de01b8261000900de038803700e60dbc19f800480e701c41768f1320120c1201bc07100e641d401b407380de03344fb846f00e2034c17681b70f1e0dc427482c700e6036406a8191002a10f424481371d1e03f424c814480e701c406982ed09d20bd412a806f019a27dc2378371058e0d9405f80a108660484039807907ae04da069c07101a60dc418040d381a601bc066836500e21d2c2a780bf0ac23a4421b85290a62422438e879281a702fc03880d31d2210cc13781432895034e4a7895f020a01bc48e895b01a614f419f80bf04f613b4284926300de19d42b08291082625440ed84350866048428d936d07de21b41b1882b13820e12082c63301a6253427693a312bd03ae147822e81cb498c072810b022603aa072c0d910763f2c01e85a4819b101447f80710a9e1d2c1c881750a2d) (ReplayFast.packedGroup 6 0x406f813900820e2c19a826f04e618cc0a786d31c6206fc16d80091d6a202c10288b307f22ea46788b4919d21d8467683df082a29a2014c01d0006000406f8041066a1a5c12e826f04e6053c01481bf0e6e002475a81df05fa014c2e9803f807e330a029c49b03ba0d4c835403f97522d2467b808b01f6491a014c00301be053c0148a311d6900a602084f50006037c102810702890076000826f04d2334a001c01d00820cd40a7833f0006037c1398269003205140d781ab01da00fc014812d031a34bc090403f800201041b6838f04de053c27a8cf11d920c12014c25d0ac2000c000804104de09cc134814f00ba0c141b6838f029e0494014849b0dd201ba014c6970bde17446668ba5197a00a45648cee8007010419a8019029e000c02984f5007e06ac19f815b00bb0dac17b403f8006014c02085db01be0cd41378269029e0bf401f8abd10d632fc016833f028a1e5c1b084f901b6055c1e6849a807f000c0008041066a09741378273029e00fc19f40538006176c000825d04de09cc1348019029e0c240ef821d044200fc11981af021e400201fc30b05ba31546298b890b7e00fa00ec26f0002318a001c14f060a037c00e8a31000500a60ef8300803b000406f81390da60b6c40588b300820cd4319876112bd000e02084f51df100060298003000200a406f8041066a1a5c139814f01ca017400e830505e6073c037833e803b077c2cb872305fa07742dc81ff0bca21e43f09249003901761b6838f029e017c02e906b03a2073424d8305222e149409240e581be29ac020814f06121c8c001800100521a5c13481d90b7207fc0728b5d05a22d5a072c1ef1239000e00180df005a29ec029c0e505a2342c000805304e6058469540e580a6000413980e517c6058601485bf03de010434b814f190e082c3ef87231d26071c18240e5800209bc07240758fbe4922001c00300a70004137826901f9000e001800104e634aa00ecb1f05a22c6a004c2031d69000e01481ef01da00042cb825d004249243f287b90156022c0b6400180a6037c014800100820cd42cb826904e60e2c71880750fce216c0b086f90916000ca158d64800735941ec8d6c8003000402980df00820e2c71880290b2e0cd434b825d04e6007400485b9224e174c39185e510ee21e473887e1249206d45da800317a90026020801d0002014c06f838b1c62348c0148597071e097413981c902d200246a18bd71b82080c04580ff02f22db20e4cd4317ae022c9248edd24e500760008053008200a42cb833504ba21cc3f3885b003a16ec75592710e460f7489391e30d8a21d430f8b55031f080c786401d80a621cc3f288350002010406f8d2300520e3c19a81c90e46449c37c816909160024a15801d07b2063a0e4c05310e61f9c42d80010082037c69180290b2e0e3c34b85e50bd616e41ee83d902d200240c7c20316dd05a62af855d0d2a2c4a004c1d903ae002412540018082000419a836d223e053c182825d02d1000606f802904e601041c58e3100a600042cb81608003165c43b88791d261f844399249036a2eac0008e4a82c31c8c02086970bca16e424d86e9028904f60a7833e80eb21cc9248bc080a7010406f8d2300520974137826903de079468181ef03be0cd40a781bf1d6a01d4292852705d60ccc4f58ae28053037c020833504ba09a40a78029027a063c0ef80531a4605840df8eb480a7077c0e482d115da2bac6a98eb503da014c5b041c983be2c1c6b98b0903da3ad45b88053805a014c92a8308831f00a409e818f03920b446f041c9805204f46ca40098022002424c8146831f348c014813d01be010419a825d029e24740b0818f00be01740e8849b0d8e13740dfc73909321be20c7c14f04ba00a409e81611a46063c26384db05e6474a0c7c02900820db419a825d029e063c18881bf03ba0dcc89385d31ca906fe175850a831f053c12e8029027a05846918041066a07240df929f05d6077489385d70e7213740c78ca083932474101804106da0e3c19a869704ba09cc134931b1c6a174c6ef8d7516e62f6ca578d46837f053c12e8041066a067c0e98333067d067e0a7828e82c315842af85250a4e4a7c19989eb15fd04f602085cd0936121c137814f027a094c1028eb50e760c2209ec14f0e6e0814184402981be010419a825d04e604f4358802902c2010419a814f06da097439b911f060a05a619f828f02ee0dac1994161827200640b080630436283c506853d05c100a6014826f029e07840b480e4805309bc134814f005203f40b4c1df291900a602086b101be0e2c12e826f04d234b46818d7d01fa00a471887df10e6359209ec13d04d235d209ec0df1a3204e4020838b04de09a400c81e1123a256410e8063050e254a094c3d90279037e02081c902520cd40a780df033d04f62ca884a825304a4020833502d24edc364858903921c8c0cf8137071e1a5c12e826f04e609a40a7833f02ee0ccc1b587370452076c0df80ed027a0c046618ba903be2b2467b8695081a00ca0edcc19184a2e1c625808b0042082c6438c1f0fca4b9c3dc8b3101f602aa0b4c04104d2072409486e9093617bc0a7826f066a0e2c369819f09f2076c180822128b605a436041bf803206bc14441698cea17443418019037e05a44a98019044625bc4ea844f13ad088e6a0847308b6)) (q (ReplayFast.packedGroup 6 0x121c2448b01021a2a045638b0505920b941ee8ad503d62852074c0b1041209840dd800b2842160c121823115b502c610480f5090a122407492cf016103a6295851b0b6a03a2058c209016203d61e182648163146c24280a51cee14a421b80b081a301140e840a595f202945c6826d000253da021d41501ea010c06887f8816312140588a45161e2a4420d8af4814b029426084cb07ed057e5428a9d05a62a3a086caa5161a0b4c57740e98efa111a052c4cb09824f841fa407d81f60f52007c1a5001d016e5668acf0a69003e0078627029e01f41bf85ad0b62016c1a1809786360c1a02dc00f0c4e053c03e837f0b62016c56f80a480fb053c007862700fa50942d685af012e15340af8956812f003c03e814f0c4e50942d68fa7050901f60078627033201f44f7807d001e189c0cc800b12ae4dec39580e080fb003c3138199013e0274074810d0016195403e801300b6053c3b4809719561dbc3b4814f071a10248a086cb02da4e5a04bc05b029e025c161903f09a6134454986b30d6e0e3420485d922820b94100410d8016195403e805b029e0aa40b58a9313de1da416140e99946089c4f7816a801f003c002407d8386053a007c07d001e016c0f1407d801e016c03e400f801e016c0a783c3083e0aa4017812728fd003e0a7804b00b60f4c0a7804b0702016c90d800f054e12a45cc405ba2f2053c02d9477055a12b40df818480b7016c0a784ad037e12ca02dc14f097a100c1c09477037e133c1c68399054e04340ed91b701d245e40ec81dd12b6114c0f4805b0daa329a0f4c14f09aa07a419491d71db63e9a0f4c14f09aa0b3413d41bf83d2328c0df41e9872a00041dd84ad01ad06fe1c4804b018e0004282834328ee13541dd82ad037e4c642d686230c420bec7af8edb04ea0ccc29093c883c316b48f1911f1dae14120eed4d70905018626284c900c1076e1c086250dc216b4a1241bd837606f4006847a83af13c4005919482eb03740ce8e0502ea00ca0e9c9d3138e129c4ea41d183d2383a015c71500550406080894e839f07d413e415189ce05420acc159113107260859022838f29bc13c41bf88ea00020ccc231029d062e3a590090dda406c88587130e7a1ac43bc8609044e0b8c014416d872609420b0c75512b5052652289bb13424dfc8884101884e2582052cc7d18b22e42033c18b00ce0d12036c82d0fe2216c3f787af0b7e01142ca83dd27aa179c146806c80cf05b425d8443001600bc233816103ee08443b58773014a019c6bd84bb02da110c005802f08ce05840fb82110ed61dcc0528067178a090c69684bb0886002c017846702c205b40fb82110ed61dcc052806715d22b9c224853480cf019c99d810102922dda080cb8d00ce0c540808bdf01f634746ee83d51b8d0406080819901d506d659a8bac8333092454c8a9502572cd4545410184922a3454b8b35153503e65398a750a690296221800b075208b40b684bb00ce2f14080819b02da2e3425d8bc51a4e119c10881f703be110c01783c101f22d6c6808d6f02560f740228595014a20b2033c18f0492019a0c7cbb9047a2f7a0c5c395097605b40bccb99194a0924644416d88ce05b43b881790a961be417f834482f311e417f847c82db1dc40b083c1068a110c24783430d9216d45c68245001613c41ae4161971a12ec290853102c21dc424784310a0905860b684430016058425d83950e5d05b625d816900320cf40d583210e5d05a60bb833c82c30c84116414d8b8e0d7a0a5c32101d50506153822682670c8c22a410f883250648b5888081ff0c2c0a140e58236045413c40b984e2053c05c89950e6e062c0008ca1194a1a9464f40df8032264c4cd814b1331036e00c80d31226246c0a5891881730a7c39b80010d85015e00081450f2e29ac72e8131093e13dc00a40418032034c4898f47122100764ad800380061a8c3548de28007374c34e8dd4800300640a7801d0356000402b80b91db604cc020833523ca1c8c365849b069213e469180030d2e09bc1398b991942318c55d820b0baa31aa05cc01d00820cd4000805723ca09a400c814f05fa24740d580b904bd01be4f58ab480af053c00c801d0356000c000825d04de09cc13480d702620504016828a803b01bc00e8003000201041b6833504de09a43198019029e0cfc285894f00ae036c16090010936073c1c3821c81b7018c1fe853d232e218c7a6876512c1018e00c845e80af053c020833500020cfc1b6801d0a1600644a7831d00de000c13782691ec237f40cc8fcb029a015c164858903ba0874031845f07fa13b43e8919680df053c180814f000208840cf800304de09a47b0900100be043c48e82e510d5017e00c81ae80bb053c4a74053828a035a01fc15b07d1007600083130441000e02080030936000419a814f003a00a6180860906090076160833e8007053c02085f30bde0c22000c00300020974137814f003a00a42b0855f0a4a149c94f833313d62b1200ec01d0006000406f80410d2e09741378273090e2b6c65f8a771512126c07d85d30b9a2b2c53e8ac88053000c0a780df00520c2410181df04e609bc020838f07160db4000801d00a6017434b825d007d017635885d31f361a545d491a519f233c407f8593031e10ec67886971692005c1ef805d19d237bc8f58e4c80bb105419540538006) (ReplayFast.packedGroup 6 0x22c42a584f9090a15840be84a70dde0cf40aa84e90e9e411c06181250baa17440154059854a00040bb84850ac2152c120874306f9010600c910100ca010417e8059139e271c205896c80b30064273805913ae25bc1a888ba80b3139c6fb88651f62462c4a5404180ca0514880895706020104615801900b2275c496810314ae0a0c091898080b30c040208c2b0032303c0d78039123a01646fb886d10563dcc1a3815b154e15840b1935f03ce07cc000895b183e312c21181750e760572032d101028a00644ab89931bee3d1c43286d31f6205444b2806b12460104615805900ca07cc625406b8032264c6fb88651f62054417e8964807300640d58039028a03a460740398072081c00c81ab00d60d1409e830b0172318c07c8c0f05aa036c06f40b9800232947488e9904aa098464e8b9918f632241248293049500e600c81ab0e46055c01c84a7068a000405c8261036e39cc7ca90e701a1055e00c81ab02ae129c12180d682af00640d58c6303be13e4245826f193a48dc1a2800101720244652830708363b445cc4039803206ac5d18723041200e4068c1f7041e034207cc019035601ac1a28001027a2aec10384f9090a03e41808eb50082097a07cc01903560c1c18082c1008206ea035c4f90dde153491b91db1d220c1a032c957028a30d407c8c1903b6084474884c327c200041308923188212c45c38c4d185601ac03287f281f300644c981b1034203e4304860d132a262c23b81b881f3248c18082e50082506a01cc03929c503d6104827681cf3eb4a2f40e184120aba029cd1302790106029839301ce01047b080f9068a1d441c98345040e06cc6318e991d22125ca5080f51732038464e9237201a0acc65240f9861603b40008267049e09846318ca518f62e64010808b283e28d43fc404181ce0e4c19e813d0002098407c80c1094e035c60786d30082264207cc393067a098402982a5027a039c38b856102b6304c0cb893b05120b8c64c40e78726014c38b80190226046c0d5856102b6304c800833d027a000415282610ebe256c4a788e903a603e40ab81fd032e039c0d0948f02d9065e0a2848509f248dc377873d00760e0a0abc20b26a903e60ad82e303da0674373824680a7014c110833d000204f4132825902b603e41718165048e065a07cc0530442099409e833d0002098414480c18e2e05143cb848509f248dc377854d00761cf48ed80f90eee169c0ab80c084b3014c110833d04c204f4132825d028a13e4377854d04d1014e132830b04b23d841c983450002099c127826100a6329463d8b9904ba507c0a287f70916399c4378c9d04df128424e8269a3b60c1a12ec39304ca09741448c63040e523c1728ca103ca31aa029c4f90e72014a132c019072e06ba12cc227158505b60b68b4d04ca0b3c0f28c4a83d72eb412c81ea84cb2d341678c1b03e22ca2131c2a50d85097600c81ad01ad09665ef86a717b509466e386a71b85092e011808b283e106ca744249993a227c65242478a4252b2122c7751d15090e1a280b8845b05147c8836083170d1412a40f983162ab200fc01f01f1018e03182238896253a07bc10b016e02ec07b420b85be05120e9c0191302275c3a4834d1fca040c5a9813903a5034e069890712363f9448b41fb899a26d20fac019041626020acc1fb074502860ad82f709ae02840ac80d5111d032e00c81f501a6032c48941f583ea265a074c0e91321064e48580d31315062e55c82d11565052618e833c827f085415740e981a604fc488407383ca337a01bc36f00e609b406a80d9036e00542448371032606443c6836901ba06c433a8561006e04f495c84390a6e051409b82bb058e27dc29f818b09be440416b8807101a211442980e9029101ce1b480728443089c09e420b92c6102c4c442018232029a0bdc0030779027e0bd8ded0a6a027c0b741ff890a4e9a098c13106264b243c941fb9cd6021a0b8c99b132e25dc0b8890883870dc40e141f58032255c0fa899a82ab055463341f59fee264a0f7c0230b36106c73741bb83764caa0f6d001076d070e0ad81fa83770c6c76881c6836b1e5c11841478072538c0838146831f0a04919807d031e2f7c5e88067171a07bc0f68bd7038616ac5ed949f03ee06d4590407d8502092411d8db31a96019c6f2807d00724c8c095407d84922e346e381c3037616ac6ee949f03ee2ddc03e8d1c83db00e40f641ef8376125c0f6d323094507ae5be909b17b507a63b990750ed60ce4284832483bb255c37186df13bd01b6724895a803f07740ef821103ee07ac00f81e916ea376c68d806d1b8907ae6238c3d165a01f460e41e9803e0b4c6c78d931a1201b45b141dd9af230a41698d5483b7084424a41d9872a0d120e8c53500b60b54553415f82be04320dfcb1115d2091c56740d1991232946508c6b01a22cf2023c4b5008e052e18a831b029506961518d4e8333386c8138792827b0d0c09e418597b62ea40f28bac80b314e402c416d99e232cc0f58b4882bf128c1218de50257365c1698c4c821b34cc61282d31a9d03e620e8b82810b33dc6a6823f17c100fe0ce8085007d03a68f38490814b029413180b1841213fa052c209090a029473b80f501620984a509435092e125408680e90a5a14ac29484870912146c54a815f01f22a6416482e50255043624280a51cee))) (q (q (ReplayFast.packedGroup 6 0x17463080af01162fca02ec013014618cc0b781cf01da31ec3dd87a5049603fc0564059805e004c051863302de350c6748bf70c3a008463087b31ce23b9a017c0a3286a00bc9f080690002083c0e093031d22163c035808b00ba03b403b861d00b2534c036407781da022c6ee8dc706aa374a02ccd7f1aca07bc371805880bb083c0179303014650d4034814f27c20174037c24d00ed01b630e8001010e1edc3dd8e670f4a1904128861d0d4e1fb46f0406b805e083c74880a3286a01a49f080131a5a351c6a181291a8901a620f803880bb083c184405b841e0efa026c01325be305c28740398026063c6bd819b1789007e08684a304760eca00ec7711a460782009c01f003a053c026805b0e96304c009910b0609004e00f801d06721424026805b1826004c3a5856104aa1a4c04e8797058600e40d081e910a9016e00f814f003a0ce400c85091276016c4ac801f029e007400a83390002096c196853b1c2607ea02dc01f00b9013600f801d0672053c00c81ab00b61e5c0a293f3090a1534026837700de02d2026c01d0a9a007c19c804c80b7007c0a7805b002601a4171805080d3016c009801f029e007419c821f05c60ba47e880d302e1004e00f801d067209540a7920500260c1202dc01f029e00640d5805a803b007c12a814f003204f418d806904d604f400f814f062a014412a831b00d20c147f3824f04520074893822b000200648008f61035e037434a817a80d3007c0a7813d003a0c5402886f9090a000412d80190942127c034856100d606bc182900101ba10cc08e406b803e053c09e801d062a014437c84a1180e01a600f814f027a007418a80510df2122c12a800104b600640d58ca518c62e6464e830908362f3a02dc255051101362af80b50d26013202cc02310de39a40554047962e016c16a8aa8803f007c023833d08fa007200fc01f00b201a41c9801c80d3011c02c832306420c5400f844900d6528422185b500160f1411880690b16005437b86fb0ee611fc0b3406b8892011c02c832306420c5418d801f00d61dcc028847f00da024c04785830b0e162c8b981ff17ca40a40648e3d085e0464250819480db016418a804700d601443b9844906460c8418d809b058645cc118872b266e00e404f406b808e0d1202cc33d008f0e4c00fc059003e11f402c8067008e069a02cc01f00b1011e00f804700b3007419e4047808e007c19e831500a245cc106404780b2007c0238187063607640338288808f121403387710ee606fc0234059890a019c0498133003e0d1472e849f0ee20cf418a8321037e03aa00fc01f22f201640a2801f00b2103c1ca8105003e003c2a5848500da189c117405980b20be40b5806b003e003c0338e75232901b6191876d02790166110831b003e0f0c02c406b830201661ca8288803f01ec036801f00b201aa03dc01f00d60164033801f00d6024c099839500f60ee427e814514d6112455b81a880f7007c035831b051101ae17f8220803f007c09e8221072a05ac2a6806b018e01ec3bb84550f2e4aec5c7407b803e01ac09e80c700db0e540338b8e80d7007c110816b072a12d409e854d171e0ebc5c68089086e024c200401f803e019c0d3801f066e4c6410640658436020200fc395012e016400e814f03b60e4c032806b078e007a035c337029e1aec036804b03ba39d41d8401f803a0e541c9814f003e12fc035401f80ca00741ca8393029e527c5c6831b02d612ac2a58d3902a6007a032c01d00ca053a035c14f04ae05e202cc01d00b2053c17f827680b3007418d82fb029e0c8c19083930342094c09781a7028a32e41129096803b0c54028801d04aa0164032c39b0369016600e825503ae016418d807d01ea0eca02cc01d06460c6c0328059201a12b425140658316007202cc01d063634e4251401d863600641828fe7201e0164000824f01fa0c240318f61200206bc06e80650d220072032c6c30d7e13bc0a64063803206ac18340598636094c0d08323068a0514242854d0295014687580148027053c00a90eb05da0c54885813d0c5a17d411a814500260b140d0404997962ea41678b86808300b40a7807b0106012402891af0e26005201ec1eb052e1ffc3da80ab010e005c059403995e22b341678aa680570b8c0d040158072158402084f9002a0cf409e8001094e1bbc2a6877702aa1d34015871705fa041c2fd8196805700e402084f9002a04f425386ef06ae00ac70283470a9a0cf400087770e9a1d3c39f875f129e07d4a2f870103a613b47ad827f12e900ae0208015027a129c015879700b237a427c86ef06ae00e401e8fcb246e15340aa833d000212141ba833b27ea03047ba813a80b3010427c8015027a129c3778357007200ac01e8fcb0a9a055453584850ac203741ba833b05fa34140cb403d827a1534377833d00021ddc3a6874f09f2476c25381550ac200640d781130322072416f8b9f0602033407340158056253c02080390ac200640be83450002016403281af022606440c6810b01aa036403182df06360afc0e38015007a3562032c039008205f4032894e80b300e4020817d129e4004031402b808200e400c854b00560d1409e800100d603c405f805920ca256c0c180b8819f4004061c223019d02e60b086911ba901ae00c894f00720104015813d035e01967b080628057) (ReplayFast.packedGroup 6 0x12ec00fc2010041004600e8007067a0d1400f803b002600440b7865b004500ee2a78751158200ec9ee8d488047001c1a2801302de1dc4016833d0ea200740118a1f0262018a011c0130d220584042401f8022001c1a2801302de1dc4027865b015200b42a7833d0ea2002400c8099063a0c4c0e88051080a10844ad81b903060fe410b83088023004400383450a9e082411b4011803a001c1a28b8d15820cf4004803900ce01a4330864f081e003c1898481024201c4953400f8026007a003c01d0012003c1ca8141024e003c00e80070096153c1138141017a004401084250ee210ac3b6816b293a12ac862847e80230e540098040801f003c0088393095a008a008c01303b2029a007c013001e004401c400f80260e4c0c4806900ce003c1e1401d803a0e5402f801c806311b44b0400f801e39d40b5401d803a00240098b9918f62cf4018830b119603bc07d8bed191201241878c6300023294a0f87f70fc647fc65b900b1dda3282024c01d1732002459e88cb01f63224130801d0092004c070947c8093004c0a7839328f900c60098c7b003a2e64018814f04760f92018c13d003a2e640048b3d067a00c453f8bec80631d7c0048b3d003a2e640188261191203ec4654031800232940048b3d002631ec00e8b99005a318c0188ca700921044a0088850fc647fc0ef9257201501260048b3d003a2e647438c9e80630c9c6358eed194207c434c8bbe804b00245a48b3105aa2dea00ec01d004a0e5400e4025829e004c05384ad0726009200ec013003206bc018801d04da010625680a6803b002459e8abb0026318c06b82890d9604d45c58051060a0c2416e82e503be31ac02281c50fd61f84020801d014d01060048b3d000253046524031803206bc0048797028a3b4427e8de90916099c136841126c2318c183809109423272017c0131a9e379411e8d7e80230e5c053400980224dd4004814f0726008e1ca80248043004c96f804d26910026008802300124dd40108115051100960098c7b0062318a010c0210d962e2c0088023022a045c08480ed26ea004c0288c7b18c6327c5f68c89061208e4101821b18d63284355909a8047008400893750012004c02f80230d962e2c63d8c0f18c600940288309060a077c10a820304360b746448c6b194208e4017403184723222011c01100be4dd400482888043008402f800900224dd406b402180224dd4004811501ad0046004802100460044018805b28f216142518b8b00a20c22018c02100122e1c0098ba905aa2f8c01680311daa05ba018c021001201245c38ba905aa2f8c0128011004600b45d48301291e0b741728bdb175a0614017c5bf24ea423a016c01300610046009802c8013004c004801100460c24016c14f0726527c0c4401180123b440088309060a083c020802d005e018a016cecf025a05140168173111604241f682ef25f240d2020c11500bd00be035800900220c24101820f03be2cec0098799046631ec6448c6318d62fb464e8239056a464a008c013029e0e54a4f8c7b25e20f92004c013001200440a7839305fe526c0c4822d077500460048cbf005a00bc0088ecf14d6051400a812d09f21c4c39e84dd07d60192008c0210012008c1808717053234ac5d493e1075a00440a34023802608541078030801351e400482ff004500c60c480588047051400a805100a60dbc0ab4009a8f200b40098009029e0e4c1c482fb031243841dd822100d643140a2836106b622c410940098e721ccca3c8cbf005a004c180802f0012008c02a811b046604540c4805703860052011ccbf0e7200843999479005a008c5cc81091d9e05140b980f8805f157c00a402395760152010c013014600bc0108031029e000413c82150046017c59d8abb0081008e0368013014600c4000802f04f2085402e814f0046008400c81ad18f632846528c6305121b2c5c5805106060b940398c6a80db004c0518031000200bc13c8215004231e402e80190062053c01081af02ca00bc144406b8942051202ec013014600c4000802f04f2053c0118021042a01bc1844031805e028c009818903c600c2027c013034900c6051802f00260624010813e8047008401780a30026008c0c482b902dd008e010802f0146004c0a7800104f2086401186b5056d008e00980a3000200bc13c82190042008c027805d00620fc403f405d8002028ca69843312a5008e0178021004601740098bf317e22fe45fe808b0b3a043a02ec14f0042232c079805f193d008e0008bfb1ba603cc465402180460004010802f002603946524023804600bc0518013031205bc1c982190d6e0ac2011c023005e028c009805d031208fc08d8c6280bb008c010802f0146004c000827919ea37740888dd30b2e2fec02e8de3250234740f2944900e901761d38eee80b3000413c4023804200bc05180131a9600040c4811b061d008601780a3002618cc0e3816f02220a94011802119862fcc6a2859d19ae106462b87bb0f4a50646a6928119f607946a385a907e2171ca224021805e004c051863302de03940108419193d008630e808b005e004c0518633038e05bc08881cf00421ecc3dd8e710f4a360c18580590286500202ccee717e100860178013014618cc0b780e501da02bc0108c62804700bc00980a30c66071c088816f01ca03b4a6980590046)) (q (ReplayFast.packedGroup 5 0x3b49d7863f0ebe0042017c007029e0c2400f800d000200740db94e3004f098c01040258016001c000801d01da0024009900103d604f43af80251a96350c20d8158804b07ac045803c8043002c609801d0012001c0008281029e0c2413681b729c60082011c6650043256c071869101ba048200fc00d05ba001c0a7801d00120c240ef829d18562d7c0a2848b002e09b405f8ed101fa334c7188d6528560f6c6b6401780120074003829d16be004c696800101da071c5e281f70422022c00b8d031aea02ac9a981ca802300640188958801f0234021400d800e053c182400b833e001e005801f0026003400380190016003c0d5801f0026103c187400f8016007c0088007068a0cf43a8801d0ac205a40078797028a05f416183052002044c06e91c90071003e003833d079e3d84061400d82de521401c400b8016008c005801f003a002408f801d000e0d1400f833d001e0c74005800d0ee21dd43a880250042107c05292a90a69009600e8011003e002c0068625004a0f0c2d882ab28490096005801f00260c3a006c009024d002e003833d001e0c4c18e801f00220d143a8801d0026009c0128331252e06245e98245213e01a42d8800b001a0664a1291c900660402012c007067a003c1898051003a00941558308804b001c1a280270ee2002400e8011001e302c01281b90026007c19e87510eea0c740108625091a068c1ef81130626509420185af007e0fe40c94027800e0cf4007831300a2007c1a2801d002605bc01c8b8d0226326c97b8027037a3f9c80080ca804f004c0b782090071003e00f8007068a0cf43a88013001e05bc01c8c9b0026057a007c7750ee202641f98209001d008e00980a6803f008c013801f097600ec01a80b1076600bc11e812a806b001c1a2801f0976004401a84e308c61614011824709aa0cf400e801306260b2401f8fe7014e04640808bd28077009c0038345003e12ec5c692f7002200d427184630b0a008c12384d5067a004c08683130592014401f8fe70195007e011801d0026007a013c0110775008e00880070032008c632856103562aea011c007068a1dc43ba84ad00220cf43a8801d0026026401281d5285e05247518021012a472421d80230076042c08c81b900f208e45f88ce91832023406283db004e1efa01dc007068a12b43b880d68047001c1a284ad0ee2004c0ea801d19f208e403c811901ad0086023803b0a6900460038345067a1d442a78011004212b42128771004602640a480471dae00ee0e88b14804700440108007068a1dc4256801d017a0cf43a88d5d1da243141298ed6804300740088007068a0cf43a88013201a) (q (ReplayFast.packedGroup 4 0x2fc004841700c21294880400d803a001c00182a5005a02fc05d800f0272002c000814f001a00441cf883b05c60c0433284590371004600e80070016000c152802d001a003c09c8001029e042c9cc8029182600ac800893b03f100360b2908d026a03da001c00b000e053c006801518260144001800f02720074180829d0452423403c400d8006003c09c800b000e053c00e830506120b7414e8017045201e4171813501ee0592001c011003a001c140802d001e04e40058001029e00240068c1312b60c2400182e5039a04dc2f8400d801a0046007800b000e053c00a945b027a10e4880400f801605fc0038001029e007400480130032004402880150e26516c1768c130f2204f421c8145189a30945988301053a30ac0078be701ba00dc887821d0c1218344ac846b1889004600f828100160034609815b000e00040a7801d00120c24017802d017600444ad800305d6073441d810b111d000e140821d003614cc7748002803717e400186910d1a18ac7cb4011803a001c140802d017e077c00080090cca00c410e8b190d2e001c000801d01da002400980111a962d546618d4319f6006c1ed8d4480230b740038001003a03b4004803500222ddc0198d1c806b2db468a8033808a3a22018c001040a098a008c59b0c3a002c6098007003a) (ReplayFast.packedGroup 3 0x5000e000c130826d0016053c00e8009001a00041808305002a1c4c1768791006e0482000c00d000e000c130826d001e04e40058001029e007400482dd18260bac00a80710612005c0ef81b70422008c0108e790d2e009406a819105b10036003800304da00040a7801d00a20c1418482dd0422009c00b4003801e04e40058007029e00740048003054a00b405d800d026e17c406c8013002201441828309039a0282009c013143a033a008c00f0272003400380030342053c09e877300220bac1ba86ed060900460078139001a0074005800700060a9401681370be2036405b80bb187e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30426 : (runProg 6 (evenMask 217) (s30426,get4 s30426 0) p30426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h64 h76 h78 h87 h90 h92 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u26 := (R (R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87) u90 90)
  have good : Claims4 f s30426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1022,(R (R Z5313 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u45 Z1892 45),(R Z7175 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2668⟩,⟨⟨(R Z191 u76 76),Z3810,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1201,Z6014,Z1201,Z1201⟩,⟨Z2075,(R Z7336 u16 16),Z2075,Z2075⟩,Z2818⟩,⟨⟨Z372,(R (R Z5057 u14 14) u78 78),Z372,Z372⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),Z6638,(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u45 Z2297 45),Z7508,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2999⟩,⟨⟨(R Z746 u16 16),(R (R Z5143 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6905,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7697 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1063 u17 17) u23 23),Z5473,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1975,Z7215,Z1975,Z1975⟩,(R u113 Z2708 113)⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1241,(R (R Z6100 u64 64) u128 128),Z1241,Z1241⟩,⟨Z2201,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2201,Z2201⟩,Z2847⟩,⟨⟨(R Z402 u104 104),(R (R Z5077 u14 14) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1500,(R (R Z6730 u64 64) u128 128),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z7567,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z812,(R (R Z5159 u14 14) u78 78),Z812,Z812⟩,⟨Z1743,Z6938,Z1743,Z1743⟩,⟨(R u49 Z2531 49),(R Z7772 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3660,Z88,Z88⟩,⟨Z1102,(R (R Z5550 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2017,(R (R Z7277 u64 64) u128 128),Z2017,Z2017⟩,Z2757⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1293,(R Z6316 u30 30),Z1293,Z1293⟩,⟨(R u107 Z2226 107),Z7421,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5095 u14 14) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1569 u78 78),Z6781,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2335 45),Z7614,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5175 u14 14) u78 78),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u43 Z1789 43),Z6975,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3388⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1132,Z5757,Z1132,Z1132⟩,⟨Z2055,(R Z7305 u16 16),Z2055,Z2055⟩,Z2777⟩,⟨⟨Z344,(R (R Z4767 u14 14) u78 78),Z344,Z344⟩,⟨(R Z1383 u28 28),Z6462,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2243 43),(R Z7457 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u26 Z2964 26)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1601,Z6834,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7666 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z990,(R (R Z5191 u14 14) u78 78),Z990,Z990⟩,⟨Z1858,(R (R Z7035 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2647,(R (R Z7848 u64 64) u128 128),Z2647,Z2647⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1026 92),(R (R Z5331 u23 23) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z1925 109),(R Z7180 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2672⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1215,Z6042,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2830⟩,⟨⟨Z380,(R (R Z5063 u14 14) u78 78),Z380,Z380⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),Z6684,(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u45 Z2303 45),Z7518,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z752,(R (R Z5147 u14 14) u78 78),Z752,Z752⟩,⟨(R u92 Z1652 92),(R Z6917 u16 16),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2512 113),Z7708,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5483,Z1076,Z1076⟩,⟨Z1987,Z7234,Z1987,Z1987⟩,(R u113 Z2718 113)⟩,⟨⟨Z266,Z3866,Z266,Z266⟩,⟨Z1245,(R (R Z6232 u64 64) u128 128),Z1245,Z1245⟩,⟨Z2205,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2205,Z2205⟩,Z2856⟩,⟨⟨Z406,(R (R Z5081 u14 14) u78 78),Z406,Z406⟩,⟨Z1513,Z6750,Z1513,Z1513⟩,⟨(R u109 Z2322 109),Z7574,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5163 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1768,(R (R Z6945 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z5565 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2035,Z7285,Z2035,Z2035⟩,Z2762⟩,⟨⟨(R Z298 u78 78),(R (R Z4753 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1304 u81 81) u90 90),Z6332,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2230 107),Z7426,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5101 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1573,(R (R Z6792 u64 64) u128 128),Z1573,Z1573⟩,⟨(R u109 Z2358 109),Z7628,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5179 u14 14) u78 78),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u107 Z1819 107),Z6988,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3432⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,⟨Z1136,Z5794,Z1136,Z1136⟩,⟨Z2059,(R (R Z7311 u16 16) u30 30),Z2059,Z2059⟩,Z2781⟩,⟨⟨(R Z351 u87 87),(R (R Z4817 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1390 92),(R (R Z6492 u64 64) u128 128),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2247 43),(R (R Z7473 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2975⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5130 u14 14) u78 78),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1608,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1608,Z1608⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7674 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3189⟩,⟨⟨Z996,(R (R Z5223 u23 23) u87 87),Z996,Z996⟩,⟨Z1867,(R Z7053 u16 16),Z1867,Z1867⟩,Z2652,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1030 92),(R (R Z5339 u23 23) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1943,Z7189,Z1943,Z1943⟩,Z2676⟩,⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1219,(R Z6066 u30 30),Z1219,Z1219⟩,⟨Z2177,(R (R Z7363 u16 16) u30 30),Z2177,Z2177⟩,(R Z2837 u87 87)⟩,⟨⟨Z385,(R (R Z5067 u14 14) u78 78),Z385,Z385⟩,⟨(R Z1490 u30 30),(R (R Z6700 u64 64) u128 128),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2309 45),Z7544,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z758,(R (R Z5151 u14 14) u78 78),Z758,Z758⟩,⟨Z1659,(R (R Z6923 u16 16) u30 30),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5521 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R Z1991 u104 104),(R Z7257 u30 30),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z271 u14 14),Z3875,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1249 u87 87),(R Z6248 u16 16),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2213 43),Z7406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2867⟩,⟨⟨(R u65 Z440 65),(R (R Z5085 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1517,(R (R Z6763 u64 64) u128 128),Z1517,Z1517⟩,⟨(R u109 Z2326 109),Z7584,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3080⟩,⟨⟨Z883,(R (R Z5167 u14 14) u78 78),Z883,Z883⟩,⟨Z1774,(R Z6962 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,(R (R Z5577 u23 23) u87 87),Z1124,Z1124⟩,⟨(R Z2044 u104 104),(R (R Z7292 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2769⟩,⟨⟨(R Z321 u23 23),(R (R Z4758 u14 14) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1316 26),Z6356,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2235 107),Z7432,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2942⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1579,(R (R Z6805 u64 64) u128 128),Z1579,Z1579⟩,⟨(R Z2381 u78 78),Z7635,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3141 109)⟩,⟨⟨Z972,(R (R Z5183 u14 14) u78 78),Z972,Z972⟩,⟨Z1837,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7837 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3439⟩⟩,⟨⟨⟨Z174,Z3769,Z174,Z174⟩,⟨Z1140,Z5869,Z1140,Z1140⟩,⟨Z2063,(R (R Z7323 u16 16) u30 30),Z2063,Z2063⟩,Z2785⟩,⟨⟨Z356,Z4872,Z356,Z356⟩,⟨(R u92 Z1394 92),(R (R Z6530 u64 64) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7482 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2986⟩,⟨⟨(R u45 Z634 45),(R (R Z5135 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1617,Z6876,Z1617,Z1617⟩,⟨(R Z2484 u128 128),Z7679,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3202⟩,⟨⟨Z1005,(R (R Z5234 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1879,(R (R Z7081 u64 64) u128 128),Z1879,Z1879⟩,Z2660,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1034,Z5411,Z1034,Z1034⟩,⟨Z1959,(R (R Z7201 u64 64) u128 128),Z1959,Z1959⟩,Z2680⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1226 u23 23),Z6082,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2197,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2197,Z2197⟩,Z2841⟩,⟨⟨Z393,(R (R Z5071 u14 14) u78 78),Z393,Z393⟩,⟨Z1496,(R Z6715 u16 16),Z1496,Z1496⟩,⟨(R u109 Z2313 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z774,(R (R Z5155 u14 14) u78 78),Z774,Z774⟩,⟨(R u92 Z1668 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2527 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R (R Z5537 u23 23) u87 87),Z1096,Z1096⟩,⟨(R Z1995 u104 104),Z7270,(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2749⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1253,(R Z6288 u16 16),Z1253,Z1253⟩,⟨(R u43 Z2222 43),(R Z7414 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z459,(R (R Z5090 u14 14) u78 78),Z459,Z459⟩,⟨Z1554,(R (R Z6773 u16 16) u104 104),Z1554,Z1554⟩,⟨(R u45 Z2330 45),(R Z7600 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u92 Z3094 92)⟩,⟨⟨Z922,(R (R Z5171 u14 14) u78 78),Z922,Z922⟩,⟨(R Z1780 u97 97),(R (R Z6970 u64 64) u128 128),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2575,Z7810,Z2575,Z2575⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z5701,Z1128,Z1128⟩,⟨Z2050,(R (R Z7298 u16 16) u30 30),Z2050,Z2050⟩,Z2773⟩,⟨⟨Z331,(R (R Z4763 u14 14) u78 78),Z331,Z331⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z6416 u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2239 107),Z7440,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2958⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,Z6824,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7652 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5187 u14 14) u78 78),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1849,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1849,Z1849⟩,⟨Z2626,Z7843,Z2626,Z2626⟩,Z3464⟩⟩,⟨⟨⟨Z186,Z3794,Z186,Z186⟩,⟨Z1144,Z5972,Z1144,Z1144⟩,⟨Z2067,(R Z7330 u16 16),Z2067,Z2067⟩,Z2795⟩,⟨⟨Z363,Z4892,Z363,Z363⟩,⟨(R u92 Z1444 92),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2271 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u109 Z663 109),(R (R Z5139 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1623 u87 87),(R (R Z6882 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2491 49),Z7683,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1018,Z5300,Z1018,Z1018⟩,⟨(R Z1886 u104 104),(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2664,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 Z1023 92),(R (R Z5328 u23 23) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u45 Z1898 45),(R Z7176 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2669⟩,⟨⟨(R Z192 u76 76),Z3811,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1212,(R (R Z6028 u64 64) u128 128),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7337 u16 16) u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2819⟩,⟨⟨(R Z374 u16 16),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 (R Z1461 u90 90) 92),(R (R Z6650 u64 64) u128 128),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u45 Z2299 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z747 u16 16),(R (R Z5144 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6913,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7703 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5474,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1976,Z7223,Z1976,Z1976⟩,(R u113 Z2712 113)⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1242,(R Z6172 u16 16),Z1242,Z1242⟩,⟨Z2202,(R Z7393 u16 16),Z2202,Z2202⟩,Z2850⟩,⟨⟨(R Z403 u104 104),(R (R Z5078 u14 14) u78 78),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1501,(R Z6732 u16 16),Z1501,Z1501⟩,⟨(R u109 Z2319 109),(R Z7569 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3052⟩,⟨⟨Z813,(R (R Z5160 u14 14) u78 78),Z813,Z813⟩,⟨(R Z1754 u33 33),Z6939,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2532 49),(R Z7773 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,(R (R Z5551 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2018,(R Z7281 u104 104),Z2018,Z2018⟩,Z2758⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1296,Z6318,Z1296,Z1296⟩,⟨(R u107 Z2227 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5097 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1570 u78 78) u90 90),Z6786,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u45 Z2337 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5176 u14 14) u78 78),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1807 u33 33),Z6978,(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2588 49),(R (R Z7826 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3390⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1133,Z5764,Z1133,Z1133⟩,⟨Z2056,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2056,Z2056⟩,Z2778⟩,⟨⟨(R Z347 u87 87),(R (R Z4785 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1387 92),Z6464,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2244 43),(R Z7459 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u26 Z2965 26)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5127 u14 14) u78 78),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1602,Z6835,Z1602,Z1602⟩,⟨Z2435,Z7669,Z2435,Z2435⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z992,(R (R Z5192 u14 14) u78 78),Z992,Z992⟩,⟨Z1859,(R (R Z7036 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2648,(R (R Z7850 u64 64) u128 128),Z2648,Z2648⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,(R (R Z5333 u23 23) u87 87),Z1027,Z1027⟩,⟨(R u109 Z1930 109),(R Z7184 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2673⟩,⟨⟨(R u1 Z200 1),Z3818,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1216,Z6046,Z1216,Z1216⟩,⟨Z2155,(R (R Z7344 u16 16) u30 30),Z2155,Z2155⟩,Z2834⟩,⟨⟨Z381,(R (R Z5064 u14 14) u78 78),Z381,Z381⟩,⟨Z1466,(R (R Z6688 u64 64) u128 128),Z1466,Z1466⟩,⟨(R u45 Z2306 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z753,(R (R Z5148 u14 14) u78 78),Z753,Z753⟩,⟨Z1653,(R Z6918 u16 16),Z1653,Z1653⟩,⟨(R u113 Z2515 113),Z7710,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5484,Z1077,Z1077⟩,⟨Z1988,(R (R Z7237 u64 64) u128 128),Z1988,Z1988⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z268 u14 14),Z3868,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1246,(R Z6234 u16 16),Z1246,Z1246⟩,⟨Z2206,Z7399,Z2206,Z2206⟩,Z2859⟩,⟨⟨(R u1 Z414 1),(R (R Z5082 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1514,(R Z6758 u104 104),Z1514,Z1514⟩,⟨(R u109 Z2323 109),Z7576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5164 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1769,Z6952,Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R (R Z7782 u30 30) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z5567 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2038,(R (R Z7286 u64 64) u128 128),Z2038,Z2038⟩,Z2763⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6338,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2232 107),(R Z7428 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1575,Z6794,Z1575,Z1575⟩,⟨(R u109 Z2360 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z960 u17 17),(R (R Z5180 u14 14) u78 78),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u107 Z1827 107),(R (R Z6991 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7833 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3763,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1137,Z5804,Z1137,Z1137⟩,⟨Z2060,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2060,Z2060⟩,Z2782⟩,⟨⟨(R Z352 u87 87),(R (R Z4820 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1391 92),Z6514,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2248 43),(R Z7474 u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2978⟩,⟨⟨Z618,(R (R Z5131 u14 14) u78 78),Z618,Z618⟩,⟨Z1610,(R (R Z6862 u64 64) u128 128),Z1610,Z1610⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7675 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3191⟩,⟨⟨Z999,(R (R Z5224 u23 23) u87 87),Z999,Z999⟩,⟨Z1873,(R Z7056 u16 16),Z1873,Z1873⟩,Z2653,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z5368,Z1031,Z1031⟩,⟨Z1955,Z7190,Z1955,Z1955⟩,Z2677⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1220,(R Z6068 u30 30),Z1220,Z1220⟩,⟨Z2178,(R (R Z7366 u16 16) u30 30),Z2178,Z2178⟩,(R Z2838 u87 87)⟩,⟨⟨Z387,(R (R Z5068 u14 14) u78 78),Z387,Z387⟩,⟨Z1493,(R (R Z6708 u64 64) u128 128),Z1493,Z1493⟩,⟨(R u45 Z2310 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z764,(R (R Z5152 u14 14) u78 78),Z764,Z764⟩,⟨(R u92 Z1662 92),(R Z6925 u16 16),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u49 Z2524 49),Z7723,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1093 u81 81),(R (R Z5528 u23 23) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1992 u104 104),(R Z7263 u30 30),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2734⟩,⟨⟨(R Z272 u14 14),Z3876,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1250 u87 87),(R Z6252 u16 16),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2214 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2870⟩,⟨⟨(R u65 Z446 65),(R (R Z5086 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,(R Z6764 u16 16),Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u92 Z3082 92)⟩,⟨⟨(R u26 Z894 26),(R (R Z5168 u14 14) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1775,Z6963,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1125,(R (R Z5580 u23 23) u87 87),Z1125,Z1125⟩,⟨(R Z2046 u104 104),(R Z7293 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2770⟩,⟨⟨(R Z323 u23 23),(R (R Z4759 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1317 26),Z6384,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2236 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2946⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,(R Z6809 u30 30),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7638,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z982,(R (R Z5184 u14 14) u78 78),Z982,Z982⟩,⟨Z1840,(R (R Z7015 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3460⟩⟩,⟨⟨⟨Z179,Z3773,Z179,Z179⟩,⟨Z1141,Z5954,Z1141,Z1141⟩,⟨Z2064,(R Z7325 u16 16),Z2064,Z2064⟩,Z2786⟩,⟨⟨Z357,Z4874,Z357,Z357⟩,⟨(R u92 Z1395 92),(R (R Z6532 u64 64) u128 128),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7484,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2989⟩,⟨⟨(R u109 Z657 109),(R (R Z5136 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1619 u87 87),(R (R Z6877 u64 64) u128 128),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7680,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3203⟩,⟨⟨Z1008,Z5253,Z1008,Z1008⟩,⟨Z1883,(R (R Z7106 u64 64) u128 128),Z1883,Z1883⟩,Z2661,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1035 92),(R (R Z5420 u23 23) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1962,Z7210,Z1962,Z1962⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1227,Z6084,Z1227,Z1227⟩,⟨Z2198,(R Z7379 u16 16),Z2198,Z2198⟩,Z2843⟩,⟨⟨Z396,(R (R Z5072 u14 14) u78 78),Z396,Z396⟩,⟨Z1497,Z6720,Z1497,Z1497⟩,⟨(R u109 Z2314 109),Z7562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z775,(R (R Z5156 u14 14) u78 78),Z775,Z775⟩,⟨(R Z1675 u128 128),Z6933,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2528 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R (R Z5538 u23 23) u87 87),Z1098,Z1098⟩,⟨Z1996,(R (R Z7271 u64 64) u128 128),Z1996,Z1996⟩,Z2750⟩,⟨⟨Z285,Z3882,Z285,Z285⟩,⟨Z1254,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1254,Z1254⟩,⟨(R u43 Z2223 43),Z7415,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u26 Z469 26),(R (R Z5091 u14 14) u78 78),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1560,(R Z6775 u16 16),Z1560,Z1560⟩,⟨(R u45 Z2331 45),(R Z7601 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u92 Z3098 92)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5172 u14 14) u78 78),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1781 u97 97),Z6971,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2576 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z5740,Z1129,Z1129⟩,⟨Z2051,(R Z7299 u16 16),Z2051,Z2051⟩,Z2774⟩,⟨⟨Z333,(R (R Z4764 u14 14) u78 78),Z333,Z333⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R Z6446 u64 64) u128 128),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u26 Z2959 26)⟩,⟨⟨(R u107 Z557 107),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1591,Z6825,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7655 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z986 u81 81),(R (R Z5188 u14 14) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,(R (R Z7030 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2628,Z7844,Z2628,Z2628⟩,Z3465⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3795,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1145,Z5984,Z1145,Z1145⟩,⟨Z2068,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2068,Z2068⟩,(R Z2810 u23 23)⟩,⟨⟨Z365,Z4894,Z365,Z365⟩,⟨(R u92 Z1446 92),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2273 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u109 Z664 109),(R (R Z5140 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1624 u87 87),(R (R Z6883 u64 64) u128 128),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2495 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3207 u128 128)⟩,⟨⟨Z1019,Z5301,Z1019,Z1019⟩,⟨(R Z1888 u104 104),(R (R Z7169 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2665,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1024 92),(R (R Z5329 u23 23) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1918 109),(R Z7177 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2670⟩,⟨⟨(R Z193 u76 76),Z3813,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1213,Z6034,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2821⟩,⟨⟨(R Z377 u16 16),(R (R Z5061 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),Z6674,(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u45 Z2300 45),Z7514,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z749 u16 16),(R (R Z5145 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6915,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1067 u17 17),Z5476,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1979,(R (R Z7226 u64 64) u128 128),Z1979,Z1979⟩,(R u113 Z2713 113)⟩,⟨⟨Z251,Z3863,Z251,Z251⟩,⟨Z1243,Z6218,Z1243,Z1243⟩,⟨Z2203,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2203,Z2203⟩,Z2852⟩,⟨⟨(R Z404 u104 104),(R (R Z5079 u14 14) u78 78),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1506,(R (R Z6747 u64 64) u128 128),Z1506,Z1506⟩,⟨(R u109 Z2320 109),Z7570,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z823,(R (R Z5161 u14 14) u78 78),Z823,Z823⟩,⟨(R Z1755 u33 33),Z6941,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2549 113),(R Z7774 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z5560 u23 23) u87 87),Z1107,Z1107⟩,⟨Z2020,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2020,Z2020⟩,Z2759⟩,⟨⟨Z296,(R (R Z4751 u14 14) u78 78),Z296,Z296⟩,⟨(R (R Z1301 u81 81) u90 90),Z6320,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2228 107),Z7423,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2893⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5098 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),Z6788,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2356 109),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5177 u14 14) u78 78),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u107 Z1815 107),(R (R Z6981 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2591 49),Z7828,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3760,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1134,Z5775,Z1134,Z1134⟩,⟨Z2057,(R Z7307 u16 16),Z2057,Z2057⟩,Z2779⟩,⟨⟨(R Z349 u87 87),Z4793,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1388 92),Z6476,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2245 43),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2967⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z5128 u14 14) u78 78),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1604,(R (R Z6838 u64 64) u128 128),Z1604,Z1604⟩,⟨(R Z2456 u64 64),(R (R Z7672 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z993,(R (R Z5194 u23 23) u87 87),Z993,Z993⟩,⟨Z1862,(R Z7044 u30 30),Z1862,Z1862⟩,⟨Z2650,(R (R Z7851 u64 64) u128 128),Z2650,Z2650⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,(R (R Z5335 u23 23) u87 87),Z1028,Z1028⟩,⟨(R u109 Z1931 109),(R Z7186 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2674⟩,⟨⟨(R u1 Z206 1),Z3821,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1217,Z6048,Z1217,Z1217⟩,⟨Z2175,(R Z7345 u16 16),Z2175,Z2175⟩,(R Z2835 u87 87)⟩,⟨⟨Z382,(R (R Z5065 u14 14) u78 78),Z382,Z382⟩,⟨Z1477,Z6694,Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R Z7531 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u43 Z3016 43)⟩,⟨⟨Z755,(R (R Z5149 u14 14) u78 78),Z755,Z755⟩,⟨(R u92 Z1656 92),(R Z6919 u16 16),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7711 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1089 u81 81) u87 87),Z5489,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1989,(R Z7239 u30 30),Z1989,Z1989⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z269 u14 14),Z3873,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1247,(R Z6236 u16 16),Z1247,Z1247⟩,⟨(R u43 Z2211 43),Z7403,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5083 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,Z6760,Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z827 u78 78),(R (R Z5165 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1771,(R (R Z6958 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z7785 u30 30) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1122,(R (R Z5568 u23 23) u87 87),Z1122,Z1122⟩,⟨Z2041,(R (R Z7289 u64 64) u128 128),Z2041,Z2041⟩,Z2764⟩,⟨⟨Z300,(R (R Z4756 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1306 u81 81),(R (R Z6346 u64 64) u128 128),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u107 Z2233 107),Z7429,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87),Z512,Z512⟩,⟨Z1576,Z6795,Z1576,Z1576⟩,⟨(R u109 Z2361 109),(R (R Z7631 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z970,(R (R Z5181 u14 14) u78 78),Z970,Z970⟩,⟨(R u107 Z1828 107),(R Z7004 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7834 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨Z1138,Z5857,Z1138,Z1138⟩,⟨Z2061,(R Z7320 u16 16),Z2061,Z2061⟩,Z2783⟩,⟨⟨Z353,Z4868,Z353,Z353⟩,⟨(R u92 Z1392 92),Z6516,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2983⟩,⟨⟨(R u45 Z631 45),(R (R Z5132 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1611,(R (R Z6868 u64 64) u128 128),Z1611,Z1611⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R Z7677 u64 64) u104 104) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3193⟩,⟨⟨Z1001,(R (R Z5225 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1877,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1877,Z1877⟩,Z2654,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3578,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u92 Z1032 92),Z5384,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1956,(R Z7193 u30 30),Z1956,Z1956⟩,Z2678⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1221,Z6074,Z1221,Z1221⟩,⟨Z2179,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2179,Z2179⟩,(R Z2839 u87 87)⟩,⟨⟨Z390,(R (R Z5069 u14 14) u78 78),Z390,Z390⟩,⟨Z1494,(R (R Z6710 u64 64) u128 128),Z1494,Z1494⟩,⟨(R u45 Z2311 45),(R (R Z7551 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z772,(R (R Z5153 u14 14) u78 78),Z772,Z772⟩,⟨(R u92 Z1663 92),(R Z6927 u16 16),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2525 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5532 u23 23) u87 87),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R Z1993 u104 104),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2746⟩,⟨⟨(R Z273 u14 14),Z3878,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1251 u87 87),(R Z6264 u16 16),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2216 43),Z7411,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2873⟩,⟨⟨(R u65 Z449 65),(R (R Z5087 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1547,(R Z6766 u16 16),Z1547,Z1547⟩,⟨(R u109 Z2328 109),(R Z7598 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u92 Z3087 92)⟩,⟨⟨(R Z906 u17 17),(R (R Z5169 u14 14) u78 78),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1778 u97 97),Z6964,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2557 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1126,(R (R Z5583 u23 23) u87 87),Z1126,Z1126⟩,⟨(R Z2047 u104 104),(R Z7294 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2771⟩,⟨⟨Z328,(R (R Z4760 u14 14) u78 78),Z328,Z328⟩,⟨(R u26 Z1327 26),Z6386,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2237 107),(R Z7435 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2949⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,(R (R Z6817 u64 64) u128 128),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7639,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5185 u14 14) u78 78),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1841,Z7019,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3462⟩⟩,⟨⟨⟨Z180,Z3774,Z180,Z180⟩,⟨Z1142,Z5956,Z1142,Z1142⟩,⟨Z2065,(R Z7327 u16 16),Z2065,Z2065⟩,Z2787⟩,⟨⟨Z359,Z4881,Z359,Z359⟩,⟨Z1397,(R Z6574 u30 30),Z1397,Z1397⟩,⟨(R u107 Z2269 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2993⟩,⟨⟨(R u109 Z659 109),(R (R Z5137 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1620 u87 87),Z6879,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3204⟩,⟨⟨Z1016,Z5255,Z1016,Z1016⟩,⟨(R Z1884 u104 104),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2662,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5421 u23 23) u87 87),Z1038,Z1038⟩,⟨Z1964,Z7211,Z1964,Z1964⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1239,Z6094,Z1239,Z1239⟩,⟨Z2199,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2199,Z2199⟩,Z2844⟩,⟨⟨Z400,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),Z400,Z400⟩,⟨Z1498,Z6724,Z1498,Z1498⟩,⟨(R u109 Z2315 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z776,(R (R Z5157 u14 14) u78 78),Z776,Z776⟩,⟨Z1731,Z6934,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z7769 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,(R (R Z5541 u23 23) u87 87),Z1099,Z1099⟩,⟨Z2006,Z7274,Z2006,Z2006⟩,Z2754⟩,⟨⟨Z286,Z3883,Z286,Z286⟩,⟨(R u26 Z1255 26),Z6296,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2224 43),Z7418,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2889 u104 104)⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5093 u14 14) u78 78),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u45 Z2332 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5173 u14 14) u78 78),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1782 u97 97),(R Z6973 u30 30),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2578 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,Z5746,Z1130,Z1130⟩,⟨Z2053,(R Z7300 u16 16),Z2053,Z2053⟩,Z2775⟩,⟨⟨Z335,(R (R Z4765 u14 14) u78 78),Z335,Z335⟩,⟨Z1360,(R (R Z6448 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u107 Z2241 107),(R Z7453 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2960⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1598 u23 23),Z6827,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7656 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3153⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5189 u14 14) u78 78),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1853,Z7032,Z1853,Z1853⟩,⟨Z2645,(R (R Z7845 u64 64) u128 128),Z2645,Z2645⟩,Z3467⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3799,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1146,Z6010,Z1146,Z1146⟩,⟨Z2069,(R (R Z7334 u16 16) u30 30),Z2069,Z2069⟩,Z2815⟩,⟨⟨Z366,Z4898,Z366,Z366⟩,⟨(R u92 Z1448 92),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2274 107),(R Z7506 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z665 u78 78),(R (R Z5141 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1625,(R (R Z6900 u64 64) u128 128),Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u92 Z1020 92),Z5306,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1889 u104 104),(R (R Z7171 u64 64) u128 128),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2666,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3563,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1025,(R (R Z5330 u23 23) u87 87),Z1025,Z1025⟩,⟨(R u109 Z1924 109),(R (R Z7179 u16 16) u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2671⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1214,(R Z6040 u16 16),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2827⟩,⟨⟨(R Z378 u16 16),(R (R Z5062 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),Z6682,(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u45 Z2301 45),Z7517,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z750,(R (R Z5146 u14 14) u78 78),Z750,Z750⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6916 u64 64) u128 128),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z7707,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1068 u17 17) u23 23),Z5481,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1986,(R Z7229 u30 30),Z1986,Z1986⟩,(R u113 Z2714 113)⟩,⟨⟨Z263,Z3864,Z263,Z263⟩,⟨Z1244,(R (R Z6230 u64 64) u128 128),Z1244,Z1244⟩,⟨Z2204,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2853⟩,⟨⟨(R Z405 u104 104),(R (R Z5080 u14 14) u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1507,Z6749,Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z7571,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5162 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1756 u33 33),Z6942,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2550 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R (R Z5562 u23 23) u87 87),Z1108,Z1108⟩,⟨Z2021,Z7283,Z2021,Z2021⟩,Z2760⟩,⟨⟨(R Z297 u78 78),(R (R Z4752 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1302 u81 81) u90 90),Z6330,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2229 107),(R Z7425 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5099 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1572,Z6791,Z1572,Z1572⟩,⟨(R u109 Z2357 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5178 u14 14) u78 78),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u107 Z1818 107),Z6984,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3761,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1135,Z5779,Z1135,Z1135⟩,⟨Z2058,(R Z7308 u16 16),Z2058,Z2058⟩,Z2780⟩,⟨⟨(R Z350 u87 87),Z4806,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1389 92),(R (R Z6490 u64 64) u128 128),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7467 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2973⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5129 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1605,(R Z6848 u30 30),Z1605,Z1605⟩,⟨(R Z2457 u16 16),(R Z7673 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z995,Z5203,Z995,Z995⟩,⟨Z1866,(R (R Z7052 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2651,(R (R Z7852 u64 64) u128 128),Z2651,Z2651⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1029 92),(R (R Z5338 u23 23) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1939 u97 97),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2675⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1218,Z6058,Z1218,Z1218⟩,⟨Z2176,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R Z2836 u87 87)⟩,⟨⟨Z384,(R (R Z5066 u14 14) u78 78),Z384,Z384⟩,⟨(R Z1489 u30 30),(R (R Z6698 u64 64) u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2308 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u43 Z3018 43)⟩,⟨⟨Z756,(R (R Z5150 u14 14) u78 78),Z756,Z756⟩,⟨(R u92 Z1657 92),(R Z6920 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2522,Z7714,Z2522,Z2522⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5490,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R Z1990 u104 104),(R (R Z7247 u64 64) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u113 Z2725 113)⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨(R Z1248 u87 87),(R Z6244 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2212 43),(R Z7405 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5084 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,Z6762,Z1516,Z1516⟩,⟨(R u109 Z2325 109),Z7580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5166 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1772,Z6959,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1123,(R (R Z5574 u23 23) u87 87),Z1123,Z1123⟩,⟨(R Z2043 u104 104),(R (R Z7291 u64 64) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2768⟩,⟨⟨Z309,(R (R Z4757 u14 14) u78 78),Z309,Z309⟩,⟨(R u26 Z1315 26),(R (R Z6348 u64 64) u128 128),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2234 107),Z7430,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1578,Z6801,Z1578,Z1578⟩,⟨(R u109 Z2363 109),(R (R Z7632 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z971,(R (R Z5182 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1833 u97 97),(R Z7005 u30 30),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2612 113),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3437⟩⟩,⟨⟨⟨Z173,Z3765,Z173,Z173⟩,⟨Z1139,Z5858,Z1139,Z1139⟩,⟨Z2062,(R Z7321 u16 16),Z2062,Z2062⟩,Z2784⟩,⟨⟨Z354,Z4870,Z354,Z354⟩,⟨(R u92 Z1393 92),Z6518,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2250 43),Z7480,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2984⟩,⟨⟨(R u45 Z633 45),(R (R Z5133 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1614,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1614,Z1614⟩,⟨(R Z2483 u104 104),Z7678,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3201⟩,⟨⟨Z1002,(R (R Z5230 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1878,(R Z7073 u30 30),Z1878,Z1878⟩,Z2659,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1033 92),Z5409,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1958,Z7198,Z1958,Z1958⟩,Z2679⟩,⟨⟨(R u65 Z231 65),Z3845,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1224 u23 23),Z6076,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2195,(R Z7375 u16 16),Z2195,Z2195⟩,Z2840⟩,⟨⟨Z391,(R (R Z5070 u14 14) u78 78),Z391,Z391⟩,⟨Z1495,(R (R Z6712 u64 64) u128 128),Z1495,Z1495⟩,⟨(R u45 Z2312 45),(R Z7552 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z773,(R (R Z5154 u14 14) u78 78),Z773,Z773⟩,⟨Z1665,(R Z6928 u16 16),Z1665,Z1665⟩,⟨(R u49 Z2526 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z5533 u23 23) u87 87),Z1095,Z1095⟩,⟨Z1994,Z7267,Z1994,Z1994⟩,Z2748⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R Z1252 u87 87),(R Z6280 u16 16),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2221 43),Z7412,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2879⟩,⟨⟨Z455,(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),Z455,Z455⟩,⟨Z1549,(R Z6767 u16 16),Z1549,Z1549⟩,⟨Z2329,(R (R Z7599 u30 30) u104 104),Z2329,Z2329⟩,(R u92 Z3093 92)⟩,⟨⟨Z921,(R (R Z5170 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1779 u97 97),Z6967,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2558 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z5658,Z1127,Z1127⟩,⟨Z2048,(R Z7295 u16 16),Z2048,Z2048⟩,Z2772⟩,⟨⟨Z330,(R (R Z4761 u14 14) u78 78),Z330,Z330⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R Z6400 u64 64) u128 128),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u107 Z2238 107),Z7436,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1585,Z6818,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7642 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5186 u14 14) u78 78),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1847,(R (R Z7021 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3463⟩⟩,⟨⟨⟨Z183,Z3793,Z183,Z183⟩,⟨Z1143,Z5970,Z1143,Z1143⟩,⟨Z2066,(R Z7328 u16 16),Z2066,Z2066⟩,Z2789⟩,⟨⟨Z360,Z4891,Z360,Z360⟩,⟨Z1412,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u109 Z660 109),(R (R Z5138 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1622 u87 87),(R (R Z6880 u64 64) u128 128),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2490 49),Z7682,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u92 Z1017 92),Z5263,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1885 u104 104),(R (R Z7157 u64 64) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2663,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R (R Z5423 u23 23) u87 87),Z1042,Z1042⟩,⟨Z1967,(R (R Z7214 u64 64) u128 128),Z1967,Z1967⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1240,(R (R Z6098 u64 64) u128 128),Z1240,Z1240⟩,⟨Z2200,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2200,Z2200⟩,Z2846⟩,⟨⟨(R Z401 u104 104),(R (R Z5076 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1499,Z6729,Z1499,Z1499⟩,⟨(R u109 Z2316 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z811,(R (R Z5158 u14 14) u78 78),Z811,Z811⟩,⟨Z1742,(R Z6937 u30 30),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z7771 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3322⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,⟨Z1101,(R (R Z5547 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2015,Z7276,Z2015,Z2015⟩,Z2756⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨Z1292,Z6304,Z1292,Z1292⟩,⟨(R u43 Z2225 43),Z7419,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5094 u14 14) u78 78),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1568 u78 78) u90 90),Z6779,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u45 Z2334 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3105⟩,⟨⟨(R Z932 u81 81),(R (R Z5174 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1784,Z6974,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,Z5750,Z1131,Z1131⟩,⟨Z2054,(R Z7303 u16 16),Z2054,Z2054⟩,Z2776⟩,⟨⟨Z341,(R (R Z4766 u14 14) u78 78),Z341,Z341⟩,⟨Z1371,(R Z6460 u30 30),Z1371,Z1371⟩,⟨Z2242,(R Z7456 u30 30),Z2242,Z2242⟩,(R u26 Z2962 26)⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1599,(R (R Z6828 u64 64) u128 128),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3158⟩,⟨⟨Z989,(R (R Z5190 u14 14) u78 78),Z989,Z989⟩,⟨Z1856,(R (R Z7033 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2646,(R (R Z7847 u64 64) u128 128),Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨Z190,Z3800,Z190,Z190⟩,⟨Z1147,Z6012,Z1147,Z1147⟩,⟨Z2072,(R Z7335 u16 16),Z2072,Z2072⟩,Z2816⟩,⟨⟨Z369,Z4901,Z369,Z369⟩,⟨(R u92 Z1457 92),Z6612,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 Z2276 107),Z7507,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z2998 u90 90)⟩,⟨⟨Z724,(R (R Z5142 u14 14) u78 78),Z724,Z724⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6902,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7687 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3209⟩,⟨⟨Z1021,Z5310,Z1021,Z1021⟩,⟨Z1890,(R Z7173 u16 16),Z1890,Z1890⟩,Z2667,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30426 ok30426)
