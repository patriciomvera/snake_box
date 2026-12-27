import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s20170 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7379409281792660979736) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 1153029266142167052) (lf 57728185999399) (lf 57728185999399)) (lf 2023623) (lf 3227913)) (node (node (lf 7379382255801213173892) (lf 8265042157312772997160) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684927125) (lf 140750643003460) (lf 12684927125) (lf 12684927125)) (lf 1827023) (lf 3440975)) (node (node (lf 114908697059469) (lf 950352989795991572) (lf 114908697059469) (lf 114908697059469)) (node (lf 13893181639) (lf 140751447654448) (lf 13893181639) (lf 13893181639)) (lf 13282128667113555558440) (lf 1134996725959720976)) (node (node (lf 10671579275) (lf 140746615619592) (lf 10671579275) (lf 10671579275)) (lf 1712209) (lf 2023667) (lf 954876383787122766))) (node (node (node (lf 872488965) (lf 9297996766251510611992) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 882793497827508244) (lf 128104447385737) (lf 128104447385737)) (lf 14564368537) (lf 3440925)) (node (node (lf 1155085) (lf 9371846811632964010042) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 936838887815643172) (lf 1531963) (lf 1531963)) (lf 942183) (lf 3408225)) (node (node (lf 1677893651) (lf 950367284923760682) (lf 1677893651) (lf 1677893651)) (node (lf 114912455598217) (lf 1071986466303623276) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 1144021517937393688)) (node (node (lf 88521357615247) (lf 1153002877862707212) (lf 88521357615247) (lf 88521357615247)) (lf 15101206735) (lf 16980599027) (lf 1144052852273938499))) (node (node (node (lf 13221798021) (lf 9372080980121890029592) (lf 13221798021) (lf 13221798021)) (node (lf 7315218469) (lf 90170691403812) (lf 7315218469) (lf 7315218469)) (lf 2056413) (lf 3260711)) (node (node (lf 43431850270731) (lf 8265096218100487585864) (lf 43431850270731) (lf 43431850270731)) (node (lf 16980091067) (lf 1062952877293404198) (lf 16980091067) (lf 16980091067)) (lf 1876069) (lf 3375481)) (node (node (lf 10268893331) (lf 140751447679056) (lf 10268893331) (lf 10268893331)) (lf 100344237589254090412032012) (lf 1958095) (lf 878304193193394216)) (node (node (lf 319523) (lf 7674584201973245181964) (lf 319523) (lf 319523)) (lf 1990867) (lf 141304224768237) (lf 8264852992934283558928))) (node (node (node (lf 79791760605864921497911300) (lf 9298077834343338311710) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 167129056083984) (lf 97867272699952) (lf 167129056083984) (lf 167129056083984)) (lf 761941) (lf 3244351)) (node (node (lf 1187857) (lf 9298167932724164952142) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 4161208368) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3383707)) (node (node (lf 10330573028832560988168) (lf 738665108900970504) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8707854107422429315212) (lf 16443662515) (lf 1008913531397734458)) (node (node (lf 11342766215) (lf 1062926485121531916) (lf 11342766215) (lf 11342766215)) (lf 680007) (lf 17249067233) (lf 9371783738148436525072)))) (node (node (node (node (lf 1204357) (lf 8264852997332330070040) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 1153055654421626892) (lf 57727649128485) (lf 57727649128485)) (lf 6510288981) (lf 3408145)) (node (node (lf 7379454317793767399556) (lf 9298077839840896450600) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103366039732372) (lf 1071986464424575084) (lf 103366039732372) (lf 103366039732372)) (lf 12986944728738600517712) (lf 3424597)) (node (node (lf 114909770817677) (lf 17181179987) (lf 114909770817677) (lf 114909770817677)) (node (lf 40136939708425) (lf 114361826410552) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521) (lf 711652308504789016)) (node (node (lf 837756402512576650) (lf 1062952875280138248) (lf 837756402512576650) (lf 837756402512576650)) (lf 53331750412361) (lf 7986913337) (lf 1008922875703066708))) (node (node (node (lf 1409392645) (lf 9371846792941266337816) (lf 1409392645) (lf 1409392645)) (node (lf 127554691563656) (lf 846770198366470164) (lf 127554691563656) (lf 127554691563656)) (lf 761931) (lf 3359007)) (node (node (lf 5167521805) (lf 9298077849736501100602) (lf 5167521805) (lf 5167521805)) (node (lf 11585104749883086422042) (lf 103365099323428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990885) (lf 3539297)) (node (node (lf 10268876947) (lf 1098994318964588586) (lf 10268876947) (lf 10268876947)) (node (lf 8560226109437932765320) (lf 1062977062656868414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941) (lf 878304192522305566)) (node (node (lf 999887088878010510) (lf 87970325856268) (lf 999887088878010510) (lf 999887088878010510)) (lf 114912724066449) (lf 17114816747) (lf 7379382255796850196496))) (node (node (node (lf 9597689991) (lf 7379535385880762466334) (lf 9597689991) (lf 9597689991)) (node (lf 7315267597) (lf 765703206855852070) (lf 7315267597) (lf 7315267597)) (lf 1728667) (lf 3506477)) (node (node (lf 9961593089371192508422) (lf 9371954905720602493000) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 174830805049402) (lf 1062942977795948586) (lf 174830805049402) (lf 174830805049402)) (lf 7852630117) (lf 3473785)) (node (node (lf 10671546515) (lf 846753704886501384) (lf 10671546515) (lf 10671546515)) (lf 130305886871693) (lf 17248936145) (lf 1135014319756378152)) (node (node (lf 1368227) (lf 846767998806310924) (lf 1368227) (lf 1368227)) (lf 102762974726248130400632900) (lf 9445872513899808129212) (lf 7379454313390888255504))) (node (node (node (lf 110510650499207) (lf 9298113863140357341214) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289920815357025861650) (lf 107762877497392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 15101305045) (lf 3178821)) (node (node (lf 44531361898505) (lf 9371954912317672259668) (lf 44531361898505) (lf 44531361898505)) (node (lf 117111747322053) (lf 130849266139184) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 734170311808974864)) (node (node (lf 119307817394313) (lf 1153011673687425032) (lf 119307817394313) (lf 119307817394313)) (lf 61028197556295) (lf 8389566565) (lf 918844288233209928)) (node (node (lf 1368199) (lf 103363488710668) (lf 1368199) (lf 1368199)) (lf 581655) (lf 2105597) (lf 8265060158517142978576)))) (node (node (node (node (lf 1597575) (lf 7379454317788934766616) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 936826793187737614) (lf 31339370061833) (lf 31339370061833)) (lf 6510288969) (lf 3277077)) (node (node (lf 10403029131) (lf 9298167911833444024360) (lf 10403029131) (lf 10403029131)) (node (lf 134153036398740) (lf 765702099828031524) (lf 134153036398740) (lf 134153036398740)) (lf 1585320401457315920) (lf 3359063)) (node (node (lf 936836693155233928) (lf 122608164306980) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 57729796874249) (lf 129754989428798) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 837753098071392280)) (node (node (lf 156136825372684) (lf 8707800026287440527368) (lf 156136825372684) (lf 156136825372684)) (lf 44535388905489) (lf 1693418338862694456) (lf 1144030862041055299))) (node (node (node (lf 10000343173) (lf 9371864807339775852568) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 1153029266679037972) (lf 15772115115) (lf 15772115115)) (lf 1007699) (lf 3490079)) (node (node (lf 112709673787525) (lf 9371873833230728282170) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816351084699) (lf 882808892064038948) (lf 102816351084699) (lf 102816351084699)) (lf 1990887) (lf 3309923)) (node (node (lf 117108257235077) (lf 114354779979832) (lf 117108257235077) (lf 117108257235077)) (lf 5302231115) (lf 69826438324303) (lf 954849988058570782)) (node (node (lf 10805829777) (lf 1044923083876270092) (lf 10805829777) (lf 10805829777)) (lf 15101206729) (lf 9372081034555501134010) (lf 8264825971336519286800))) (node (node (node (lf 7305658333200028598407) (lf 8264979101420431556638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419495) (lf 93469226172458) (lf 16040419495) (lf 16040419495)) (lf 9224371956932425629850) (lf 3277107)) (node (node (lf 9731956871) (lf 9298113888429124780108) (lf 9731956871) (lf 9731956871)) (node (lf 17181409440) (lf 936852087995236394) (lf 17181409440) (lf 17181409440)) (lf 6778560549) (lf 3375485)) (node (node (lf 1237127) (lf 1152999579059339272) (lf 1237127) (lf 1237127)) (lf 130306960629957) (lf 140753462198504) (lf 918836583665786938)) (node (node (lf 10773348921001831055364) (lf 765688906628022284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 134704470204565) (lf 14093884496544902398014) (lf 9297915697060171284496))) (node (node (node (lf 110510650499205) (lf 9372080983420424912926) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550824083) (lf 130852622024752) (lf 12550824083) (lf 12550824083)) (lf 16980353237) (lf 3293509)) (node (node (lf 44533509398541) (lf 950373879711924232) (lf 44533509398541) (lf 44533509398541)) (node (lf 117111478853765) (lf 114361826410544) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 837759150552727568)) (node (node (lf 972865490711134344) (lf 74770549178376) (lf 972865490711134344) (lf 972865490711134344)) (lf 100948774286038799349235726) (lf 16443662549) (lf 1135017070347386952)) (node (node (lf 26940786663461) (lf 936852085981970444) (lf 26940786663461) (lf 26940786663461)) (lf 1827033) (lf 3227907) (lf 9371873810140984098832)))) (node (node (node (node (lf 1335443) (lf 7527109335172172431384) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 9002947934765865107470) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5973286937) (lf 3473689)) (node (node (lf 11476787339) (lf 7600959380553625829434) (lf 11476787339) (lf 11476787339)) (node (lf 135251876954262) (lf 1153014974101405732) (lf 135251876954262) (lf 135251876954262)) (lf 8302034753247350751392) (lf 3440987)) (node (node (lf 12013707411) (lf 950357389318963242) (lf 12013707411) (lf 12013707411)) (node (lf 99135754527527676485877768) (lf 1044949475376562256) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787) (lf 927848735823216664)) (node (node (lf 10551960965571011592206) (lf 639588116121894924) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 123709085573325) (lf 8523849851) (lf 1144037461594194016))) (node (node (node (lf 11074117765) (lf 9298113859841822457880) (lf 11074117765) (lf 11074117765)) (node (lf 3288686629) (lf 765702107344224292) (lf 3288686629) (lf 3288686629)) (lf 1007643) (lf 3309861)) (node (node (lf 112159850864778) (lf 9298167921729048674362) (lf 112159850864778) (lf 112159850864778)) (node (lf 1126003273486450842) (lf 140750106165284) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1925315) (lf 3285391)) (node (node (lf 1237015) (lf 129757338894444) (lf 1237015) (lf 1237015)) (lf 1679437) (lf 17114718439) (lf 1008913529518686238)) (node (node (lf 15100813465) (lf 6272631652368769122316) (lf 15100813465) (lf 15100813465)) (lf 8265082710607389065360) (lf 1711436586065756252) (lf 6862900443329807499280))) (node (node (node (lf 40133852274697) (lf 8265042151815214858270) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853293572238) (lf 882798996190953514) (lf 130853293572238) (lf 130853293572238)) (lf 8389402717) (lf 3277113)) (node (node (lf 10671480971) (lf 9372081008709192351820) (lf 10671480971) (lf 10671480971)) (node (lf 1614019) (lf 140750106214442) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3473789)) (node (node (lf 31337759285257) (lf 87970057420808) (lf 31337759285257) (lf 31337759285257)) (lf 8707854109071898132676) (lf 140753327947984) (lf 954865386523361338)) (node (node (lf 1368103) (lf 103363488645132) (lf 1368103) (lf 1368103)) (lf 9002984002601856041108) (lf 1153061709118554334) (lf 7600896307069098344464))) (node (node (node (lf 92919001391241) (lf 7822257249148155150376) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443220147) (lf 129753110380600) (lf 16443220147) (lf 16443220147)) (lf 778319) (lf 3375437)) (node (node (lf 10035389090457605750796) (lf 116011094343692) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8412634141899923931268) (lf 17181409328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959) (lf 918841536031588368)) (node (node (lf 221195) (lf 140746615554056) (lf 221195) (lf 221195)) (lf 8191291231262545068174) (lf 1135041812513980628) (lf 1008918477656555596)) (node (node (lf 31339370061863) (lf 140750105968652) (lf 31339370061863) (lf 31339370061863)) (lf 2023635) (lf 3293443) (lf 9298167898639304491024))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7526983234382605828120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 8707800028486463782924) (lf 57727112241161) (lf 57727112241161)) (lf 1630359) (lf 3293449)) (node (node (lf 7379454313395251101828) (lf 7600977385056530694184) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443220133) (lf 140751448309840) (lf 16443220133) (lf 16443220133)) (lf 2089183) (lf 3457359)) (node (node (lf 114909770817679) (lf 116011094409236) (lf 114909770817679) (lf 114909770817679)) (node (lf 13490512007) (lf 140753058463792) (lf 13490512007) (lf 13490512007)) (lf 15638257833) (lf 1135014318145765392)) (node (node (lf 12550660251) (lf 882808890184990728) (lf 12550660251) (lf 12550660251)) (lf 44535523156041) (lf 17114783975) (lf 1008919579315667022))) (node (node (node (lf 1409359877) (lf 9371783742546483036184) (lf 1409359877) (lf 1409359877)) (node (lf 92919873962120) (lf 1062937482922655764) (lf 92919873962120) (lf 92919873962120)) (lf 15101272265) (lf 3473693)) (node (node (lf 1140957195) (lf 7600977394952135344186) (lf 1140957195) (lf 1140957195)) (node (lf 34638576115755) (lf 1044925280483147812) (lf 34638576115755) (lf 34638576115755)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 1677893637) (lf 950373881993625642) (lf 1677893637) (lf 1677893637)) (node (lf 128106595131529) (lf 1099008064067895404) (lf 128106595131529) (lf 128106595131529)) (lf 8389501035) (lf 878294296917508126)) (node (node (lf 8191075032088930599054) (lf 738678309214519308) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14027448465) (lf 16980599019) (lf 1144052856904466556))) (node (node (node (lf 7231862348606289805445) (lf 7822176178857304195102) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315218445) (lf 882795697656070180) (lf 7315218445) (lf 7315218445)) (lf 1810587) (lf 3326247)) (node (node (lf 43432789811215) (lf 9298113886230101524552) (lf 43432789811215) (lf 43432789811215)) (node (lf 2072765) (lf 93462246850602) (lf 2072765) (lf 2072765)) (lf 7315726437) (lf 3408249)) (node (node (lf 10671562903) (lf 5239505895649074839560) (lf 10671562903) (lf 10671562903)) (lf 100344827939109294114947084) (lf 17114718415) (lf 918841537642201128)) (node (node (lf 352291) (lf 8707601870102859120652) (lf 352291) (lf 352291)) (lf 1728659) (lf 141304224719085) (lf 9297870661063897497616))) (node (node (node (lf 79791760605869319544422404) (lf 7822347315643144585246) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 10737877040) (lf 1466419) (lf 1466419)) (lf 8389369933) (lf 3326271)) (node (node (lf 9346855575561) (lf 9371954909019137376334) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681079912863791333380) (lf 114354578456624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3408255)) (node (node (lf 10330573028832560971784) (lf 846766899026231304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8707854109071898083468) (lf 16846315699) (lf 1135014320964337722)) (node (node (lf 15503532199) (lf 1098955282677366796) (lf 15503532199) (lf 15503532199)) (lf 679959) (lf 2105599) (lf 7822320286348798918672)))) (node (node (node (node (lf 1335429) (lf 9297870665461944008728) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 936836692953399310) (lf 31338833158153) (lf 31338833158153)) (lf 5973385289) (lf 3457297)) (node (node (lf 1006739467) (lf 8265096200508301541416) (lf 1006739467) (lf 1006739467)) (node (lf 134153036513444) (lf 140753864228980) (lf 134153036513444) (lf 134153036513444)) (lf 12986944728738600517712) (lf 3473749)) (node (node (lf 720655664502898824) (lf 17181696160) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 57729796874309) (lf 127555966140472) (lf 57729796874309) (lf 57729796874309)) (lf 15638012073) (lf 878288798956634136)) (node (node (lf 156132396138508) (lf 936823494652968968) (lf 156132396138508) (lf 156132396138508)) (lf 44535523123217) (lf 7986815033) (lf 1008922877850550356))) (node (node (node (lf 2483200005) (lf 7822338305145354944536) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 103364025516052) (lf 1400875) (lf 1400875)) (lf 1007709) (lf 3408159)) (node (node (lf 106501) (lf 9371864826031473524794) (lf 106501) (lf 106501)) (node (lf 103916399648939) (lf 1044925280483213348) (lf 103916399648939) (lf 103916399648939)) (lf 1876163) (lf 3162467)) (node (node (lf 117108257235091) (lf 14161510448) (lf 117108257235091) (lf 117108257235091)) (node (lf 8560262142083443769480) (lf 9002947964452679057476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980484301) (lf 900827138461597726)) (node (node (lf 999886538786652302) (lf 103364831576076) (lf 999886538786652302) (lf 999886538786652302)) (lf 15101206733) (lf 17114816699) (lf 7526956208386795044880))) (node (node (node (lf 11208302727) (lf 7527109338470707314718) (lf 11208302727) (lf 11208302727)) (node (lf 7315169293) (lf 91270202916902) (lf 7315169293) (lf 7315169293)) (lf 2056395) (lf 3178801)) (node (node (lf 87420906365067) (lf 9372081006510169096264) (lf 87420906365067) (lf 87420906365067)) (node (lf 17248526497) (lf 140748897255466) (lf 17248526497) (lf 17248526497)) (lf 7315693637) (lf 3506553)) (node (node (lf 1237139) (lf 7674476113383164837896) (lf 1237139) (lf 1237139)) (lf 114912724033677) (lf 17248919785) (lf 1144021519011135528)) (node (node (lf 1400995) (lf 765688905688498188) (lf 1400995) (lf 1400995)) (lf 102762089264516544363790356) (lf 9335178535360133824700) (lf 7527028265980833103888))) (node (node (node (lf 92919001325703) (lf 9371900839435329765406) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532083) (lf 114359947362352) (lf 1532083) (lf 1532083)) (lf 15101305037) (lf 3195205)) (node (node (lf 44533509398543) (lf 9372081013107238862932) (lf 44533509398543) (lf 44533509398543)) (node (lf 125907840344261) (lf 17180327984) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535) (lf 878285499884830736)) (node (node (lf 720660063086346376) (lf 747672308155727880) (lf 720660063086346376) (lf 720660063086346376)) (lf 61028197556239) (lf 8389566549) (lf 927851487487967304)) (node (node (lf 1892519) (lf 1062926485121597452) (lf 1892519) (lf 1892519)) (lf 974871) (lf 17249050849) (lf 9298077826646756917264)))) (node (node (node (node (lf 1204363) (lf 7822176175558769311768) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 103363622928398) (lf 57728186064937) (lf 57728186064937)) (lf 794713) (lf 3293461)) (node (node (lf 11476770955) (lf 9371954888128416448552) (lf 11476770955) (lf 11476770955)) (node (lf 11946737814) (lf 846770199440212004) (lf 11946737814) (lf 11946737814)) (lf 123709622460577) (lf 3424599)) (node (node (lf 936836693155217544) (lf 950352991003951142) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 99135754527527676485877828) (lf 936856487249707076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846266603) (lf 878304192119652376)) (node (node (lf 1279072873453092876) (lf 9002947931467330224136) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 53331750395921) (lf 1693418338057388088) (lf 1144030866671910996))) (node (node (node (lf 11074084997) (lf 9298086838244058185752) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 1153035863748902932) (lf 15771984011) (lf 15771984011)) (lf 679963) (lf 3522847)) (node (node (lf 79174300680324) (lf 8265096210403906191418) (lf 79174300680324) (lf 79174300680324)) (node (lf 138001260109995) (lf 1044938478649671716) (lf 138001260109995) (lf 138001260109995)) (lf 1892547) (lf 3342691)) (node (node (lf 14295441557) (lf 107764756668484) (lf 14295441557) (lf 14295441557)) (lf 13893214411) (lf 69826438291535) (lf 954849988058832926)) (node (node (lf 123705863954577) (lf 1062937482385784844) (lf 123705863954577) (lf 123705863954577)) (lf 123709085524113) (lf 2072701) (lf 9297843639466133225488))) (node (node (node (lf 1122313) (lf 9297996769550045495326) (lf 1122313) (lf 1122313)) (node (lf 16040419471) (lf 801734202898137130) (lf 16040419471) (lf 16040419471)) (lf 1810525) (lf 3309875)) (node (node (lf 10671497359) (lf 9371900864724097204300) (lf 10671497359) (lf 10671497359)) (node (lf 2097312) (lf 1044938479052324906) (lf 2097312) (lf 2097312)) (lf 15906709733) (lf 3391869)) (node (node (lf 1253401) (lf 7674512142180183867400) (lf 1253401) (lf 1253401)) (lf 121509793800333) (lf 130857723298000) (lf 918841538850160698)) (node (node (lf 11342749829) (lf 8707628891700623392780) (lf 11342749829) (lf 11342749829)) (lf 9003002018649834406084) (lf 115457101795695841518534718) (lf 9371702673355143708688))) (node (node (node (lf 92919001325701) (lf 7379535391378320605224) (lf 92919001325701) (lf 92919001325701)) (node (lf 16308986035) (lf 134151156957232) (lf 16308986035) (lf 16308986035)) (lf 16980353229) (lf 3408201)) (node (node (lf 44533509398537) (lf 1004417075240370184) (lf 44533509398537) (lf 44533509398537)) (node (lf 125908377247941) (lf 127555966140464) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 837748700024881168)) (node (node (lf 972865490711117960) (lf 103363220209672) (lf 972865490711117960) (lf 972865490711117960)) (lf 100949364644900102929465358) (lf 16980549861) (lf 927853686511222860)) (node (node (lf 31338833174565) (lf 1044938477039058956) (lf 31338833174565) (lf 31338833174565)) (lf 1777863) (lf 3252619) (lf 8265096187314162008080)))) (node (node (node (node (lf 1597587) (lf 7600896311467144855576) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1153035863346249742) (lf 92919941079177) (lf 92919941079177)) (lf 729113) (lf 3490073)) (node (node (lf 11476885643) (lf 7822320309438543102010) (lf 11476885643) (lf 11476885643)) (node (lf 16510140566) (lf 90163711967268) (lf 16510140566) (lf 16510140566)) (lf 9445746397716005191840) (lf 3539291)) (node (node (lf 12013756563) (lf 116009885696042) (lf 12013756563) (lf 12013756563)) (node (lf 99135754527527676485861384) (lf 1062963873886077008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155) (lf 954870333587488792)) (node (node (lf 10551960982613777399830) (lf 7674485122781442850828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14027448525) (lf 8389615675) (lf 1144037463741677664))) (node (node (node (lf 13221601413) (lf 9371900836136794882072) (lf 13221601413) (lf 13221601413)) (node (lf 3288686605) (lf 90170691289124) (lf 3288686605) (lf 3288686605)) (lf 104576584825608356753915930) (lf 3162407)) (node (node (lf 112159649513604) (lf 9371954898024021098554) (lf 112159649513604) (lf 112159649513604)) (node (lf 1126003273486385306) (lf 1062939679261179940) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1990851) (lf 3482023)) (node (node (lf 1677910035) (lf 134154580099188) (lf 1677910035) (lf 1677910035)) (lf 59928820162629) (lf 1958119) (lf 1134996726899245086)) (node (node (lf 15100813457) (lf 738667307924226060) (lf 15100813457) (lf 15100813457)) (lf 696403) (lf 1711436586065690716) (lf 7526983229984559317008))) (node (node (node (lf 40134926016521) (lf 9298059819944828796958) (lf 40134926016521) (lf 40134926016521)) (node (lf 15973302414) (lf 1044928582776586282) (lf 15973302414) (lf 15973302414)) (lf 794717) (lf 3359035)) (node (node (lf 10671480967) (lf 8265096221399022469198) (lf 10671480967) (lf 10671480967)) (node (lf 1630403) (lf 1044928579018145834) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3506557)) (node (node (lf 10330428896601853558792) (lf 1062937482117349384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8117504253868195217548) (lf 7852679219) (lf 954865381221621818)) (node (node (lf 1324114368224616482) (lf 76969975087116) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 9003002017000365523092) (lf 1153061708850118878) (lf 7822257235954015617040))) (node (node (node (lf 110511187435657) (lf 8264979106917989695528) (lf 110511187435657) (lf 110511187435657)) (node (lf 12013838485) (lf 17181179960) (lf 12013838485) (lf 12013838485)) (lf 1040479) (lf 3391821)) (node (node (lf 10035389090457605734408) (lf 122608164110348) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8412670170696942895236) (lf 127550328651824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870068535266164902) (lf 954852740864573456)) (node (node (lf 483355) (lf 7674647250169005228040) (lf 483355) (lf 483355)) (lf 8781650092566125297806) (lf 2023543) (lf 1008918479804039244)) (node (node (lf 26940786663433) (lf 1062926485121646604) (lf 26940786663433) (lf 26940786663433)) (lf 1728663) (lf 3318163) (lf 9371954874934276915216))))) (node (node (node (node (node (lf 1106053) (lf 7600770210677578252312) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 1153049057351761932) (lf 31339370061861) (lf 31339370061861)) (lf 2023575) (lf 3162383)) (node (node (lf 7379454317793297612932) (lf 7822338313941447966760) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443220117) (lf 1062977066146562152) (lf 16443220117) (lf 16443220117)) (lf 1826975) (lf 3539279)) (node (node (lf 88520417976457) (lf 116009886548010) (lf 88520417976457) (lf 88520417976457)) (node (lf 8486430125394151096454) (lf 140753326932016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481) (lf 1144021517400522768)) (node (node (lf 12550627475) (lf 936852085713534984) (lf 12550627475) (lf 12550627475)) (lf 53331750412365) (lf 2089207) (lf 1135020368882270286))) (node (node (node (lf 2483101701) (lf 8265042148516679974936) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580068) (lf 140748226986004) (lf 127554691580068) (lf 127554691580068)) (lf 15101272217) (lf 3490077)) (node (node (lf 139277) (lf 7822338323837052616762) (lf 139277) (lf 139277)) (node (lf 11585104751532957909018) (lf 1062939679261065252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1892581) (lf 3490145)) (node (node (lf 5704458261) (lf 1044951123436044330) (lf 5704458261) (lf 5704458261)) (node (lf 8560262142083443769540) (lf 140753327587436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389501005) (lf 837756396002107422)) (node (node (lf 999887088878043286) (lf 747685508469276684) (lf 999887088878043286) (lf 999887088878043286)) (lf 123709085556937) (lf 16980598971) (lf 5829855753602429288464))) (node (node (node (lf 1006706695) (lf 8264898036627138740254) (lf 1006706695) (lf 1006706695)) (node (lf 3288637453) (lf 1044925284241702948) (lf 3288637453) (lf 3288637453)) (lf 2056415) (lf 3457321)) (node (node (lf 43432789794827) (lf 9371900862525073948744) (lf 43432789794827) (lf 43432789794827)) (node (lf 69823216705567) (lf 103365501911082) (lf 69823216705567) (lf 69823216705567)) (lf 7047258181) (lf 3424633)) (node (node (lf 10268893319) (lf 720652915320127496) (lf 10268893319) (lf 10268893319)) (lf 130305886871749) (lf 17248936173) (lf 927848736896958504)) (node (node (lf 417827) (lf 9002749775282748817420) (lf 417827) (lf 417827)) (lf 1744981) (lf 139104664527037) (lf 9371657637358869921808))) (node (node (node (lf 84122371432583) (lf 9298086841542593069086) (lf 84122371432583) (lf 84122371432583)) (node (lf 1378133375235407890) (lf 12617777200) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 761933) (lf 3350935)) (node (node (lf 44531361898509) (lf 9372081009808703979598) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681115941660810297348) (lf 127550328602672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3473791)) (node (node (lf 88520954929289) (lf 7674584199774221926408) (lf 88520954929289) (lf 88520954929289)) (lf 61028331806795) (lf 2007157) (lf 1144016570873266234)) (node (node (lf 11342766215) (lf 140746883989516) (lf 11342766215) (lf 11342766215)) (lf 778311) (lf 17249067233) (lf 9298059812248247402512)))) (node (node (node (node (lf 1597573) (lf 9371657641756916432920) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 140748226936846) (lf 57728185999397) (lf 57728185999397)) (lf 729173) (lf 3522833)) (node (node (lf 2885804043) (lf 9298113868637915480104) (lf 2885804043) (lf 2885804043)) (node (lf 134153036513428) (lf 747687701318516772) (lf 134153036513428) (lf 134153036513428)) (lf 1585320401457348696) (lf 3490133)) (node (node (lf 936828446616682632) (lf 950352990869733412) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 44535120437257) (lf 129754989428792) (lf 44535120437257) (lf 44535120437257)) (lf 1049465172316979368) (lf 837753097467224088)) (node (node (lf 1279072873453092876) (lf 7674728314962298044424) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 53331750412305) (lf 7852597305) (lf 1135023667417153620))) (node (node (node (lf 4630683653) (lf 8265060162915189489688) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 1062952876085444628) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 761883) (lf 3440927)) (node (node (lf 630797) (lf 7822347331036307374138) (lf 630797) (lf 630797)) (node (lf 103916399583387) (lf 140748494667812) (lf 103916399583387) (lf 103916399583387)) (lf 1876131) (lf 3195235)) (node (node (lf 14295408787) (lf 14966816816) (lf 14295408787) (lf 14295408787)) (node (lf 8560262142083443753096) (lf 1153035866970128452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135037413930598604) (lf 918841536971112478)) (node (node (lf 10805829785) (lf 882793497290637324) (lf 10805829785) (lf 10805829785)) (lf 123709085556881) (lf 16846315707) (lf 7600743184681767469072))) (node (node (node (lf 13355786375) (lf 7600896314765679738910) (lf 13355786375) (lf 13355786375)) (node (lf 1351139264657915916) (lf 91270202982438) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 1663131) (lf 3244337)) (node (node (lf 9731956875) (lf 7822347340931912024140) (lf 9731956875) (lf 9731956875)) (node (lf 1540256) (lf 103365501976618) (lf 1540256) (lf 1540256)) (lf 7852564549) (lf 3187075)) (node (node (lf 10671546503) (lf 1152998479547695112) (lf 10671546503) (lf 10671546503)) (lf 130306960662733) (lf 17248919761) (lf 900827140340645946)) (node (node (lf 1466531) (lf 765688906225369100) (lf 1466531) (lf 1466531)) (lf 102762974726248130400632852) (lf 2089087) (lf 7822176171160722800656))) (node (node (node (lf 84122371432581) (lf 9298167906335885885470) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466515) (lf 127554087092272) (lf 1466515) (lf 1466515)) (lf 16980386013) (lf 3227973)) (node (node (lf 26939175837705) (lf 9372081019704308629600) (lf 26939175837705) (lf 26939175837705)) (node (lf 112713432342661) (lf 12616974384) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719) (lf 878288798419763216)) (node (node (lf 972865490711134356) (lf 8560036922513145774088) (lf 972865490711134356) (lf 972865490711134356)) (lf 61028197523471) (lf 13724936101522781798484) (lf 954873085252239432)) (node (node (lf 15503515783) (lf 140746884055052) (lf 15503515783) (lf 15503515783)) (lf 103367511432038938879508502) (lf 2105569) (lf 9371864802941729341456)))) (node (node (node (node (lf 1335435) (lf 8264898033328603856920) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 1062952875682791438) (lf 57727649128457) (lf 57727649128457)) (lf 6510288921) (lf 3408153)) (node (node (lf 13624254603) (lf 9372080988917983051816) (lf 13624254603) (lf 13624254603)) (node (lf 16510238886) (lf 765702100767555620) (lf 16510238886) (lf 16510238886)) (lf 141302345441441) (lf 3359067)) (node (node (lf 3422724115) (lf 93464058789930) (lf 3422724115) (lf 3422724115)) (node (lf 99135164195684672269221896) (lf 1044942878306795588) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726091) (lf 900827138058944536)) (node (node (lf 156136825323532) (lf 1153035862943596552) (lf 156136825323532) (lf 156136825323532)) (lf 53331750363153) (lf 1693417238545760312) (lf 1135030262339436640))) (node (node (node (lf 13221568645) (lf 9371873814539030609944) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 1153055654958497812) (lf 129205167022219) (lf 129205167022219)) (lf 1007691) (lf 3178789)) (node (node (lf 918813498284261508) (lf 9298113878533520130106) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846779546229620890) (lf 1062952877159186468) (lf 846779546229620890) (lf 846779546229620890)) (lf 1892515) (lf 3178857)) (node (node (lf 14295408773) (lf 116011631607876) (lf 14295408773) (lf 14295408773)) (lf 15772262603) (lf 17114718443) (lf 954870333990141982)) (node (node (lf 15100813471) (lf 1098966279404814348) (lf 15100813471) (lf 15100813471)) (lf 14027399313) (lf 14020088513050675347548) (lf 9371630615761105649680))) (node (node (node (lf 40134925950981) (lf 9371783745845017919518) (lf 40134925950981) (lf 40134925950981)) (node (lf 11409866894) (lf 93469226237994) (lf 11409866894) (lf 11409866894)) (lf 6510321749) (lf 3326259)) (node (node (lf 113810124972175) (lf 9298167931624653324364) (lf 113810124972175) (lf 113810124972175)) (node (lf 17181409440) (lf 1062952877561839658) (lf 17181409440) (lf 17181409440)) (lf 16443580645) (lf 3416479)) (node (node (lf 31337759301653) (lf 738678308946083848) (lf 31337759301653) (lf 31337759301653)) (lf 130305886822541) (lf 140753462198480) (lf 927848738104918074)) (node (node (lf 15369314469) (lf 1153014972490792972) (lf 15369314469) (lf 15369314469)) (lf 8117540287063797563540) (lf 9445881521099734106334) (lf 7379535378184181071888))) (node (node (node (lf 110511187370117) (lf 7527109343968265453608) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685041829) (lf 10737926200) (lf 12685041829) (lf 12685041829)) (lf 1135030266232471756) (lf 3424585)) (node (node (lf 10035244958226898321416) (lf 87970326142988) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 117111747289221) (lf 129754989428784) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 878304191582781456)) (node (node (lf 1269787) (lf 936823494652854280) (lf 1269787) (lf 1269787)) (lf 100949364644900102929432590) (lf 16980549845) (lf 954875282128011340)) (node (node (lf 22542605918217) (lf 1062952875548573708) (lf 22542605918217) (lf 22542605918217)) (lf 2023641) (lf 3260675) (lf 9298113855443775946768)))) (node (node (node (node (lf 7158066364012550996100) (lf 7822257240352062128152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 765699907515662356) (lf 128104447402149) (lf 128104447402149)) (lf 15101272277) (lf 3375389)) (node (node (lf 13624500363) (lf 8265042167208377647162) (lf 13624500363) (lf 13624500363)) (node (lf 3825541145) (lf 103365099257892) (lf 3825541145) (lf 3825541145)) (lf 9445746397716005126304) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 116011094589482) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 110514274869385) (lf 140751448539216) (lf 110514274869385) (lf 110514274869385)) (lf 15772246187) (lf 1008913529116033048)) (node (node (lf 10551960982613777399822) (lf 720657313635139596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 114912858316945) (lf 8523833403) (lf 1144052852273938467))) (node (node (node (lf 11074183301) (lf 9298167903037351002136) (lf 11074183301) (lf 11074183301)) (node (lf 7315267627) (lf 90170691354660) (lf 7315267627) (lf 7315267627)) (lf 1827037) (lf 3211559)) (node (node (lf 112159850864772) (lf 9372080998813587701818) (lf 112159850864772) (lf 112159850864772)) (node (lf 1548475) (lf 1153051257985663012) (lf 1548475) (lf 1548475)) (lf 1990819) (lf 3309941)) (node (node (lf 2080579607) (lf 936856480203276356) (lf 2080579607) (lf 2080579607)) (lf 59928820162573) (lf 17114718415) (lf 1135014319085289502)) (node (node (lf 1008894837821472912) (lf 846766899294666764) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1745107) (lf 14020088513050675347548) (lf 7600770206279531741200))) (node (node (node (lf 40134926082057) (lf 7822338308443889827870) (lf 40134926082057) (lf 40134926082057)) (node (lf 15973269646) (lf 1062942981286101034) (lf 15973269646) (lf 15973269646)) (lf 6241820749) (lf 3391803)) (node (node (lf 13892837519) (lf 9298113889528636407886) (lf 13892837519) (lf 13892837519)) (node (lf 1663171) (lf 1062942977796063274) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3539325)) (node (node (lf 10330573011789929414664) (lf 140748226887688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8707800064226900869260) (lf 16577896691) (lf 954870335869190202)) (node (node (lf 10847144904496058220550) (lf 936825693676109836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 974937) (lf 1148555360443678942) (lf 8264979093723850162192))) (node (node (node (lf 110512261177481) (lf 9297996775047603634216) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443138213) (lf 17181409440) (lf 16443138213) (lf 16443138213)) (lf 778271) (lf 3457357)) (node (node (lf 79724190736521) (lf 140746884276236) (lf 79724190736521) (lf 79724190736521)) (node (lf 8412670172895966150788) (lf 129749620342832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 954870333050617872)) (node (node (lf 3959676955) (lf 103363220275208) (lf 3959676955) (lf 3959676955)) (lf 8781650092566125265038) (lf 1040503) (lf 1135019269370642508)) (node (node (lf 57727649128487) (lf 140746884104204) (lf 57727649128487) (lf 57727649128487)) (lf 2023647) (lf 3350935) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 1138821) (lf 7822131139562495524888) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 1153051256375050252) (lf 26940786647049) (lf 26940786647049)) (lf 9076798002143725928598) (lf 3375377)) (node (node (lf 7379454317793767399558) (lf 8265060171711282511912) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16443023509) (lf 1071984265401319528) (lf 16443023509) (lf 16443023509)) (lf 1843297) (lf 3391829)) (node (node (lf 114908697043081) (lf 107762877620292) (lf 114908697043081) (lf 114908697043081)) (node (lf 1646665) (lf 140753863868464) (lf 1646665) (lf 1646665)) (lf 15638241449) (lf 711652306357305368)) (node (node (lf 12550627467) (lf 1044938476770623496) (lf 12550627467) (lf 12550627467)) (lf 44535523155985) (lf 2023655) (lf 1144027568137027662))) (node (node (node (lf 4630585349) (lf 9298059816646293913624) (lf 4630585349) (lf 4630585349)) (node (lf 127554691580040) (lf 846766899831537684) (lf 127554691580040) (lf 127554691580040)) (lf 14564270233) (lf 3522845)) (node (node (lf 5167521805) (lf 8265060181606887161914) (lf 5167521805) (lf 5167521805)) (node (lf 11585104751532957843482) (lf 140748494602276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925349) (lf 3514795)) (node (node (lf 10182981044251920580612) (lf 1062965521945559082) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7969930299079227113608) (lf 140753864458356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726093) (lf 837756396606275614)) (node (node (lf 999887088878043278) (lf 765699906978791436) (lf 999887088878043278) (lf 999887088878043278)) (lf 14027432137) (lf 17114816755) (lf 6862873421732043227152))) (node (node (node (lf 2617319431) (lf 9297915704756752678942) (lf 2617319431) (lf 2617319431)) (node (lf 7315267621) (lf 1062939682751217700) (lf 7315267621) (lf 7315267621)) (lf 1826971) (lf 3195179)) (node (node (lf 43432789794823) (lf 9298167929425630068808) (lf 43432789794823) (lf 43432789794823)) (node (lf 174826577149982) (lf 93462649503786) (lf 174826577149982) (lf 174826577149982)) (lf 7047258149) (lf 3449251)) (node (node (lf 1253527) (lf 630578717843881992) (lf 1253527) (lf 1253527)) (lf 112713566560397) (lf 17248936169) (lf 1008913530189774888)) (node (node (lf 1351843) (lf 1153011673955860492) (lf 1351843) (lf 1351843)) (lf 64327135043605) (lf 9445872513900345000124) (lf 6862945479326081286160))) (node (node (node (lf 92918464454791) (lf 8265096195010743402526) (lf 92918464454791) (lf 92918464454791)) (node (lf 1378164161560985618) (lf 10737926192) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1024093) (lf 3547567)) (node (node (lf 26939175854089) (lf 9298167936022699835476) (lf 26939175854089) (lf 26939175854089)) (node (lf 97926681115943859833552900) (lf 129749620293680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9003074085041038983332) (lf 3506559)) (node (node (lf 88520954912905) (lf 8560027915313891016712) (lf 88520954912905) (lf 88520954912905)) (lf 61028331806735) (lf 8389566579) (lf 1144021520219095098)) (node (node (lf 15503532199) (lf 1153019370537369612) (lf 15503532199) (lf 15503532199)) (lf 974919) (lf 17249050849) (lf 7822338300747308433424)))) (node (node (node (node (lf 1138823) (lf 6862945483724127797272) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 78069084061710) (lf 57727112224777) (lf 57727112224777)) (lf 5973385241) (lf 3178773)) (node (node (lf 9597722763) (lf 9371900844932887904296) (lf 9597722763) (lf 9597722763)) (node (lf 134152365310100) (lf 8560036937906308562980) (lf 134152365310100) (lf 134152365310100)) (lf 1585320401457348688) (lf 3539285)) (node (node (lf 936836693155233932) (lf 116011094540324) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 57729259970569) (lf 130854501072952) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939) (lf 837759151089598488)) (node (node (lf 156136825372692) (lf 8560226073697495678984) (lf 156136825372692) (lf 156136825372692)) (lf 53331750395977) (lf 1693418338862825560) (lf 1144030862041055267))) (node (node (node (lf 9463472261) (lf 9298077831044803428376) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 7674728321559367811092) (lf 12550758539) (lf 12550758539)) (lf 680011) (lf 3473695)) (node (node (lf 112709673787531) (lf 9298086856935755857978) (lf 112709673787531) (lf 112709673787531)) (node (lf 138001394393259) (lf 103365099372580) (lf 138001394393259) (lf 138001394393259)) (lf 1925351) (lf 3228003)) (node (node (lf 10268876933) (lf 12617146424) (lf 10268876933) (lf 10268876933)) (lf 1663051) (lf 1957999) (lf 927848736225869854)) (node (node (lf 123705863954585) (lf 936836692819181580) (lf 123705863954585) (lf 123705863954585)) (lf 14027432081) (lf 16846250171) (lf 7822104113566684741648))) (node (node (node (lf 11208351879) (lf 7822257243650597011486) (lf 11208351879) (lf 11208351879)) (node (lf 11476983951) (lf 1062940782262845478) (lf 11476983951) (lf 11476983951)) (lf 2056347) (lf 3162419)) (node (node (lf 87420906365063) (lf 8265096220299510841420) (lf 87420906365063) (lf 87420906365063)) (node (lf 2097340) (lf 882808892466692138) (lf 2097340) (lf 2097340)) (lf 7852564517) (lf 3219847)) (node (node (lf 1302679) (lf 639585917098639368) (lf 1302679) (lf 1302679)) (lf 130306155323533) (lf 17248886993) (lf 918836583665713187)) (node (node (lf 1351717) (lf 846770197829599244) (lf 1351717) (lf 1351717)) (lf 134705007206549) (lf 14093884496544902529118) (lf 8264898028930557345808))) (node (node (node (lf 92918464454789) (lf 9371954882630858309662) (lf 92918464454789) (lf 92918464454789)) (node (lf 1990835) (lf 129753110380592) (lf 1990835) (lf 1990835)) (lf 14832804045) (lf 3260741)) (node (node (lf 44531361882121) (lf 950352988990685192) (lf 44531361882121) (lf 44531361882121)) (node (lf 125908377215173) (lf 107764756545584) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 837748699420712976)) (node (node (lf 972861642219094152) (lf 7674611221371986198536) (lf 972861642219094152) (lf 972861642219094152)) (lf 100949364644900102929465414) (lf 16980549875) (lf 1008916280780783688)) (node (node (lf 1384489) (lf 882808890453426188) (lf 1384489) (lf 1384489)) (lf 1777875) (lf 3187075) (lf 9298086833846011674640)))) (node (node (node (node (lf 1597579) (lf 7379535382582227583000) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 140750105985038) (lf 57728185999369) (lf 57728185999369)) (lf 729161) (lf 3424537)) (node (node (lf 10403045515) (lf 7527172404258653405242) (lf 10403045515) (lf 10403045515)) (node (lf 16510238870) (lf 8707628904894762926116) (lf 16510238870) (lf 16510238870)) (lf 9445746397716005191888) (lf 3391835)) (node (node (lf 10403094675) (lf 116009885630506) (lf 10403094675) (lf 10403094675)) (node (lf 99135754527523827993837576) (lf 1062957276816310340) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726059) (lf 918841536568459288)) (node (node (lf 1302559) (lf 720654015100207116) (lf 1302559) (lf 1302559)) (lf 114912858317001) (lf 2056315) (lf 1135030264486920288))) (node (node (node (lf 10000375941) (lf 8265096191712208519192) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 747687708834709540) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 614427) (lf 3195173)) (node (node (lf 918813498284261508) (lf 9371900854828492554298) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126003273486450858) (lf 1098981674178215972) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1990891) (lf 3342697)) (node (node (lf 954846693886673028) (lf 129756533588076) (lf 954846693886673028) (lf 954846693886673028)) (lf 13758980235) (lf 1958123) (lf 1008895937332641822)) (node (node (lf 10805780625) (lf 140748226920460) (lf 10805780625) (lf 10805780625)) (lf 15101206673) (lf 1711436586065756268) (lf 6198817656675055681552))) (node (node (node (lf 22541666230281) (lf 7822320294045380313118) (lf 22541666230281) (lf 22541666230281)) (node (lf 15973302438) (lf 103365502828586) (lf 15973302438) (lf 15973302438)) (lf 6510321741) (lf 3178809)) (node (node (lf 13892722831) (lf 9371954907919625748556) (lf 13892722831) (lf 13892722831)) (node (lf 565315) (lf 1098981674580869162) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3441021)) (node (node (lf 31337759301641) (lf 765699906710355976) (lf 31337759301641) (lf 31337759301641)) (lf 130306960629901) (lf 140753462165712) (lf 954865381221548067)) (node (node (lf 1026913085091496068) (lf 76969572433932) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9003002018649834406036) (lf 1153061709118619870) (lf 7527109330774125920272))) (node (node (node (lf 110512261111941) (lf 7600896320263237877800) (lf 110512261111941) (lf 110512261111941)) (node (lf 12685041813) (lf 127554087092280) (lf 12685041813) (lf 12685041813)) (lf 794719) (lf 3457353)) (node (node (lf 10035389073414974177288) (lf 950352989259120652) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7822338331541218279556) (lf 134153036005424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781927) (lf 900827137522073616)) (node (node (lf 253979) (lf 1044909887320358920) (lf 253979) (lf 253979)) (lf 8781650092566125297862) (lf 16443547861) (lf 954875284275494988)) (node (node (lf 57727112241189) (lf 1098981672567603212) (lf 57727112241189) (lf 57727112241189)) (lf 1777815) (lf 3285391) (lf 9371900831738748370960)))) (node (node (node (node (lf 1089541) (lf 8264979098121896673304) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 87970862727188) (lf 128104447402121) (lf 128104447402121)) (lf 14564368585) (lf 3391773)) (node (node (lf 7453250302387237781643) (lf 9298059835337991585850) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 171527639466008) (lf 90164114620452) (lf 171527639466008) (lf 171527639466008)) (lf 9445746397715736690848) (lf 3375457)) (node (node (lf 1220629) (lf 122608164356138) (lf 1220629) (lf 1220629)) (node (lf 128107132035269) (lf 1062977068025610344) (lf 128107132035269) (lf 128107132035269)) (lf 9224444023324234301610) (lf 1135014318682636312)) (node (node (lf 10551960982613777367054) (lf 846758103201513484) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 14027448521) (lf 17114833147) (lf 1144052854756982908))) (node (node (node (lf 13221666949) (lf 9371954879332323426328) (lf 13221666949) (lf 13221666949)) (node (lf 2885984269) (lf 103365100175396) (lf 2885984269) (lf 2885984269)) (lf 1810635) (lf 3227943)) (node (node (lf 1171471) (lf 7822338331533634011208) (lf 1171471) (lf 1171471)) (node (lf 16980091067) (lf 1044926379994775590) (lf 16980091067) (lf 16980091067)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 1677910023) (lf 140750642372676) (lf 1677910023) (lf 1677910023)) (lf 59928551661581) (lf 2089199) (lf 1144021518340046878)) (node (node (lf 303139) (lf 738667308863750156) (lf 303139) (lf 303139)) (lf 1728707) (lf 1711436585663037532) (lf 7822131135164449013776))) (node (node (node (lf 79790579942186610048679940) (lf 8265060166213724373022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670225) (lf 1098971778305130538) (lf 3288670225) (lf 3288670225)) (lf 8389369941) (lf 3211583)) (node (node (lf 7600770206283894702214) (lf 9371900865823608832078) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1613893) (lf 12616925232) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3359103)) (node (node (lf 10330573028832560988180) (lf 6125057697579801018376) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8707854109071898132620) (lf 16846332147) (lf 1008908582051905594)) (node (node (lf 1384615) (lf 1044912086343614476) (lf 1384615) (lf 1384615)) (lf 729111) (lf 17249067261) (lf 9297996761853464100880))) (node (node (node (lf 6198790635083801870468) (lf 9371783751342576058408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16443138197) (lf 936856485370658884) (lf 16443138197) (lf 16443138197)) (lf 1843423) (lf 3359055)) (node (node (lf 88520417992845) (lf 950352989393338382) (lf 88520417992845) (lf 88520417992845)) (node (lf 5302198343) (lf 17180377136) (lf 5302198343) (lf 5302198343)) (lf 7047028777) (lf 1008913528579162128)) (node (node (lf 10671579283) (lf 936823494652919816) (lf 10671579283) (lf 10671579283)) (lf 8781650092016033906830) (lf 17114783987) (lf 1144026468625399884)) (node (node (lf 31338833174537) (lf 8560172032700990390284) (lf 31338833174537) (lf 31338833174537)) (lf 1826967) (lf 3178761) (lf 6862900447727854010392))))))
set_option maxRecDepth 524288 in
private def p20170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c2be8bf697f304940c743d7877a0f5a5fbc2c5056f11ec15b4be788362f9a5fac573025e0a325edc3bb024a2f6a5f9cbf1051a15c42bb84be97e304d4096801c97df12140a7818303552fb62018401052d2fae23885ca97d317a41674bd78b0a120c5eb4bad88ee11642cc8bac97cf057c5b48590852b18740c842938526101414a4be58c4a1a9c36d42b7856e066a2efc5850bbd2f8e0a38bbb884205b22efc4830bbe2eea5f0c2bd05992f7e220844305712f761dd8bdb8ad60f325ecc467083615ac5bd4b7f883611840928b7e97af16ac29f85dc97ab047c0c74b6f8a560d8221ec443087a2dba5e9c07b16952f4623f85ed17552f3e036806500392f362128bcb82e205b40978b9e92eb15f44ba4bc988ee104c22c88f08cbb1b5432e4bc78d8616425e2c2ff0d231b8434883ec978715fc2c184be978311fc1d88423092d2efe37286838d761a0a5dec1250ad62592597cb2f086e06425ddc59f0bad2ee602c8160976f15d423885c6976b047c2b2828c976704940af4bb1814e26ca5d7c41308b612325d6c5d116ae12325d5c3b709392ea62f5846d09350f5e09983d6974f09ac14643c1878211421bec3a306f92e9623583ab092d2e8e02c815c97430b8453f4b9f890a2e7402481a8973b12145b884cf02fe00725cdc411072a122a5ccc45b13252e5e297825a96cb0ef45b24b95932604f4354819b0c67199c3194b9388b610544c9815f17231a8c5c7c6c70c2d2cce2428b3296e7120c0d2844f0bad18a65b98628971b16a42d384be97170ef423783d697130ef41eb4b8785d20f4a5c2c3bd07a52e0e35386a4970305ec0c74b7f82be2df60c784f98c9e1852044c177027a13e40cd4087810e00140444b7b824a23ce1dd88f296f309ac15a4b778b3616e25bac26b057114d629a8539097d254e23d895296e71b8434f4b71890a2dbe0a781a492a7123434f86e10c521b7c4a94965881e0eec4b24b578d3e2d2637086de967b09ac14b45c988e614ac2e44995846212fa4c9c41509191b4e36a86d293231a84598498f8d1a1a9c36d85b88d0f029c02c89448ce71a1c36a86728d131b1c344497b88c20eec20483cd16922cc24bac47b0b3217142e8896f8da61b543714965879a057c34386d50c29254e0cd83eb0ba123ce1e686890d8e18840c748f18b721234328cb3d0da518c635386308c9f1b5430f46358d4a1a9c36545c58b3216e227cc18f0c521b8430e44f788fe2d5a267c1810349130623782e907a90abe27c84f7080d0a8e2c285d684d319444bd82ab12ca06fc47888f312ea0a8c11c8247048a25bc4c8894b130a072c28b8b6b01260ab41578b6316da254c0158115131e13040e886350d9a193c134855b017a264a260c8f311e225d41558965048e264411c896f130a072c28b82ad048a252c5b582af16c6130426785c50a59263e4ba82ab12ca091c4c88209132a263a5b6c03701752da636586a70c35262e04980b28547262c328897b054625bc0e582a112ea0aac5b6896496cf072c5b445c58b8a264a328c9750ca20aac4b281cd16ce25bc5b6cb6d12962dac123899096db0aac4b2824512e92dae28b8b69812608da328c65116cf25d4155823912c902f62e284db0a59026e04d8450817302e400380bc89270fcc1fa849296cb11a41eb434788a202541a380ba8ce31a743384b6386920d5c2284b6186060072172c2d7078e0b924bfc187030a00722f7c1df044d0cb60c282b885572614140895312ea0cb44c88249047a252c4b78039012602cc070827512f60a0c4c982ab03de25d413081150ab607142f7432d8506264c4bf832d132b152c4ca46138c26098217ec2d906aa0bf25acc2d7099a0f1c173498d86a20d1422845ef8bde192a155c975038e14744c682d716c2075c003801f007200f44a58953047609244b78991130a0aac28b8237050625ec16089930a5a13341e38b5896c314744c682d712ea130426f84e31322264c124823d129625bc4c2803901260a0413a895312f602ec1e3802d16b30ce431f82e68d7b183c359c6cd0c9d080610086bc8c7f04542ad81c50cd217be2f7864f04cd18ee366863a8be717cc31f45fd894617f4359465196b225ba28ac5130a2a1142309c63b0d9a192a155c0391296001c4ba81c7049226144c882ab0c25191e367864684cb045413245f78bee19425afc2d90082139417c46138a2e08da0edc1c103b517ee09382018bf6184a000c1c504020002196c58d131d0006196800104cd0d8e1fb829a86bb0d8c21f835c96bb0cdc1af4b5b884e0caa336c6bf0cd914760e3804109ca075a04ec51d013a08da5acc2ab13091abe2f986af09452d5e234841d09312d56370862896a7011c19644958ac213542bc449388fe125424985d508960dda4b3c1fd03e2259a2d7c5af0b5a12fa5a8cb3503562d3e0c0801c865b13ac0ee4329865a0fcc1944b4d884e05ba5a5c42702e12d263508b478daa1a1a5a2c461079606345a1c6890d8e18825a0c45b031a122c59fc61f167b1b54350434186620d0259dc30106f90e9623f83a508d6125a59cc5a50b952cde23e817d0b3a067415bc5d10c621a9c373417382f60a920b5c17307ee05aa156c2ad013608da15ac2b7089e0ad259ac14902fe06aa599c18303492cc623b840908aa1232597c45707260d02244c41509110256048809508a1) (ReplayFast.packedGroup 6 0x324618284068d1711741a0868b079119e63498678991f11ac1d58498991b18745aa867f18df31bc0cc4c8b87561afa644c3eb0b9d321e59f848c9417030c5054c85811e02ca2d5c5ab0bb9320e180837687cf1a6c33a83e699030cc43494c7f80760bda273c2f709cd1016202816c98fb030c0ce4c3188aa10241c782e1186130ce61983cc98f706ac63cc0d901b6007263bc0bf186f0e6c1998c3698eb169416085ca86fb15041be46298c52122a639c07902d512561448495052131c6202817098df0fa41b84c6d886e0662635cb910dc131a61628c2698cf00ec17c4c658666318e2a08376816f023c05b4c61880a0692625c67506310c5633a8314863710642b283db05be0c6c625831498bf079c2c384fa98bb02fc0d54c5b868619f43114c598d0618ba2d0c5a108a1303e2b28c0e98af0fac2c84c55806e02ca15dc22f05751afe20e86be98a71b8c3698b5298a31664233856b131e2f6a627c5990afa173a626c27905252e7625885788ce719cc1e4414b82962e7235dc62d0d021aea625c3e90b1a0582624c59d188f15f42e84bad8afa2eb2622c2ff06e1310e01a82f698830fdc0d54c3f811e02ea61ec4fd0a42154a61dc0d706f530e609e8177033130de2a0837a986b116c24681770d3e2d540cc4c33968e1a84246468b8cfa1a2a618c3cb168e2fee350848a978f052400e4baf8afa16642e84b9f8dae16e25cec26d02392e6e199837692cb103c2b5845f079a25945a383eb178d2e4e21b83708d3315d45c245f98bf21a625bdc4d705f12d4e2338b7696a3077c12e4b4583be0a6a5a0c09301752cde5f6832687cf0f9c2c749678a3208da1f3c3e7062523c6198836e8dc3116c5e846d584d60a4a367c1df05251b3608f8b8a8d8f00c401a83d48d8b054402684068d7f11a424b46bb88f223c2095c42102551ae60a78b9c8d6f053c5cf46b188ee2e4a044c47d01111ab62308b7a8d5712145a846a787762d1234ec4771681174e0be8bfa89030b1459b437d89020df2248c4771735099623b8bae83f707ec4b341c5838a0992171c20316a5067623e819c84cf11dc248422d838a099a0e1c1c304590b5e16b82e285cf0b5c173437188f20dc21e6c3bb07990f261dd83c8891f11dc24745d188f617420ccc47d0331067e23e819e8b9f11ec2e7437588f6174a1b9c47906e90dbe23c836e83a311e41b941bf837e0742312c6a70c4917c635f85f08c031afc30046978d9e1a5a335c6cf0cd518de36786368cfb1aec33e460b8d76182a322c6bb0c890fb636383ec8d371b1c36245f58daa17d233dc6d50cf51a4e37086928cb71b8432d46658cca1ada301c69d0c05196635c86588c231ae430844a38d9a128a302c6cd0c09128e35584a28d331ac425146978d5a128a21dc69b08751a5634c843a8d271a5421d45f58d2e10ea1f6c69307d9000e2fa80028be317c40014c2d8afa2fde2ce817d17ed07760e081dc833711f40cd4bd1882a122e23b848a970f107c2378b86974b050c0d24b3b873e2cea267c485099d2e660dd8bd096b300b45ac42fb85b20bea156c1cb055904761e1811c83af071c0eb449d88fe127224dc47f0935126623f8498892f11fc24b43db877a0f6a1eac3bd07a90f661de83d885ef0b6417b42f985b20be21bcc48106f1127e23f849e860b0b6c1824237839608da1bdc48106f50dde240837686ff12041bf45dd890617722eac4830ba9176624185d8835312140d441a3890a068a0d2c4850349069e24281a68baf120c2eb45db8906176a5b5c1cb16d502760e5809c874b108c1d24b35890a2cd24c9c03506b506ae24281aa91e3066421b83708913105423b816117221222067c4ff019d13c6278850c8d971974315412b82da05c40958bce8d4b0b7c290835c8d1b119c5c046778d1a1b6a30dc47f174918660bb818e8c2f166423385b88b2b11dc47843d388ee264c35286a30d4e1b1c3658617183d0c5e23b8b98819f0ef402e841b053a30b41f583e702c2186430d86bb0d4e19dc36583170b2a0b7c2b283d28197032c067801c97b7106c2338bda983f106c14e805d09fe307a246c477091930be2cd8bc897f704f45fd4c2d877a106c14e84ff16d2164c1f486c90d961aec35386770c360c5c0ad82df023e0f525b4c41b053a017427f816116d2164a615c6c30b1d30a60998be2984f11f409e819a984b11840928b808b470e2460d45a18b46168425f46758d8e19d2333cb9102b5189e3338626980b11b46024c1f983e058259dc54116752ea623f8ba88dbf1b8423d86df0ba1254e22d83dd8b3a0ade0bd82c512a60f7c1ee82b69847029c4d74bab88fe06cc5d542a389060a8a59dc48516753086058801c9677037459d43cb87760f2a02dc05b01f5307e1f58592983b11845fc4c1b85fe0c62479c46111e530660e3828a982f00f409b4c0d8516303414645f980061a742fc4b9588b605dc23e8b9482bf04f40af4c1580ae0582609c213041a085c4b04c118886301a607c3bb023e0f3230fc6a10daa187c0c84c0d807a075a605c147080d182632786088d1b1a9c3464c0988fe2eaa306c6670c1919fe370867e980f16941608b7482c700bc059415b82c60f7c0ad4c058bce2f02601c4390856063a600c3a706b92e1e1de8b8689830ef42604bff89fe105c02d82ff07160c625d9c40f17652ff6127829a97f7)) (q (ReplayFast.packedGroup 6 0xc7618e85e3194931261628c489aa3150412e4cb58bc632d21cfc39f1aa12cb61708b2c9acb012c0414d6383be336262cc3931a212e460e3828880ef01dc0e9822295d307541484ae382be2e4468043718662030c0cc8c5906e10c0e16d83bf080d034606881e906050476138811c941f2b8c507836715d1358625384af0a1904760a0811c880b0fd42024d5f8a92096a515caef15ee0f1c5154303860601426aec049005e020a6adc3bb08ba17d2339c673062535462a08c8280f3051c03c81709a9f16140a38b449a67053c0d44ce588ba339260ac41b182907b60e481ec99db145c69946ad847233b2270c4e10d5934862358d20834b050c0d24455812611521b7c14306dd34be20e8d4e9a3f109468f4b73836a2dca5dbc5a505822eda5dec46717792cce0a38d2e8bb309ac0ea81d31aa1160e2f182ce8aff06e468a436f835a2cca18ec5830afe2e3429a85d8860b0e2417f836e809b013418e83049ab30a4414485610af1355e1d7835a931f10244c74a8f883a11a45c249eb85b225b6210813307a90fae2d8845083f716742cc876283ef0ed44f541f583ee07d40fd8a8f040e25b20cdc2c50ba20fac0cd4d55801a005c05980bb1aa70ebc55f4ccf89060efc16d8c0b8b0a302a63ec2c518f92dbe5b78385071e1daa5b7c77307121da255fc2d905ba333a4f5c2d905b601ec2138326939b0b6416e847316dd25de4eb89eb047a27320fac1f712ee2a8c0fa8abe9aa30a4c0f281e712fe16bc15c4c038c9e1b4c60185bc9a9f11a41ea46ad87a20bea2dfc40f0d5916de2db842b0b7d24b627e8c9c923f077c1fe444591f63524488844516d524464968911123d0bf601d84dd05f91426033850885c714ec29b84be838307041714d4d839608dc25c801c922308e44884d4b801602ea6a4c939125a091c4884d478072349a6a2c4d91a8700e40eb41fd882e07f26a0c4d91a8123ee47d8911048a24b26a0c22116eb00cc0eb44b384ee0a5a0f6c4b303da00721fec3fd07fe0a6a222c447088a2dd269fc0e3008a017a69ec1df04450ade233859b056d34ee0238d3a83bb011c0ee4d3b89da077269cc17708b6063269bc57d090132862048ca08ccb187c24746438a0219943214d35884a126a699c4df0bd214b2698c2ff07120dc2697c425037205b266fc1b119bd34b60db82cc8b4311cc2d04c99870e3262695c4110712122a04bc117012e00724b5c14f036206a24afc9d9153a092c57a4323806a135c19182f888ab00e405d42038016005405941fd871e11520fbc1f7041207f410a895e83ef080c10781f712d525866958af88407080c4b04d2b957209144fc4d29956627cc1228af29623001c009813695db005c00680ba955f2bb455782471621349e26f81d69a4b183435441a5835a0692691c0a701f534861cc84969a3f06e45d446298c52066268ec09518a92fee3278bfa957b2a9c4e382491579346e04e8519055a114231ac6350b252a36039806b0039080e1018a8c9a3302545a780b29a2f119405681929a2b11a420e849a832b02943ee418b831610b40ca4d1388261232688c4570915343e05c89b6816f00ec05b4b2f8d4219ec327845b165d343605c89f88c5f00f402083d4885f18bc341862d08fa10ba685c059183510be06182ff07da10bc1b84d0983521134201837e9a0f11bc1ed4d05830606f2681c0050169130620f84c0969f00dc01d83d4819733fc065814d99fe06a40d3814d169d31ae06680d1003901be037806700392ece6358bb29a0310542464c618362318222ac2e108aa0d0433d8bfa99e3060c0d34ccb827a332a365c247152901f603e8cf08b9317a42e442a58d960a9267fc17f02920692619c45518652f1e0a68bc699bf034c0d343ad88d60eb25b9c5e516e5318606981a896e7318424d83f507ee2dca630c443088231842eb4bc588f22f12613c46b19bd0ece21183b3093d2a2e2b58a8a893b05dc61343ad875a127267ec0a708ca064267dc59b0b7533e621183b1093d33de06e81a699eb014c193498f88be15ac4c783cc99e714942dd4cf18a160ed41944ceb99d633cc6788ac499e708e412289ce99e308fc4ec4ceb953a33ac5494cef8472091c56a4ced84822bd2675c23b1379339e2098ce699d32d5c2454ce7881a106c41b46df8dbe122a672c2e10795338e33b85c48c6b18d4245468b85c21a2a670c3a10939337e1d5849c99bb05ec23381908d3b104c34e4cdb8826321a30cc45b0c313366149827b044525be2cc82c516a625bc2e84cd7857a09ac5ef4cd58bda32d25fbc57d027a2fda669cb7d02b91b7e36f869e99a30a7402b815a9323193c4c84ccf88e614ac1ac4ccd857e0b3a665c1250d61332616182ce998f15ac2dc4cc582f62f62661c6930c39330601c80b2997f026400e4cbd81ba0dfa65dc2bd17de09ac149824f05691a5e34b865f058d32e659f8316996f049423083170d42193c30c4cb58b0a3292659c5ed195532c61618be8982b0a7460a4caf87360dea656c2dd08a132ae15e82ce995315ac5e44ca789c615e2652c53f0bb5328e28b852c994311542454b3d87ee0fd459e4c1784d6301c146828b022e305a64fc57d0b2132760ef82248a13078411142eb8a120bac1924c9b8a3212fa636c0c318da074264cc0c301ed325e061819898d305f46344c95840e2baa649c4310b9d) (ReplayFast.packedGroup 6 0x359c3288d109c2b06b41664e13835a0b4a708c3f50535383e4a987be9c1b06e46d687f282e7166c0b94bad88262eb2705c2631c13090c1544bcd835e2f32703c6d3172138166ce87cc9c07193c6dc45298a5212fa18ac41105fe0c526bec3851a220f8434f4c679afa0f6c5c48355083e319a17dc4d705f53806212849e9bc702cc04881a29bc3003c003807e845b156c11644c7898e06fa5dcc419177133862f68ce09af700fc1ad4d6d823e2cca0bfc17f034534960dc8d348adb19fc5aa81771bc513de0b582f909ed080608a83c70ab6049c100856c8c23049c30882e697a7045c0c44b07828e06dc5e949bd88ca119c46a4635882618d2314c1770826116c31444a188263782104c413186901ee0db807b02d503e62fa8d2501f1077610489bc82e318ec35981dd094208b204bcb3f0d1901260b8816d009200c404b4b03960616345834bfb86b62f3e2a6836092bf101414b466b828606b40d444c582863182231c0cb179e02c408943e988c6029c5fd8cdc87af13140e082d70cd618f2106c95f04190c666b6823682af10641f48157063108d621083d68087107c02141e58bb209ac15a829305120a2c0f381e517e215dc2b88235097d329e0fc81da9923146c11b40d18c3a1b443468b53023e034253bcb310ca22d4a4deca3b147a084c522495f937a257c12289f4937b092c12389d8841b2ad44de895e84130834104820514ed0836536820d14c52d2e1578c908beb115c1c9848e87c311e422b8c8085db0e9c176835906b6152c017832886d30f841b485f4885b150419941d1871a172434f842d03a101e60db80788d6f329c1464075835a051c5a580750d6d357622d848c98db02e44d94089824a022229acb8d0a69172633f8b5518d9074624782670852074215fc2bf0b9134662098d7a99cb102c6724c0381fa35722ecc1c70bb12dde1de8d188c67119c601442f871610ba1f3c41707cd0f7e22c8b771b51066e0be8b4916aa16740cd41d187be0742216c42d091d0746061863303a10d762a7854b06b937fe2948558937b09244de4dfd85ba0b641b04dfb8b3216ea508c99b01da28422e4c5a50b912ae61238ab89bf3150c199409f845e027a6fbc41515c52e4e635810c833f19fc5aa80c3033e06741f48b929beb35842a945f9818a14cc2fc4495892a08a26f9c337013d32b61df8cac994f329c1444df196462b5c11e8af69bdf01ac6cf4b9188b217121cec1e90da90dee0e68b908667035c1ce833306f537b61fa8b448cdf19442dd46118c2219ba6f5c50b064932be1998cae925b077c496829298df19fc5aa8439086a31ba6f4c2f507a90e7e199839e925b159413e892c990707ac12e4c6d818631b41f48372872f0ccc1cb8c829bcf0e3422b848b0d3e2d5433f8de2878312fc2d783c09bcb16142ed4de38662030c637430186020df218ac389062a34aa6f0c45b1b9e122a69cc45b190e34e2638c3f518e10aee4bf82bb0039377e09283cc9bbb049430c4ddb97120f6c20f8b5e9bb302fc5a84dd785ea0f6a6eac3851505138601f84e09ba7092c5374dd189ca0bea5c0c11f17010476094811c97ab2f545c44c0988da179c60440d18aca2d92034c06902a2034263ac1cd03960ad25f5c57517d52ede238857518ea15345db437d81ae0df26e7c6a10c9e186226ec4dd09b62e126e6cbe31b97047c30c4dc98b32371a342c037026d18ce34286330331371e23385251b7237165f285ba9b871b4c6b34ac399723372156c517055925de2908977048609245614dc18ad630ba6dfc3a905d20d6a571c45915c536f60878113019a012400e41858fea1f9417087ea823b061408e4dbb80e604bc0b54db988ca124a6dbc3af105d36d612485ba9b670ebc1ae41c5838a17ee08a85fa9b6315dc17983da8d4b0ebc08746538d4a16da2fdc5fb0ca531f60be8c7c8bab15ac40e453d814a0642249c0ad0321010e17886c7169e18bc021443f892614f41d0843f08820ddc20085d48d7b049c35e822c8a6b14d42ee4daf8b0a0a6a6d6c4131b512f7622f8bdc9b570bcc54748f3823e23ca18ac3150d45147e25f8527066a08c428f4da988b212326d3c53f0bb9315e1ef8c569b4b2f940c84c8d81860cc4646819098b7029c62d8cfc9b4714842aa4da18b0a16aa6cfc14702dd33ce2318cf286830e1c1a04b65883a2d925b0c2db16c136760ef86d48bbb16142ee44938bc214f41d08ce10926125a1b8c47d0662030c1c3837103320f846cdc5f50c55366628585529b2f08e455c4d6788c6359a6cac3b50219364e14884db1ab123c6198867f0d260f844784d9180ba05821f5c4bb09720b741f5437f86fe15241bc432180b2257217cc3210d8e0be26c7c517046d2dee0ef8257052608ac13182a8863f0c7c5bd4bdd881a2f726c6c3f507ee0a5a6c5c55f0b612f9e09e857d17cd0a8e2f282a292b7256c53c4d89894e12dc2bc4a238b36166443f495b944605644ad4d8783d20a6a6c2c13d192d360e2cd8599117536061f884509aff077c12a4d7d89b613741ed4d7b881a105c4604d79870a344234ac6890d2935de2f182d29aeb079c1134d7389b615e2496c92d0b1d35c614e884498770e8c2a08c3a9adf13fc43d4d6d813209726b5c38f07261ea26b4c8cb18d2227a6a8c1df1aa12dde3288b768bdf142c2f74d678b3633ca1b1c3f506c5))) (q (q (ReplayFast.packedGroup 6 0x1e0c3aa82d91b5a30bc6e086a10aca1e04327868d023e0f641ed841f08de1dac1c787728823108421942d18eaa0b440dc8d1f166630a43c2811f0b161e02168c7190eaa294c3c084110f0a0b0c2ef85eb0f0e2fdc39781b505a11046208858a94a717b4528c2d9151e34bc14282ce8b4706c43414303890a053c181441185b2047c0928d2f0f01044e20885a280e301c4089474b8e960a7439049d193a2091411f8ac693a3276c11c89d08c2315ac3084a49832203dc0ba8c5c892f11ac24b4a39821202e250fce030d4118263048d228d4f05ec20c82e1014e04943534a1d975e15ac629499782662eea4cac45b0b3a311c5ab8d1292af00042dd4811983230321a5c1b101a60d2c66f825504ba06044b347e38396072406982548d6b17ac0da87e28d67037461b45e185be0c6a21fc5e1087d19ce30785f48c0f029c2fa8b3f031510ce09983d8863f00fc18f442f870e181a0d1c0d303450fb621783ed0866325a321c419174518fe053868a85ef0bdc621816a8c77029c4cb440b88160b841c182ff0ce518460bb85be8c1f2cfc67e45bd8b7a14bc6d144f989f205722adc99504b514162828dfe8a0306dc6bb42f7807e0bda1a3c01700360624656408988c20222172c4650fe508066c585b10ac60a3a093c60100bd018e01d83468003302c00085010402000411e8a6905ca000411e80410a3a0a0414181ef04ea298c5398a1f14c204542c68a6d044208744ac8a4b02b2008c0b880470bfe183c0318127060e0f146e844cb8b1a29b2261c1590046018a100c0011816140426182e5000208f4140802709960a0c13a8a63143e29cc5308159078e045410085250c21130e2618001047a156c4ac8d4114d9156e60580010a0308f451d44c385ca000411e8c0b14760a0c531858d14e50b96000823d14c90706275830f0996190c0e0400194ae000452c84cb10220c1c60584c3147100b601682e4898718fc140802d143900064088307181628e428e81ef14aa29444ab8d410436296c52484c309d6140452b86b5050609d431d86b314be294c2ad800094a329546058a3914a2297c1418a5694a3302c51c851d17f6302c51c851d03de2044183804714a22874011815900c617fc0b88a5304ea295a0b8c11502e129466058a51147118fe1408283143a297c31f82e494a30a0452b463f850618fc52f48119802255c6058a390a422fbc5288be514ae305c6a2851d14b62964140830f042a287452a816b02b2204260bcc0b1472295c14081ef181628e42908bef17ca00e452b828314be30044ab8a1d0046305c52c8dd1078a09d45298a55022a0564093860f02e22fee524821d17f5305e6058a3914ae0a0c52f8c170c7f18fc13a8a52982f008c6058a3914ae0a0c52f84c916b2149452a827502b208045294c01981628e452b828314be35046004c0b8482091c5284c07815a02943d54c0197f629524d3cc01134e08e44d14c01848a08ec51c4bfb8b1a296a5fac4b70a592fbe5f78249048629425f7ca5d047629ba5f2c9a9136608f44d34b4b83d22d2a5e6c1b30d052ee663c86aa92cb04944b246e58a3a0f62332c45b02f6029433246df83720b4a341c0d31a6510ae02c838b01ed0dce17f838b06e510a62098389085234c433f86830d3e1b94245842b188d10a6209857d086a10a436f43cb824a0f2a363c56b1865042e06980cb169e1b1c0854b9f83620b3255acdb9087233ca549c4611bbd2a463448439173d181e053856d0c0e326253fc02f0102003c05a418d88c204940c6434180a6107c193431b88ca029c1a041578636047c0ad815d0b1a055a53ec17b19f926be5f2861692d714846fd47f7860e0b841c889af18fe29fa3facda50b891a2e20b856b0d15016e12f805a8fe705dc053838719190d2e0698cf0816f0d2c05b47e782862f323edc1cd03920a4a3e6c46f05d20d62333c66709191efe04e8517013608da3d7c229044e074c0f082ba8dfb120c60546ad8d5a28ea37dc24315211ab6528823f135119de33b8cef0d5a2b1233bca9d156a08f454940d581aa25aa2c5c56b16a619dc5ee4573882e0e2c33a8b8f1836162c5dc404f8ade32ac027449580e604bc0e984948adf013c37e86fb057a09ac36a82b50ade051c14b85870b0215cc603823103d212fc5fa897e8ae7013c15e826b028e0a5c16685810fea1adc08f804f06de1efc0dc8e0d1b9e1fca2b7c04f057a09ac15a86d50dfa1ebc2b78c17051a0a2c3fa811f0bb21f342b987bf049e2fba2b9c29d08362b8c2f687f28adf013c36a81eb0bda013c13582bd056a1bf437d87db0ade15cc4ca47db8f5e013c13587f30aca0af415a86d50fea36b4351869b0fb61fdc1288da08fb7106c027857d0b220a7470246b98bda33e2027c04f0fe61ae40da81b90f7e1ebc02787f3027a1f6c6168cd50fed1ae635c87f5009e1fcc2f587e3858629f235cc7db0b3605ec35c8dc70fcd1ae602787f30ca317b4613404f809e32d43fb404f8fb6167402787af08b60c5c34f86a10d46196c32786d30d362e3c65887f50d1a33745c885bb023e159429080a10fb605ec3288293051e077c3e6851d183e371c3f18c010fcd194670587da809f1f6c70781470fb61bf437d81ad00ea06940d4843d0fc6113402483f50536013c35c812f02d600bc01a8e1505861fd41c787e717f6384a1c7c411071e) (ReplayFast.packedGroup 6 0x32c40aa83e90e3d0b5616c82dd05b613045c3841f0f9a0a14192854b05a90fa622d817b08260b646e08c2f1b5a1c6c2b286a10c9e0fa40c78717023e341a0aac155062d0fae2378d5682ab1a8422d843b07d6055221dc64f02f60b6416e83af032202846d9835b0a4211bc369864f02f6063c0928cfb0f19055622d86a10c9e1b4c34f8413054211e416c84b9002e1df42cd8c2f1b82337434685650b761ddc050811f07b2107c3b482ff046e09244bb8243122a16240aa869087d7116c350864f02f6124a1f4c6d30c9e116c0bd859b19ba35f42dd833f126624fc165890686e3116c0bd841306360b4416c837119621c0c2cd8dc11b5a013c350864f0da6337434685bb023e295c54a86f907722dbc19f893d1af90efe1c6878486e323d41684305883e11c416c869883fb0c140fe82d10a020dc422d81b703ee0b4c2f485b3077e254c395873d1a561a8436985b90ad630a439a43bf8f463704614879286e313140fe4305863607f42628739036e1404169879b0bd20b143cb8a1d18521e2a0fec1fd06360c143bd86ff001a12ec00b84ab06e206b416985e914aa1e5c2bc878b0ad602cc05289b486e30c6c18286ff05a21ce40618cb51a6e1e6a182c2d111ea07f437c83710dda06b4709843d0bd227ac182437188b60a840cb83dd0e0a167c52a83058e06370402741fd86360b440fe8427060a05f41b8841308ae0f746f38ccf0e090dc617286fe860b0c6c16883050dda1bfc0bd81ad077e104c5b887030886166c4f58d7d0776013a182c305001a005c19c80b5063612ec25583710e72029c5b88443077e27ac2bc87970f1615ac4da43bf8bd2384a1b8c2d1082635e4350864f14f90c16168831b035a05ec39c84130c1e35e20fec33906360b4400b801107720dc40d680df060a1bb43958739014e0e1c20b83e903fa1cf439a85e90b150c160068017067202d418283870186029c4cd430586621bfc37b845b08260f746bc87050d3e178c33f83050a5e37921b8c33906360ee416882d9002e00441b883bf032e037c31f86ff0dee0e145d043bf86e20f1419c831b07720b441df83eb08761cac05387f688770b4418d8371077e384a1f5c2d90dfe1bdc1c28b2c877f10341dd85e90bc616cc1df86ff02f635f21dfc5b3078a0ce423a845d081a0eec19882a108f20efc1c3847f090a0fac0ba843b1afa189c3cb80a719b90dc619c831b07720b4400680170c761a1c1b885e90bc627ac2d9844316e205ec36386ec8d0f0b4400b8011032e037c31f86ff08b60f7437e87048c7f0e1c505437185a20c6c19c83b90c76162c1b8463b801a005c19c80b50f16013c1c28c228b170c6c16882d9084211c41ea811f1c261bb41c3817b0e72029c34e437186e227ac21e86ed0e561cf439c8387082e0fa21b8cd190f16013c3c6838507d10c6e168800d002e17b418d81b91a3e38042bf86510d720edc05a83710b16013c3c6817b0b361b1a2c5cd25088606e47008d1f16660b441c080170022047c0d280df08fe18ec2c5870288ff1bb4395863f0e790dc62bf8d1f0ed21ddc3be817b082e15ac4798b32863717b4168800d0976006c2558371063606ec1d983ad17320edc6048d1508a6127c2bc813707ee0c8423f8777198a297a23fc47f18c21cd223fc33108f20eec23687710b362f6c0bd869488db0b641c182e1024a28ba190c2d90e2e1c5438f871b070615ac1708b2a86370dc42f682d108f2294c33c83210e161c5c38a86eb02f611945b981b506621c8468a859d0e360eec170831a8643294c0068011010219e400b80b506e217b4190846d036a1bb439586a714a21cd2236c00d0022020400d8d15026e11b402786870ed911b616c81251442267417080a70ded0c8639687690df206d419043718bda11fc15082d1032e05f45ab81bb14a619e45288371068e114c236877f0eaa2df40be8bd90fe61c0a3bfc7170fe61baa1b8c597196a0dc23aac77d17b21dda1b8c7550efe0dc45bec04f0eda0164217477f97ee1dfa5abc5ed05a51d563aa8716967f15ac4a84a5385b2003416d801108461e1c1d88a52952b05ec16c841f09820f642b28b530e0633f43be4a69997230922bac2d90aea2a3a52fc77d0e7a06cc1d6467985b2003416e80170cf1296e350864f14b305ec6dc4a5785b21c0c6178dc10aca341c0274a5588de27aa37ec3bf05b6108437e4a5380fe0c9a4e8cd2f050e2a3a4a8c5b90da630aa47ac38d0cc919e623583ab01660d6a18dc67906351e1e16c82db08460ec46f5459f8b3e120c23983468f0b05ec22d86e10c3f029430f478382fa36123c0c5a30e711dce4e88a9f152a08ec4df463b818618ea1b8c33102fa11e422e8d5b06e218ac63487048eab0cc40be84790e361bac3908d5b0c5631f21b8c13d06e11d1602c89508e3335544e646c781c211e419c833108ca33f405380b50c3a23d434945b38b3a166c3d1443382ee2df40af42d188660b4425d84ab0b661c643c085790d8e0af45d347198eaa1d1438c475585a2335c4f547458eaa0b4414e8d9d0e891d563aa86a30d360b443b987810f0a159459e82d905a2335c5c247558eaa09943c147858eaa1e0c20982d10b2215f45eb87868ee716cc16884bb078a1b1c3b5c2bd04d61ada363c7550f06104c08f86c68eab32cc168472f88d227aa168c2d1086732c43c242d185a2)) (q (ReplayFast.packedGroup 6 0xfa43e542c185820b4216ac43d05d90b4643a888311ea221a160c3390152149463641c185822a1c54481c114e10b0600f82c105a2292c5318a6d09da076c31e8637098e28ec2c6828314e50b4612382490382291401c89b08383092412382d1146e268c01d802f12aa070452142d1808200cc01c89ad134a07044a242c1803e293c5378a79150a13b4653863d0c8218dc32c84c7053e291c019895a84cf27744e082471405055624281a7088611242278d1b04b902062b58b9080fb01f4040815503ef0af400684bb0956335c13589eb0af20a2c6ce81d682ab0b0403e808103ee0b4413382d902aa1c7438f87210b322cf466b8b850aca2f220aac26705b22cf466b83d5023e2e142b2813d032e36745f081bd02aa1ac416a829d0e9105563cd815517cd0b5609e841b04ca34e435886a101421d2c14e86d306e21664679874285a32f5c03e4267801a006c09b84bb0ed507f60fe879683f704842f8415582aa1c720fbccb300f907460dd8be082ab0a746ce87468103167c03e407f943e35e203ec07f0bd205543b1807f058207440fb82d10ece065c2f68761082611646d4869f1692313c29781fb0e2606f409e807d04121d3405f83d3010209720fdc1550ec607443b3807f0bda1d8420982c11b521a7c5a48c4f0a5e1a8c33a81f705a2065c25d8017095600440db80df0dea0974061838d0ada077c3a9874114aa2ffc3ae85790e9a15ac1d38a1883ef01fc2f4815500fe07443b3876303f617b43b0841308b236a435086d30972005c11b895683a3178c03f408183be1d0203fc2c1032e05541688017002201fc3b0808101be1bd4061838d082605dc22d81d11bce122c29787530d4619d450d83a704ba1d340ef8bff0e8102060aa807f0ec20b041688081036e1c4c0bb845b00fa1d341c486e10d42193c19281911b721d7405083710ea501f609e841305b201f41da8741053a07dc1c287531aa61d8c5718bbd023e13043ae41f788b60b6416d8bb309120d043ae408182aa01fc3b082c105a202043a681f7076a1c4c09e82671baa1d4a133c1f70e260b6403e8741053a0ed46a982d50ec62ef43ae408182aa01fc3b0841305820b441c4819708f20b6413389091506242c540869f075e1d4c198845705c21d740bb86930b2e369c1a3876708e207ea03fc15505a2003425d801b095601fc3a6808103760f8c1d68c09076e1d743a985791c020c8409b846c810301fc160819702aa0b4425d80170956004406f80810afe347c0dc875d0ec615e454540818e9a1bd4061800d00221c4c0408744858312641d8815508ea1c4c1818761063615d43ae8125001a006c09b82c105b2289451881b30cf2301423f449982aa11d418187610bce0c6e23a815507620c0c3b08713001a12ec00d84ab0ec60c6c3ae8579026e15ac09285ed14690c6e16c8155060611d43b08d2f151e0a1418d82c088eb32ec16043b185820dbc160830302aa1d840aa8425035e0b445d48c8f0ec61cbc3a9875d087a12641c083b707621bd43a684750d150c0e160830306de104c0aa84c50dea06940ba845b0c3e1232181c2d10606055465d874d0e26116c1e987410e261d341c486e10d4619d400680110b46077c37a8081044e16ce02c84fd0225124e5c2828707a9108e13d827d07b50c0e65d8302860b02944fb4303882605543898423060a0c0c249875c86071d8c20f83170d421b4c181858517221d9a182c7130b160c143ae458b8826124e0928c328847055421181550eba15ac65887628847159416c841f170e0f645c28753023e110c5b881b10c0e1bd2193c59919510b0621183270e72055439482d10b661cfc160873d0b160b642cc849317910b062c582c10b4a304459c85c70a9a14ac6aa872d015a0e144f8458b8b16167e1608be88b17159425d84ab0e7a15e437e873f0b322f22211c3270e72104c0aa872905a20b64385858b0e7a11642cf848b0d42193c5a386d317b61cd42118633170a15945c88bd70e7d18ce39e846f156a1cb2211c73d0e161a845a38bdb0e6a107c211872a8b6705545eb87288b3f0b6416e8381071a0e141c486ed0e5a1cac03e83170e461a8414e89650e6a2e1c26087cd0aca047c29086328b171ce42c58381070a2afc396458b8bd2162a211c70b0d461a6c5c78c1f0845162e385800d0036162c39583050e6a04dc0928a33144a0ed40de458b8e161ce422d83d30845124e2b584110e69108e6ce8722864f0554659872880ff108c16c800d05b6004435c878707620c9c0dd81b900fd11fe3a682e10ea511d605387528877166433743eb857a34b21f1c1bb1a290c9622d8bf8863706d416641fd8ad61e2a0aac1fd063605540068017064a0f8c3bd80b30dfe05ec38e82d9001a0b7400889cd0f2e2f643c5846f06b637f41d3854d01021dbc02c80a512990f8e0aa831b064a1bfc0bd81fd0e3a0b4423c800d002e0ce41988465014e0e1c05a843b07c61e5c2ef83050f361e2c2ce83bb198606321f1c387014e1194198817b08f2166c66e83eb18b61874310879b0a4223c43498b8f0bc614bc1f18551182a142c3a3443b8dfe1c74006801101020ee43b7805912950fae2ce83e982f6371a192c31b02aa07f438e83250f2e168c39c85d3196a1e6a1b8c2d905ba0faa192c31b02aa1e040aa831b03fa1c742ef8bf70f3505560fe82d106e2) (q (ReplayFast.packedGroup 6 0x21744158d010d42193c36982bd04d62e445da861883671aa4306805a8347097c4ec41738bda0fb442e8173009e06cc5d583b70886127c1fb81a282e70fb442e81b519f222fc0708173105601644ae8a7f0ae702944db417387da05cc42e43ed87da20ac20cc5ed0dbd0fb620c888507da013c0dd85ed053a29ea20cc3ed009e06ec169813d0bca234c6168d9d11490fb61f688cd0bd623442f6843f11a6174c65588a487db17b406183ed117e2f042298c390c56193c17043ed818604f423e841900b20e2c17f86bb0ae60fb22f5c6b510ba17ac68f882b0bbe234c09e8c2d199a22920b9c7770eea1f9a030c17316a61a340308cdc822b045435e467199c211ac46988eb0cb305ec320c59b1b8d18fe70083b7009e0b940d2886a87070e0c46f4111822200bc087459f8b3e01bc088463d882a199a31dcab715ee09144fb4639836e31ca2cfc2dd0b3d171e57c85c715b118de2fd82568c6718cc5568aa7042225a2319c633130208144bc463384163252309cad91b2e2be21bbc2db05ba0ddc03e460395be27a41248b0c865b09c419643a385b60b7403e83a318c5165e04985968bff072c2fd459f85b6167c03e41db8c26076a2fdc54100fa0b8a2fcc0151a95179e57b89f704762b5a2e3c23b13f10f8e1f185c70bce08ec4fa45e795aa171e124823d139d167e1d183788933024c6a6414d98f2053206ac7db01aa01f4065447588ea2bea23fc47f093115d66c68b8a8adf00042ba856f14dd165e01780ba8aeb000452e456f8472291a2b6c263052507be2b681ef148e09144d9456d9476374c4d443f9805e07cc6f143d787ae0fe2276c14702de0fd414b4089858a022226ac1df04461354082802f1315135e11c824513a908fe11f8aa687f30fe426b824b0df5135e4dd82411395126624c8a9e89ab088c12a810503e50a962ce817d058a0a9463444c7814a131a004c013001202ca11fcacb047e2792268c24b13c913360cd861c88db11b44ed44c799b6064224ccafd04822b1a244c9c7154e08ec54c447f88fe2aec11c8adc88ff08f43654475965208f456d42fb80760bea238c0f301ce2842236c9fb048e26fa231cabd048e0914503445d894a2e7222bcb05059629ba0b8c1a5088605c2036c1b700da05aa103c20704160844551420795ca081c5554437875e06dc0a18cff099e118a02dc0a500b510d6546816a88171a842fa43f987ae2a94564823f13c10ec61d8828a812b02545b643ef829e31ea1f4cbf109810c1e5a18ce485af15dc5c4429982f6119c6d28b52846707240e5825683cf079c14d421f875e0d620d7c4dd035e15420dfcc4b0d4506be26b84d5170905c60d78d3480c3045401485fb0459012e119801c804b0094486804b1a820094486891d050624a4492858d1235012e48d804b124a0094486891d05060fa2025c8ef004a243448e8281120205641f783fb02de245c10883bd009623dc030821d10260a0c49483c70a3a2482030c913008e008448b80ed0422056402f85ff122e084448e8025121a09d40b8891880970094486891d07f20fec6a2821d04ea0a62018c1251041009e1878026804b246c4828917040a10d448983bd081600940258031005e0414480802b048e02e44938339069e0bf4491892109a206fc31c867105ae0c1c1858083043e2492012c40b122e08144778025077a091c49382fd086e248449184d1061a06fc31c86710c060b5c030833911fe03fc05c4061808a039c0304437869e28e21f4c58d125100c61de83c300620fa221ac1d907f20fec14d440b91ee091448b43e982ce04da1f2c3ef1b010f8e57a89d904862b121ebc3d7048a092411d8a9687af0f5c4e1823913a50f5e11e824713710f2e34d8b8f183d0ec608c813686eb269c356437388b2104c6748c4e86e311bc5c2436987ca0da2013c02707ad0d860108d3e869711742054347828e36ba080c40f079502de08080b68687103c549402d899a00b21a0c45b13790cee29885f882bf10540af432188de36fa18dc5cf177e0dca07cc39301f10c0e2328303086e10d46e28cfc86071194053834318b619f421c86d90b750b860bb853c83f307ac14d41f3805e32120cecb550cb62d240ce82a706ea02fc1158b9683e30a0c37241ef848e09244d141c188de37a20aac34b05c205540f781c1046e145c05c81f1146e292c1028a4c83e307c451d81f9147907c60f881f315ce092c4eb42e184ea0a4a0f7c43d03de07d60e58cff0382353400880db029907be170815503de027400382370a2e0d841af851d006a07d2170c155013a024c5b5834b016600ec017803906b207d6169854f03e9099e28b80bc8383072c0038017013205320aac15501a6026467f80db1a9a08dc28b81c116ae0b0c0e98225044600d401780771b760b4c2a7835d189a0b4c5b8843d02ea0f6c13382e10606308c5d880a7067626b2181c56f06061f7466287f8860704946188bd90fc90b8618182e10fd615bc66287d6860723544538cc5119d0b8622d82d58c3e0c5a133c267105e20b44158dc11031099e16a8c0704cd0b566b587b107222092160c24914d507060aa8099046e145c12981c10bda1ae46b085508383055404c82370a2e12bc2538cff01b6353464880d301ba094c04e82d31b4e17a40e0850d05aa0b043e8887d11222224168c3930cc90b0651182c10f8e) (ReplayFast.packedGroup 6 0x91c55440c18672000c04388b3106e06f41d78cab059636745bc86d5085a222c128824f11b60a7458485e5161d021e04380c1019710940dc8c8e8183021c3288087036a06ec02785ed0c360fcc1d580c1014a14144fc8c85011e001463280de8183030404381bb009e06d465a833900060b2c16183a50c360fd41fb80a50196337441c8869027a0b22065c61d0c42066c34d8b8f0636215c60f829b03be210a060c0870376013c65a83ab0bda125c1d283f3118a030458e838b18ca237a060ccb51076021c0da886b027a06ec02782c30592029466e861d16aa1e0c0608c38810f32d419c800311d2021c065857d059a06b40db8867009e120405f80c3186e236a065c3390006021c65a88e9085217a423a886702861e2c0658ba50f1206a40248427118210dc160804f025e36ec052816b11160fe401a825f09fe0d744ef44758afa239c23380cb0b3a05ec1628c4912de1b8c32e86d3054e16ec1158521047a11fc57082810b1a05ac6a0847488530ce40018cb511d2021c16980cb82a606b4161886711ce0b14624819b0dc61874368865d00c1021e04380cb0599021e19c8003196a14a424f804f11d215f42f488e708ce10a467380cb106e1674052808b0c3a1884311862716921a6c30586dd0d66313c2dd88db0a5e148404383a70276154c44584fd053a164a043c04f106e23040438dd9085514a616780cb8672000c65a88e90b3a05ec29485b30bd2239c21484670196013c045861d0c4e196c36e85bb000234cc115824f0ada0aa22d9c2d30a530ce400182cb0586239c19c800308ce20dc65a88e90b3a339c214849f009e022c30e86210c4e1acc5a486750dba236c62785bb0a5e14842a8855509fa0e041d38d0b1181141658e8a1701d62be217dc55906b20bec1af4087809e20dc46080591116021c14e897c885310a441b449f837606c441b88e908532fdc433431b906e06d440342c9985a23aa160ccff18f206a2129c2530219007e475895310d1000e65a801f0006013c116c45b01ab0994058c6a10c9e022a001c173003e000c22d81b7075e32c40518147160e02c406a88eb1b5a1a8432786d30d1a33742dd811f014200042028bfd021d035665880a302e60ebc0db845b12a6215c43482650d42193c369842d19ba16ec1608862816306dc5b880d5087a113403680b11af5000e65a801f08b632c416483170d42193c001804f011705ec29e400385920c5c35086d30c9e1a7c32d848719ce028c0bd845b02e6168c216831b0f221e3c43588eb11be30bc09e8c3519ba1a342dd808b018e048c09080030bee08b4704431b862e1a84369864f0d3e2d2432d817b08b6254c43488630e661cc43468cdd0b7216ec62785310a66048426485670bfa090c32a822d05510b260bd845b107620e44a988070b46013c088c61f1b59032e1d7842d00fa1f8c0d880cb01a60442051c59d0b3623aa00fccb5003e0b240b988b70eb61d5c3ae87590afa32c445a85990146213c2d1866b00ea013c05f80dd113622b45e4831b085214cc29885690ace1a5a051ccb1116a166422d81771a261a8432786d3014632c445a845b036e2c1c1d7842d113622b40c885bb05830e24160409f815e0cdc0c380cd013d0cce29385288593007c0b987db028e0afc13582bd023a2de41ce81f703470a5c1178581027f0074097876a82770e9c6cc40c198ee237a051c53d009d007e0d1817319621714164801f196a22da03bc3a70a09007e45a83170d3e2d240cb8c4f175a14bc16385a30cc2013c00f85a3009e0c5c35186750eb61d5c3ae8759017e0374456838d014621e40ef86cf04da31e403b81d3113616cc64e401f862e1a8c5c7814f0eb61d5c3ae8759166a06ac61b825d16a2060445681e910f200741c68c150146007c09d813f018217c202dc39500b50b2665885c5116a068c20a845b02e6213c09e8317172a30d4350864f066622dc16486610bd61d6c3ab81731bf2127c4564333862e1a84327884f0d3e04f420a8c3502ee116c23b83330bd70b8402743339692313c2978599017e0ccc5a888ad10f20dac1b3829d0d260ebc49845c599761712051c3170d5218343518b8f082a116c02b8c15053a03dc09f8667014607ea2e2ccb10346121c0b983170d3e2d542e285eb17ae21aa2f5c26b05260af415a8c39017e2f845eb8d9d04a206f44478caf075e0a7446f8b0906ce2c3a2e2c26b05260af415a83170d3e2d2424385c510d2313c2978be11b3a093c0de8843195e0ebc14e8863161217961b38a128b8b09ac14982bd056a0c5c3518b8f0d361a84369864f0d3e2d5420a845b090e04f461c80bf17c2367412881bd186e0ebc2e98619176a17122e9c88d11ba15f414e81610b260854507449f818e031430c81fb824607ea0d1c173103a068c41c8cbb100e09ac5eb82bd107616642438ce71aba2f2435085650c9e372c14643ed815e30821dfcde102c50b56052818a83470afc40e4173834622940b988cf07da21741df81ad0362116c415804f02f60b521dfc77707da21741df882b0eea01d445f8173119e068c452849f009e0e54332449f87da1a0c42e43bf87da21740d188a502e6233c0a781a90b46037402783bf11990fb60b988cf196a234c0d189531149068e5f082bd07da013c6ce8885017202940d143ed996223440b988cf08b632d446981b1036e))))) (q (q (q (ReplayFast.packedGroup 6 0x5260a4817e86f30b6c16e8378848b243c495824511f1101e4cf89ef078e27da076c0ed12e627640778af0842f19e45798adf042e25ca002c005001e02ca185c093198107fe4e489e903fe2522155c2ab162a0c444c142ab86160c344c3416582d2059420340ed81da0aaa343c5b11b16158c1464681978e06aa076c0f301da27c206fc0df07e6348233fc56b003d0aae4a480f1055519f649d8935078e240a33cc679130e08445854679842a084c4be4671848e2c7a333caf915722c92332c81500b2220232ac8d911520b144304641915220bc5fb88608c7f029405687ea8c3f0a0c1408dda8c1f02940e846098a3616c22fec57d0b322cfa2fbc46117ba1a3c34486270dae064c21c8cc68beb119c3fa44f79a5e107423484f68b972ce42e58c910ced17c624b809c8bd729944d58245147d17962548bf483f3161c0fc42f785ee28020a2c9af05c10506057812b028205141f645d98bda186a068c19b01a10afe09282be8ba733dc06e8d088b9b119c4ba45c593d22b7c1228aa883cf161c0f3403b80760d622dfc2750d9d16e63ed81f28b6715ac14c45a98b1a2bca181c0a5060515b605c846f16ed156e237823488f316a422086fd084204cc23c452997162d7a28fc13508de375a21fc40d0ad6021a20bc0af087d0c1e07f8c8483e30a040f841f385b60c1a07ec0fd03e5040623081008263108409840c181821eba0abc41702ad0cee063833a857731d415d4505857a1762280c5e306390b8623382e0899b30dc45744c5814a0a6224fc4c1050a2e1a24dcb510d9e09b463543b78bf6320c1db42e38b5e0b8c28f4187830e0cdc1e0448f8aca2e1c42d448184ee09e45b2447f8aee36aa085c0d30392042a0e0c135038111e616b84be887f0ebc5ae442996a2259c6bf4307895612ec183441981421a921e6c5650d990ede2fd855a826304c40e043b3814e2cbc2fa43998aca2e2a178c2f107b10e46221817517a90e1e020832886f30de403e42ef85de0f620e4c1c9039609521c1c6d312d50dfe03e8c6a866311e4640417182e20a2a15fc0a7057d0c1e2fd82dd197a01f2181c0ad0fd10b4601a8bce857f0c1c0c542a3814236ca105c5310a6617f20d1c297053609b40f48bb882e3303c14440df87322e6a065c4610b7e2a441a140c18392071c111408799c60f3200cc1cd001600640e38137051d01d61058a9c809329641c88608803f32c4060801f06de01d40248869010e05cc051c47f1b5901d604381730182007c024817707d610a2024ccb1018201240dc85ed1c020edc027808702e6029c68740498182068c00fc0490182007c05188b3035a2dc40ba8074814717b40b8406d825e01b2024c0c1003e05ec0438173009201d604381730182007c23284c50146013a024c143035a06a405f87db16e2131416980dd009e17b403e88db070e012403a833107ea230414d8c4503be1a0406f888a81470e4c307848e803f32c418180c1010e05cc00f884f014622cc0dc85ed1c020edc1d0804f115a029c06189b701962832051c8b5010e05cc0518dc9116d028e0438173054610a200fc0c10832028c2e6808702e6007c15f804f014e337430e864f03361a842fa8866857f028c2e682bf003f007c47342bf8182021c0b982bf12a62c1c1c78856857f219c6248dc30dc5028e060808702e6028c21281b90bda126c700844108860e846d3863f11bd028e051804f0606021c0b982bf010e0b440b942bf8c82239a051c303010e05cc15180a31b8e23aa151c501018107462668cdc81bf19d45ff40cb811e340c06f40c1810e05cc0e8804f014e032c2f68d0d057a03020e8c0c103a2032a060ccb10196021c15181b50bda1ae4060883906fe230a060c2a30706032c0da86b90bda021c5e680c1103a0afc44d40c182f61664060438381960a8c0da86b90bda2dcc043883b118a0dfe5e682bf82e6013c0538059136e29fc4ae42a38546207418182bf10710a8e181808702e60a8c6e4837e860705dc0bd884e85cb17b40dd82d28547021c0b980cb0546013c18188eb10d210fc17288dc8607021c0b9804f014e032c2f680b913ca149423a83030c560e1c0758c3910d610fc43142a38bda2e640dd83b70766110454182a3116e19c41c188c4886f035c04e825a86ff22d45fb8868819732c4065431b837a0b32065c31b1976032a18dc31b100e05dc41c808702e6032c5eb8dc910750c6e21b831b062e1a8c5c7869b082a021c0b98465090221a4475813d186a02fc434813d0196105415e826b16f21b545f08d9d19562fb424b8251037a22341bf83d30ba60ed446144978896113415c4481810e05cc18d831708ff1a8423ac6d30c9e2ad221bcbd701950c6e4338087019605dc473817317ae372447440cb81960c6c65888b4885319cc027431b8636032c658808702e620e452d83168637032c65888e68197032c0438173063610e40bd881d062e1a843698cf28637021c0b982bf103a287c18b42bf810e19040b940cb9166166c0bd80c1810e371c0b94087818217b404383ab167a125a043c0c10196021c0608651036a213c40e813d0bda0e9444d83ab092e0fdc1fa8cb5116e0a6c2be81df16d221e2060c0870672000c45980c1057e068e08e82bd0f161e240a3826b16f20e740d140c18672000c04388b317c20ce40018087116632ec06042c9961a) (ReplayFast.packedGroup 6 0x1a8c5a486d30cea313c5c88dfb1ace14bc1b485330a62159c2b485211006128c1d7849f0cae19a42a9880109fa0e2431a811306260a7c02a82e6886f150421b8c3a871f35e46958803093e2002197c41308b211dc1dd85fd0da21b6c5a486931706313c197848b18760d9440241a996e205d40a784cf087a1f6c0d482a103e61a0c0a680db01ba0e3c20a843b012e093c08f8154871f166c22c81110f5a11b400f8bf100861ea41c78d2b0f561a8414a8e0688db10241dd845908ee1eb42fe86d10db62d243498b83189e0d94245443b88b20c5c000843a88d3102423443258d322e2a01ac14f168a1b3c34c892d07ea09b413a839107b200d469e41b9824a0c940c581b9014a1f7a01ac03507dd11ae20a8ac302ca025a234c125012d11960db8c2888972e2c1fa81a288830fb40874097812e36a221fc143132d10960f8828e883b072c65f86aa881711642ca410b88860fdc08543c980060eb60bd832487570ef42108133050a2d2a0d3c1a703520fdc1c843a590d2218424f885a864711d4205431f881a15ac32983c8863b04cc05442fb97920bc62b2856b05e10be626387de85ef047c09986191322007a179c11f0266263c00f42f18ab6007a088c46702210bbe2fe801e85ab370425e42958aca15ac28f801e844b01641124285883e0bc2112c39502ad088e111822506460f62141cdc1003d099e3378dac83770a0c14082750ae906e60ba817b19be214a0d7c53f0466037a0cfc57708de02a417982771b1a2e120c2c0a10a4209240f7827514c1059605085210492092c55e828302c905ce6d686a10da6193c34f865b08ce05ec617859b19ba1a342b285bb0486047c12482a904c60a3c0b2c1650596298c35a8d41095905965758b0302b235044bc40df8bc614fc6d38ca5063a11040d740d184ee363205ec41f05dd02a62378db0805732e40c8401999aa0b0c17280a900320af401587fd0fc219643f6402b803202e415e80a90bda02f4068804f1a2a15fc0da80df015a00aa06fc4cb0f6503462f6801901520af405e846501a216643478cc7023e049436d8625166629643d340d1803218fc1e280b9015217b406881b90d72061417b40d181520f142f687b3087e0b4a05ec7eb0fae02f40278d15036a03443dd40bd8fae037c66287aa815317b405e8d15036a038400c82bd017202a40b980a70057120423480190c3e17b420e86bf078a279c4f689c702ca0a6450482850aee34bc4d082f9005607140ac894c82e7038405c80a513da059414c88ab028a212a054c01901c217b405e8d15017211a430f82bd058606d420e80a502e6195400c80e1017217b44f689c713ca059411c84630152099c4ea41738ee611b426e8ca282cb1afc2b2858d151e2d9418f8a04817b00642f680bd01c202e40dc857281bf06e427b40a981c202e40548a08817b0b0c06f80a7003e038400c80b902e602f40b2884082e7006407080b901be029c00f80bd0032038405c82bd0bda05944db85ed036a1ab44fe41658032038405c85ed024a268414282811412271c4f689e50b1a08e42318a0513aa134c65140bd8ad600642f680a90179037e161801902e6037c46c80cb1061037e00c817301be065c2be8019057a19042b580cb12de206206fc01902e6006415e80df1006212c662886081bf00642f681b501c202e42b940bd8a4a28245038d89017900662f68019084a186a00cc5ed003206ec1d640c3829e2d1200cc0190bda150406f401982ca030c0cf85df018605940cf86e900fa17b417d80c302ca00640cfc5ed05861ecc0cf8c8b003d067e3da856b0b9a0af43d382c50ca206d43d240c38bda322c16a801f08c205942f683a505860af4225819f0ad6030c40281451069030e2f683a508c2067c2b585ed074a0eac05286b107160a5406182e10c3a189c2e48c6f0dba16f214ac2990ffd067e4208821104e20cc40586ad02f60e2c052819f0529112e0da8c2682cb17b4645816505ab0b0c00cc07d0bda11ac1d285d907560fd400c4165858617b416a81650fe21fbc15e87d9198a2fdc00f847f0f79059616a81650bda322a0b2c5ed074a309c00f81b508960164052812503160594310813d0d122f6c43242d58bda322c2f682d5184e10fe00f81b50a720af421f45398ffa18443e2443f824a118421f87c301121f7a23fc1b51a29112e0da844a85ab17b41d286510bb206d420e801f024a112c02c838b02b6188416a415b824a106c33a8b8f0d12306c0ad858d0685112e00f8125057a02940c5861d0c422d543448bdb1ad2216a17dc47f063900662eb85db0896169c29c82fb00320cca27cc27504490a9e2ce82a6881f127c6b24165881e049427c818a809b01340b244f789ee007c6b6868e8d4b0a7435244f7884a11a409982d709ed132e3ef8bf70f8512f6614801e895b132c5394019895a12f42bc80188b7f16fc69e46bb84fa1b3a35ac15912b11ac63d48829028a2002356c821058a202a353c6d30bf9053667f814c8d4b04f40bb8b7e8d3b09bc14b469984ee1b3a34bc54506ed1a3e206856b010f117c04340f181d603c44a140ef81de26622fbc1250bed17f622f8cc6819715ac065430f881a17f2155c2ab061d1296252868e8d2b137c29641af87ea06ba347c4af0a591a2e00481888cf32b3c51483c715ad0c3e58c8985061e2c4a0bfc23b13e1)) (q (ReplayFast.packedGroup 6 0x11bc44e8b6910f632743678d3d0a0609b4137806f0666105a027c4670b3205ec02782cb00b60b140cd8aff0c3a1b446da819080b705ec2cc8dc708ce0064404885f0afa331400f805b093e11bc02e88590d32033c422404f82f6119c2cc804f058a066c30e86d10b7606441248a66809f05ec23382bd086e01f43ed8599003220242be8cc50836007c02d805d023e09dc09681350d322fb46358845053a013c3278d170326106442f404f8afa006436186e30b26313c27e84ff0a5e216412d83b5093e0cac2cb804e80bb05ec00c805d0d861b4c6b38b530732217a02ec599003201745c58dc710bd017620d857d0aca24b46b88c9e80b7106c00c83f507ee363420f829b168a098c42c81d9108a0a7427f805d0b261b0436186c90cb61b4c32282a90b76090410c405582862f2a027c3b500e236f2001ccb500aa000c02d8107009e054c22c82bd02ee36b408886a10fc2193c5a386d308ea06dc30c81911156028405582f1075e0c7c2db81c50309041e15e8854809f0af402d8055196a208c02d8cb50006015442a8dad0d462e3c35086d30c9e1a7c09e841508b2013c3f081770196082423a86190322007c05f88ab01420ebc24f810f021a2284165805302ca058413385b70b1210c45e28c371161016e15e805b00060154083859902ee371c0b482fb02fb04443eb4169979206dc614867e82ab0ebc22041078b3201de22c826717921494178884a80c70d4c031405b857a0154001805b003206f42cc8459064e007c03b8415062e102c35086a30c9e1b4c23a8675171e37ec290810702ee0b840c887d7014206ec0f741078f72212c24f846f044a212203bc7a70ffe01ce0bb811080b70af402a80030b3211640398415062e102c34f86a116aa2d2432786d308ea37ec264805b10961d443a78c390c32159c627812102460cec21b88a280b70c5c35084750c9e2d1c22c86d31bf6148402d801f0a46166420a840b09921a7c5a48b5501c20ebc24f846f085a01dc0bb8c39032202fc05082490486043c1af82cb013a2b2a03bc599082a102c22c87270e4a21244268567189e0f4c1c4852f0a66155435782cb0c9a098453540738b3211643ff81771b5a099c5e48dc70d42175440c84370c9e06ec1d7849f1036064440b838904960924550405b9bba01cc4254003857a000c65a805500b6208c2d187e1035a10fc45b81110ad610e45e4405b80aa32d400185a30fc2013e02a8cb5014a17dc6d683230222007c35188ab087219d45c7846f093e2f2411288a080070af4001804f035a10fa027c0550b46000c2cc87db03e6013c22c83170d421b4c6fd85210d461a6c327869f1692166420a840b0fb607cc23a805b059615f462780350a5e154427e829f0b260a7443a405b862e1a843278599082a102c2b2814f08b22dc40d3843b0722093c708404f8f4e0c8c6d68bc910321aa424f81bb053e183464e805a8007168c193804f0646000a02dc80f0f4e016c40b4073824a04040c582df054501ae27f830e80ab01dc08382e700aa01dc083806b00e61f6c15081df0d9e3274136826f0a0e18dc2fd8d4d01322d42083c07700aa051c2cd82f31bda367a03bccb5020e015414b81ad036e05540be82cb0b36116419282d102d201dc6a08b75006607c413a84df003e0a4c2ac8d6507020e9c65086a10c9e022c6e387ec80ef015414b8cb5020e06dc0d6815502fa0c941688055052e051c0db859b08b201dc290826685a30a5c16582d100a90c9608887d285ab0dd46c781ee852f0b5402a4155852e1f12083c459020e0f741658055036e05540a383250706148403b8d410ab215441c0852f06e501de165836909aa01da1c1c4590b36099a1b4cabd08c6134422b40778fb6001405c802f02c603f4041809300ee096c2fd832f8b021a72192c2d10b7e1edc14bc17b0221041e02a845918520b0400f8281020e0a5c59881ef07061a8214bc2d301fa058c049825b0a8a15ba083c05502520a04614801f0fb6166c150806d086e01f40838c6b021e0e0465086a70d4104a60a3812904da257a140c147050209d44af410780aa051c0b982a103be2c1c1608c03020e0c4c21b82968627096c5b58df516cd0a5e03e8b0700da051c0b981eb03d20b4c2cd85450a6e151c1798c290fb6051c20282970d3a09b413c84bf07da139a173c27504360a4a168c633050209d427642c1828e31c4259816a847f08fc26b8488846709b41f640d189ea155a03cc1b700f20344639415580aa0a8422c8143035a10fc00f8b310d421b4c6fd8001039619ac0f982c1049e04bc0aa41f5829a07d40e382330a8a0f5a0d4c44d088604bc0d482d102d50a3e0a183f918aa05aa0d4c44d0886050c097816b07f2264a0b9c293053609dc202405582e6015465a859b02f6371c4188459082636b45e482671b82025c34f86a10aca007c08f865b0c9e06ec66e8e0b051d01c61da807080ab06a40b98054853f15940a787db052a127c0cf81a307ea0c9427841a9835206c41658459053e0c5c35086d308d637ea14fc7db03e6166c0bd8dc7029e104c0888bc91b82025c3d58565003e047c14a844a835306a42cd817b00aa105418b84690876102c04b869f003e08ac2b2811f0cb60aa41318d8d0d9e109202ac17b056e166c15084590e121c1c2be841302221e94197801f086e20141c7869f0d42) (q (ReplayFast.packedGroup 6 0x53403888e1009e1fe405282bd117205ec65a88ed0b3a2dc421e82d3089a01ac00f8135008601bc46388d501720ee41c58c2280d711ec00c83bb08c23074092861d0c42188c5a483310d262e3c30588d500ba0bb4463404f803200ac00082bd117232d447685a310da01ac0db883d027a022463482a5003e18ac31682630c9e2e3c52c88d5093e231c367804f112101ae00c802b000201ac41e82bd117232d447685a310da0b145338a750502290403c8205112101ae015800100320af445c8cb511da168c43682c502f6016e0448c69003e18ac327865d14b20a9c46a81bb14ce08e4520402b996a00ac00082bd117a116c02d87fd0116193c35084911196104c62c848b11b20e341cf88e480b732d4015800100b621040db806d057a000465a87a30f3e2c1c03c812905a60a0444a8c6b03ba153c2a38313021d016e0008cb50056104c070805b10e2116c15e88bd02f61e843ce813d196e007c035843711ca01fc46c849f11960e245e884a10c521a8c06280c7171e07ec027864d04c101ae65a802b0002016c4388cb7003e104c15e88bd02f601ac165843711ca01fc46c83af093e232c1c48b0080d732d4015800100b621c465b801f027a104c15e88bd02f61e7c5318437053a239444a8c3500fe1a6436781df017e2364137825d015217ea02dc02b000232d415e88bd08b6168c3fe808b0c9e1a84209848b18b20e3446c86b311c900ae02d8001057a00ac22d806502ee254c17c406588b6214c06a87c2805700ac02d8001057a116c032845b036e254c17b863900f605ac689887d113e014c35184ff0cea10dc08988ae80cb00ac20981b7057a0004583843700f20b0442d8865108e014c1c48d2b05fe13fc0df405b857a00ac0a1866b035a3184169807101b201f414781f5025e01560b5803305a900ae00082bd005600d420a805510a6116c09e8177196e15f46898209003e1a7c35080bf0c9e06446dc80a1014a22a43ef83af093e30dc087889f115e0b2c1c489411789015600082bd005600d402d843700aa05ec22d841507ba190403f886480b7116c1ee831701621f0a02ac001057a00ac01a843700fa0ce422d859d0fb600041ee83170d3e1a84351857d1692193c2e783c9075a14bc23783a500de0f2c24d8846806b2084356899480571f6c00082bd032e168c0a781f3005620843ef845b082a15f418b80a50d421a8c327869b0372064400f8175006a2dc40d5887d015602fc12f80f9115100ae2d18001001e00042d1845b02f6015431f802a80ab29a400f87db03e611bc03780ab0299003e11687b28017321c0454003824a202a000c001000632d400c82bd1176166c0bd800b1b8e235a005c003003232d4000800f0ff60af445d800b014a0bc414c400f996a00040018019001606dc03682bd0f321e6c61482c1160e04a403c843711d201944648c6b1126238c2b584ff0696055446b400b8002006465a8003001621bc15e88bb02f620fc09e800f0ff60b8430e862116aa2e3c0cc8d85182a02fc4718d511125013e20d829d1b21003e65a80010006006415e88bb0b36002c437883f02f62f6400f83bd0f321e6c6e388d7075e127c23781bb119201bc02782cb00aa337434680a1023e08fc1b4809d0a4e0ab46c782010296003c0668451172602145a8825107f90156165801908ce188431383cb0dba224c2dd84d50a420da2027c8bb0b3605ec6e388d7009e3374050810f019a0b52027c13d0f321e6c30e862116aa0f2c0cc8893017e1b3c2848233021d002e0008cb50032000c15e88bb0b461fec052800b035a10fc2d988e88017000c00c8cb50002119c15e88bb0b461fec41f808b0c422e3c33a8cc5003e02940bd859b0532371c46b849f08de1acc46488e300b20e2c0ab40018016013c15e85990006006402a88510fba119c0bb814505c215ac6e38627003e229c36e82f1052a16ec0de81bb0a4200044c581ee80ab002c027800300aa00640bd85991b8e016c05281d105320bc442f405b8afa1fa43e082f112dd0156001804f0016006402a8bf700b501563d8860f1011002e02782bd000601ac0d6843f003e002c22f8143035a00643af87610d1e0c3c08f816d084e33fc267889d086a35ba005c003009e01ac0d6843f003e0af42cc801902f619ac03882d3034a036403e828f03ea002c09781a900aa05ac18180330bfa15ac368865b1b1a098c13c82a913c608e44e2406b857a166400c806b103e15f400c82bd032a17dc00f846708361d843af80cf059602ac05c88a713da11d4679829d0d861b6c43d86250069033e00c82bd0ec21d7c21e8b71029a05d40378dc7114d01c62a085d280d705ec233859900321f6c0f9806b003e01c41658dc7015602e418187e913ca337412f861d0c4e221c32d86dd0d9e16ec131823d055102ae16587db03e6053c237849f033e06ec03781a30b0e16042fd8333097e0da42a884d51ac101c63ed814f057a10f40a684cf00de02e430f82d480df04d40e082f51b1a09e41ed406b803233142b584c50f610176215864306d63222027c003009e01ac00c82bd08ce06dc5838c29113a007c03c805c80d7000c02784670b4606dc00c8b071852007c03c8a1d061e0b1442c84ff10890176035887a809f168c00182bd086e01f43ed85990032013c40f8851027a15f406581771b8e007c453849f0376) (ReplayFast.packedGroup 6 0x3ec07a88a9071a02fc2664071803e000c204845b091a016c350864f05c1016e007805b10a6002e001801f0812116c005405b8086007c0078283064e160c42a4059801e016c21c80768057010c0018487001e038418d400380562f5c038802b000601640218147065e0b3c2f482f70ed501c600f80030086003c3e2832717d21f0a001c02b17ae0fac001807b003e2cc43508b471962010c204845b04d6335c6ce849700e214740618841112a0a7466540c38da62d1c5ed856b08ea16dc06e883080f715f400f800316621a84369864f018637741358bed06fa031c1d186d504a2093c00f840900062cc43508b4708b601c46ce869f19620eec419810b0ed601ec08f84d909be34e42a980ad1b6d042e254832f16ea350c09c810d178a0ed441340dd8a42087a001cbd71962007c204800f08b60fac24686a1168e000c4068bdb10e1000e1f58cb1003e1024007845b04d62cf46ce8bed091a1a845a386d300e21474061880b0006211c1e9829d10b618f41da8cf481871664177408180860cb2033c043018a03e4060827304e2074c15d8c6b00ce078403f825d04aa13bc64d4059801e121c02bc1bd17c100c60e681c700e100ae65a8057003e016459886a100561f840188cb10fbd00c6369808080572cc40218cb1018622f4696857d0d462e3c3508b470c9e1a7c5aa81770812003c23b8035006204f461c818d02ba00ac05f80a100a6365444f40c3808634b459886a1168e32a42cc8bdb1045016600787b9001e32c442980430ad6162c69687fe80af32c465a805900ae007c045895301ba15ac3fe40599962015c00f8cb500b1015e658801f001e015c04580c281bb254c53b87fc818737043e14057801e370402b402b827a00aa045c1b7020101664a98a691b82210202bca69101501260e681c7016100b622d839503661242007c00f035a0402007c0490d9e09b4061857b08020fd40a7832f03ce1f6c65d804317d200b42d185b908b6003c20a83170d421a8c354864f0d3618344968057014a022c08588a907262924029805901b9042e2dc86b3066622bc085889f074e04ec17585fa82170e3422d8059062a056c16f8371003d03762f7889e80af116c3ef8a5907920e443f581c107dd01262d1802d00862fa465d800f00ae1f7c43e80a50091015e18b86a10c9e1a8c22d817b011629640c787d10fd60f2408f83cb09821f92007c00f1041012614e825f00ae012206dc5690ace082a016ccbb0059036628e8422805b32d42dc845b01ba10540a18dad0d421a8c327867b168e1a6c5ed801f021600b43f0876501b221fc06186cf07ea15ec136892d014a04bc1c881d307dd03665c7869b053a0f2c60a8cd11142315c08f8b3b083e13042b288b107b21784455402d8b7236b43508b4717b6007c08587db1b5a1a8c34d869f169210542dc857d189e14bc01686cf125a2d4413680db01b201545f881d3018100b60cb8bad058e36b434f8b49189e15f42cc814f0cc219b46d686a90c1a1a8c34d86a10da6193c20a845b081616ec2b485670a1e05140a58393014e0ecc3038a4900b200b20a5c65f0c8e19843368dad0d42193c02180a500b6062c097817916b214740e189ef06162b3a0a2c7c70dde1bcc14e86af09d2164a0a1c45b0b360c5c35086d30b761a7c32d8415012e047c2058565158605ec70580c481bb04d44118bad032e168c0a782c70f4e19842be85991b5a1a7c5a485cf0e1a1c440948bc90992143c2b386af0a66206c35980dd103206ac0ba8672821706c4630810b19bd04d62cd817b082636b46178129012e1a7c3508565023e196c32780c51c163372098c3931a4504be22d8191031610e408f8bc90aca0302094c45904cd044e048868a820f010c408410180860b3207cc04315d1035602182ce819f010c5f540c780862de2062c0430519030602182908163010c14540ab80860a22044c04306f50216021844480ff010c060407b83920eda03cc04317e5005600a818680e3010c0b8400180021ada037c001092901b602181e480d7010c6c9405d8002356202dc4670a79015606e807d18f1013e6758d8f041901264b883bf13ad010e161800080570eec09281010d220c240ae4001800200640158043009206b4436804f0ff2029415e88b902f632d4476857d00aa187452c808b031623542298461023e007c21082350262367c13c86cf081e0a4a02ac2c50b3a0672024c04f0032010c0de82cb000200ac3fc80a5057a22e40bd8cb511da167402a801f00922cec24f88e111aa02e41a08a590c3a23f4198404980aa007c0278019008606f40a7802b000220f43fc82bd1172231c02c805b11aa012412f8891168a1b3c0ef869907ea09e413a822280b7053c02182cb0032000401587970f2a11bc0cf806f03460fd42c38581097e0ccc2fd85511ac21b3c34c8279171501560278019008606f40158001107a1fe415e88b902f632d4476859d183a04943108b8f00aa231c66888910d9e077c28584f880ab3074311860b0c422e3c23d8461077618743498b49024a029400c82bf11aa1acc02e88e0808700ac0008019057a22e465a88ed0f2a1e5c0278043107a015443682c50ff2051c0b98a6703be097c448405582860534267812f051e0152021c019000200ac15e88b902f632d4476804310da0b1402d40438032000401587970f2a)))) (q (q (ReplayFast.packedGroup 6 0x1de402185a310be2fdc06588a7003e09ac15a803505250066172808b018620b200bc0c311a90046559867115e500360e581c719d5000e16d807d06fa010c00680170032000c03e82dd00360b6c00880691a9a2edc6314069801a005c00c8719016a01cc03485c680e7003400b80190e3202d41f1405d8bd2171a00cc0f5018612e4255852d15da00643cb877b0a4a02b402189f48033000c16c801913a20832001c0df00860174658800303fa12ec25585790bc62c9a02eccb100061e5c00f840d03fa12ec2558579001a005c0398043010e047c092871d00ba075c31c80b3060a1bfa06fc07d0742037a07ac07d0736037e2a0837681bb0cd428a835881b707a412e40d7818e094436a40cd847a2b4c56b858d1599030e6588056817f151403b825a817b077c367805904ba09b403b40a7859e0b3464e84d50a960832051c24f06c5025e1648ade811316640944083841a262c33b405b84fa016a03dc5c3016101e62098d3880ef035c1bf407380561e6a038c26d052501be5138ab1078e2ada034c54d0d2d019606081190161015e02b802b001604cc210826b19ae367c6ce80ab05ae2dd202dc27b0a520f6202bc00b001e121c02b802b009709ac1498043018e31d401ac26b073a08bc11881eb074601e2005c00f009601a4015800b185206dc032400b8086003c243831b009601a4007880b0016218402d817b08b632d443883170b3a15f434f865b1692173c2978035108e0a741e9885b076a0c04432838512620f82034c05b08b60f74025800b196a23642098a5b1ab9016e015805b02661084007804b10a6002c4548c291b3e06dc02987df04ca0e4c053842f0d5222bc306813101ee150405f8b5104be21f202dc00f0096214c410813d0056116c13282090d4602fc34d8b8f008632d416788bd0afa016c3678d7f16a209bc2a385ff03aa327202dc41310fa0a741e9815f0b22227c08f8565050a02f40eb80c0809704d4025800f0016028c425404b809605dc00580690b36371c15b802b00b630a40db817702221fb2034c04b0016028c0158c29036e05dc0be405b985206dc1a38147065e04cc044842109060ef415784790bba367c2c286c50dfa01dc6a785430aee02f41d58082809732d4025859b02ee002c6e382b70b3605dc4188415158630bc18b8129012e159434f811f018a196c705404b8146012a02cc7db0bf615c413786cf020d012e005845b11561d443a78819082a04f418b857d186a1a7c35180bf16921a6c627852f00961f5c5a8887507a60a7444b85911bee0c042b485670246048419d88a2801700ac005846f00b6108411a813307aa159426082df00b201bc44f8265072a1a8c1f3869b09fe21f42098133011211bc11a8069117a15f4496406f845a002a02cc00b00b601cc015846f046a159461782650d42193c02c405b8016012e243800f01c2037a005c00b009601bc02d87de80df104c0378d5d0d461a6c35086d30d3e2d24025802b0016295422d8071084211bc18e82f1026613041ea87d505be1bc42098d9f0a02014c3f083150afa166462787d90b1e16d4297839b187901c601581b708263574350864f1b9901be025802b0016003c23287b8809700ac00584210826116c02589531aba01bc350864f00e206dc5c08be280e31ff43808069828e295418e807a80b706dc614802a809700ac005800f00961f0c1d7873b036e295402d404b8056002c210841300dd002e015800f08b6002c132869f0d462d545c7806900961f7c4298c39017e04f45a48413196a22f4038857d113e0f4c216887d115e2d445e2852f1925012e034800b001e030c24380430636010c132869f16aa30e405f813d0d462e3c209802b08de116c0388cb5059e036c1e9804b019a21fa025c3af02ee099435086d30c9e1a7c5a4845b189e14bc6578b51009621da06dc3af16aa30e405f813d1692104c23b88a10afa313c216852f11322d441b6836710e61a4414e89308187003c3dc800f0e4a1c9c132869f169232d442a8599175a313c21682c7109a198c06d8bc880d3002c41087a7075e003c3ff81770e1e1c4c13286a10da6193c015845b008632d4411842d103600a440b804b8712012a014c4c100d204b41f483ed066e0c82005c02b001e116c01483170d3e1a8c5aa8b8f026a030c4a98c39017e11bc243800b07a6037406fc1bd020103760218cb5059e2254066cb511afe151429b8417046d002e09e84130fb6002c5c383a700e215dc1bc85010ff9002e3b880df0015030e09a8029001e0c5c351869b0d3e2d2432d8413005632d4438857d0b3a173c2978035108e0a741e5848f193d00d60bd8b7a805300ac0078029006a1c7c0d788408053104c01583c50b363574617809702521a842b3864f00523372038c41f09820ba45c383a9023e01c203dc32f00ef07e429a40298052166c34f865b02f6090c08a82a880e3057413f8053166d01be1ef83cd012d016e0a3814102560334087404b832237ec018c24915e100ae65880038056000c016c04318ea04740a381f7073a031c197822f027d002e1ee88ca800700ac02d8071001632d445e857d028e0cbc0fc876308b6007c2048003091a1a845a380310d521834351869b014a34e408f800104da00b443e892d03be2d1403780f90c6e0fd425f8def009500b6052802d04be227c5a680530262) (ReplayFast.packedGroup 6 0xef413587be8013010c16680b500a2002403180c0801302d40288043009233ac0d8800900c902d6028805d016a0d5c1a8835d0086044c2f540b580a2010c06d8ceb019a17042f180b4819b010c028805d019a036c47d8245131a0d7407a40db80a2033402e834901b62dac04982b307ca04645b183ff022104661fd81118116058c62a816e81b703340d28048819b022c0218443012e012467581ad0239025e22784470892110c15887be80c72c440664051808619dc106809300a204442398b6d01810146021867701b60b3415882b3041a024c0578d49039a030408c803718aa2db400d808b020a03fc19c8063076211bc5c283f500a209442d5802880eb025c108807481b7010c33b820d0182024c4b381cd023200dc62a849900ee036a094c54904a5017e65880288043008402f409f9826027a034c4db16d61514034412386862d0c0c640fb838e072c33b403b841a020c01d80b8818f00cc1c34027963e009c58b40bf81ca030c3d8406b877a1efc07d860880bb01ac06380bf00ba010c09180ad0b8e178c00b412381ca030c181405d80d6031c021805c817f010c063806b017e152c2e340bf824601ac06380bf13d227cc2c686bb0bcd02fe03580c7024604ac5ba80430a3a030c16785ed0a9a152c1948949017e085c09488808257137c091c0c7020201ac67582cb047d044e16580f4818f145c080806b018e0b2c161852d09be034a063c0c719da145c26f8cc90a59031e28b806b018e17a42a5852d09b603d631d8d290b1a1712069c04312c1031e0358960817f2b440bf8af080df0c0c056801680d701ac65886950a2200e461f845504b501ae02185f9196212942f2806b01722e7c024861280d7145c5a0801d006e136c060404980c201242e185e300d601bc2528339005201ac0378061008601242e185e3018e33ac25284b1095e009448885b102262d8a035c0610bc6012426d85c30086009467589110af2048c2af835700323474035406f80c2010c675804900de151412d80ff059901be05c8571040603d2032c68500dd01260308049008633ac05c852706ae17a42f18025122203040588d1d018e034a024c0c1008633ac01b80610092019405f406f99d6007c17e8a2b0cf208e4037406180c219da094c311061a27fa08bc3c3022e2632092cc9108a101461f983f700a1048e2f28d72806b129c01a410f82a2361a05ac5630169016e0e5805a81f307342b0801c80ff020403f40f180ee2d42077c5450a9603d462f840303cd037e01c80de81db0f8c660867681bf00cc07640d189e6034205ac2b30c1102be4878937048e24aa03ec07d04d202d406f894e80fb01f405740e9931225cc123896281cb17b406a40e38a0635d206fc47101e1016e277805a81a7158c2d840b581d603944a3407d81d201f2057ca1101e603ba04fc207013e083c54d409f842a081a034c0690b5501f62388a1101c6277201ac4af066a01f2009c013021e0ebc069810d038e094404f80b501f200d4221844d03c214746938358813f02bc0c08df280270ebc0e380d3021a027c009818101bd027e0878537013e034c11b8254813f0ebc069810d038e060c04f80f8821f0ebc069810d038e04940d883af021e02bc091410d807200cc08641259a4e075c26c8552824705242cf412180ee096208ec449088e113c0488d1d02c605aa08ac31904ad02a61ec80a8804b00944958239121d04462e580930ced03361358d8e814f029c6f880cd01b32c342c68b1e817b179c5158407047628a41e38ace8153019c00f40a79be216a456f406d801e1f3a033ca2b080e09245168b17078e2c8a030c2cb0add016e28c801c809716642ce88b88053005c00cc0c30032019c2cc857d05ca022c03680290ba2173437186e70ad6193c32e86d30c62007c24e804b00c2207a014c06d02ee019c00c8043075e00a41358cd700960ad436a8497003e09442b5868f049e17d408f8b51014202ac28e835a80531f6c16280430afa0b94045881f027a314400f8029113a2da443d86cf03be029c1b1805a80db019c2d180190b32010c172808b10121cdc628801f08de044442c806d023e02a4025885101b21b0c30a8c1f108a1b3c05380bd0082108a06cc0a908de119c021864f0da633745a985bb0142159414a8521041a031405e80d880db019c00c85a301160b944048c51003e044442c806d052a1cdc021804b10a21a3431083cb108a029c0ea80bc80db022c172880908361cdc23385990afa185c4a886db09fe1894422868d00da2142088c7370051019e2d182e50032022c41e886d17ee22e4025801f1b3a1a9444840038006019a014c0030051042e001841c81f7000c0d740f980061a0200ac003002903de00182e281eb000c19940df80060fba065c00318f501fe001807e816b000c5e340b380061412036c00300d9021e00183c080fb000c2d04073800625fa034c003178501660018b8c80af000c2d7403580061aaa00ec003097d006e001801c8033006417280c311d9006606181010362022c172883f10de032c00f804308ce1e641d78019015210b4471804b00b2360c00d829d112602f40e980a6803705dc23e892f16122c3c1b383651b3630e200cc2e510de05dc045883f027a119c20d811f19a610cc029829d1ac6224a00bc2e5002e015c46b401785ca005c00c80c305ca)) (q (ReplayFast.packedGroup 6 0xae2009c04313b1004602182b4800f002c021803113e1000e0218013000e040400e80231962000c07d801b0086053c19781f90c06147400882931b1a093c0f48b350356042c221803d09260002008c51d001609f413d80110056163426c80248037053c19781d30d9e0754136801a800f010c00e80271962004c003896701aa32442ee81d3046e12bc2538033008200f400181010046180c00580c3005609f46c482931b1a13b412781c1037a043400b854f0a4a085c448402b8086002c00880a900ce163400f8025083e1432013c0430006040400e80130046180c00580fb004e1aec008858d004a1364110821d052633641b1807104de367c02d80f10379009e02180030202007400980230c06002c0eb84d909c600442c68025808627cc1248af2804700e41838b670126129c2148d4280270074001810100860f8c01c801300860f8c1838d7e803b000c06a801d00430024055401d808619dc1068b670a3612dc0498d49015e03ec080803718aa2db404581b117a600ec01a846f0761001602186668007010c16780150a96153402e800306720014367804309be349c5ba851d018e037c10b82ab0f91005600180b1001a02aa007c00300f5002e0218b25008600542f685e915ea2c3400e800b1312003c010820d1a822c7c109802304362b0427581da8043010c57a80fd02c600bc04980831a822c7c12a82130436008a007c0430016262400e8af5014a27d407e8163142a024c0758d5f1635002e021801d15ea002c05280f301ce27d458d8a150172153c05b808f0672009c01280ec8017010c5868af50422014c00e810101f617a42f680151272008c01089f5017200fc015800f001611bc0de80e3084201442b6849309ca015a01fc7f90ff6119c6fd86db0c4a062c0c88cdd02b205dc3ee80bf06de1f02010c01d0bd217b400a80210ff21fec2338dfb0da22d246278043161a2bd410882610c9a17cc69d81df1581008602180a107c62c3457a8211003a04042f6800f037a054c130864d0c020d840108a15008e00961278ac080471f4c3e880890f9d0076021801d02022bd458681cf004a08ac01189f5015a0012011c04301c2028407f8105049a28544c48649008a08443128261031619340118159024d009602180e102022c3457a8ad507c603fc0848105142a2c6c4c4808d008a0844130864d0c96180430280c906ce2c842a38b1f0622130c05382871459007602185e9002a0024030820d0156024c00cc037003202ea00dc5ff00aa2d4200ac0430bc62c92008c04300362c8a006c04309b60a1c00e800d19d623ec1228517004a14b402f804900220b3c166845d0af215342a5854500b2015c00a855d09c200fc08b839716c204dc0268b5a8023010c143801d00922584021801117bd0126021805f050e0074675851709b6009429680e5048a23ec0068565023e013c04c8049069a007c588808b0b8a034c2a581011a52059c4bd8229182601f43e7405f80860a1c00e8ceb0a2e009426d852d07a20f3c4b080598086153400885f106b5012628b84db0f7e017c22e8058804b010c143801d0b86258200ec02500860a1c00e8612804b00dc034852b1681007602182870b8601a44888025009201ac00e40498b86136c25b85130a4e02541e78578803b170c0348287003a0124101401d8086170c26d852d06ae0a1c0348025122200742af8d1d0093168c024406b896215140348d73025a01ac25a803718aa07b4090406b811e096a034c4db0396145c296834f06920d5c03580690126006462a406b83962d9c049803718aa01ac07b855d006e0a1c0428087021e01ca035c1cb096214ec0688579025a01dc12e4065808619da031c0430419017e11b8d8b013a026a028c083169e0832025c22703c608a40ea805700fd00ee04e81248053010c002852501b22c8a00dcaf7049227da009c67707c6350c6a284e3014d00162f1805e800700a408d8009002200e40e680910036113c02e827d04f6351c002801300060622014c0110012017413e827b06ae319c1aa83491a8e010c135891f003e19f422885150bc617a434340118012004428e805d039a09bc077401180120174008827b04fa137c0e68043003e02f428b826f003a151428b826b03d60452008c46f084500260218009002233ac1068517012e170c02e854509b603e419c85e30a9617b422e806508de25b413f83d507e60fd41fb82cd09f6093c0d580290379004602182cd00860024008805d017204142f484d50bc603a40d882e5155e02842b2801704d6030c025803b11da0a6445d404b80ea211201dc04b058a05dc6e388b8802309ac0084035866a00d2008c04300a219dc04980af1a9200242b081cd013a2d9c64880350886046c0c481a1036219ac0da80c309aa00ec0b180e90a9e0e9c008809f0cca01b201ac4a708a200d4237857880a3002402185c306ae0d541a7826b16d62444012805116c603742f18d8a80a32dac02485450342096a004c05100ba010c00483bd08de04040318485036201ac675835518ce00dc68e8b85190a113c620406b80c6014402e800908de025c0328b8507ee028c0d5406380120144024806300cb025c02e846f077a010c1aa834511f60194228406380a2012402e800908de2e141f8806300cb1704159856300d5018e004805100ba11bc5c283f10092) (q (ReplayFast.packedGroup 4 0x314083811f09b2001c01480ad112201e44234007800e002c19f82490039001e01182130025000600680d50bc603940018005001e00d40088cb10aca138c14381d716ea006400085ad003605d400a8007049e04342a7802e802b007c0728cb1001a022c061806f00290066007800509c6075c0728003006a009459e862e800f03940028009006a000c008800d01aa003c2718b75025232c42f180170202017412e8103000e002c19e8032801f039401c800480130014004800d01ca000c080800f0212035c2a9400f801a03940018101020a071c0258d4680130394001800501663512002c0e500060014004800f1955005609188148013000c00285a5010200340458063019e1a1401080d4800b000c006801500ca018c0498bd7000a002400c80aa800b001400ac01501a9003601680d5001202ac058800d00c600dc018402d81ca000c65d803b005a138c072827d16ea0a1c08084ed037900b60728003005a00d4012402d81ca00ec01e8003020214740e3802d07b610445c2812d1a0a06f41fb80ca805b039401f8003196200b201fc003020232ec0de403d807a00d4062403b81ca00e60598002806b09ac0014033808607fa018c043010500be02182168057010c24b40278086180a012c04317bd008e02189f2803b010c577401b8086) (ReplayFast.packedGroup 1 0xe5000600040028009006a00ac012800d075e0d6c059851c800303940028009006a32c4001800d00ba003c28e8cbb01aa178c00b80270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20170 : (runProg 6 (evenMask 217) (s20170,get4 s20170 0) p20170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h96 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u96 (R u91 (R u90 Z1440 90) 91) 96)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20170 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4928,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R Z7021 u64 64),Z998,Z998⟩,(R u107 Z2238 107),Z3353⟩,⟨⟨Z189,Z5385,Z189,Z189⟩,⟨(R u90 Z1350 90),(R (R Z7382 u16 16) u64 64),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u109 (R u107 Z2419 107) 109),Z3683⟩,⟨⟨Z383,Z6182,Z383,Z383⟩,⟨(R u107 Z1815 107),(R (R Z7677 u64 64) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2651 u56 56),Z4042⟩,⟨⟨(R u109 Z659 109),(R (R Z6847 u64 64) u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2049,(R u107 (R u91 Z3041 91) 107),Z4652⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R Z7181 u16 16),Z1031,Z1031⟩,(R u107 Z2272 107),Z3454⟩,⟨⟨Z247,Z5724,Z247,Z247⟩,⟨Z1466,(R Z7428 u88 88),Z1466,Z1466⟩,(R u49 Z2496 49),Z3759⟩,⟨⟨(R u14 Z460 14),Z6422,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1876,(R Z7791 u30 30),Z1876,Z1876⟩,Z2734,Z4120⟩,⟨⟨Z752,(R Z6916 u64 64),Z752,Z752⟩,(R u120 Z2083 120),(R u109 Z3137 109),Z4731⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1102 22),(R (R Z7299 u16 16) u95 95),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u109 Z2316 109),Z3503⟩,⟨⟨Z304,Z5802,Z304,Z304⟩,⟨(R u90 Z1552 90),(R Z7535 u30 30),(R u90 Z1552 90),(R u90 Z1552 90)⟩,Z2522,Z3858⟩,⟨⟨(R u107 Z542 107),(R Z6669 u64 64),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1965,(R u120 (R u87 Z2823 87) 120),Z4272⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6940,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u107 Z2140 107) 109),Z3186,Z4779⟩⟩,⟨⟨⟨Z164,Z5290,Z164,Z164⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R Z7332 u16 16) u88 88),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,(R u45 (R u14 Z2336 14) 45),Z3609⟩,⟨⟨Z353,Z5845,Z353,Z353⟩,⟨Z1742,(R (R (R Z7644 u88 88) u92 92) u95 95),Z1742,Z1742⟩,(R u113 Z2556 113),Z3881⟩,⟨⟨(R Z590 u16 16),(R Z6781 u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1994,(R u113 Z2928 113),Z4536⟩,⟨⟨(R u87 Z968 87),(R Z6978 u88 88),(R u87 Z968 87),(R u87 Z968 87)⟩,(R u43 Z2216 43),(R u120 Z3298 120),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4932,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z7036 u64 64),Z1002,Z1002⟩,(R u43 Z2243 43),Z3393⟩,⟨⟨Z193,Z5395,Z193,Z193⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z7392 u16 16),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,(R Z2456 u64 64),Z3710⟩,⟨⟨Z394,(R (R Z6289 u16 16) u64 64),Z394,Z394⟩,⟨Z1841,(R (R Z7735 u30 30) u92 92),Z1841,Z1841⟩,Z2670,Z4055⟩,⟨⟨(R Z665 u78 78),(R Z6852 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,Z2054,(R u60 Z3056 60),Z4674⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5028,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z7218 u30 30),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u45 Z2299 45),Z3460⟩,⟨⟨(R u22 Z263 22),Z5730,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1491 u30 30),(R (R Z7444 u30 30) u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2508 113),Z3764⟩,⟨⟨(R u90 Z488 90),Z6442,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1886,(R Z7808 u95 95),Z1886,Z1886⟩,(R u120 Z2772 120),Z4212⟩,⟨⟨(R Z775 u95 95),(R (R Z6920 u16 16) u88 88),(R Z775 u95 95),(R Z775 u95 95)⟩,Z2088,(R u109 Z3145 109),Z4742⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5259,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1111 22),(R Z7307 u16 16),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u109 Z2324 109),Z3533⟩,⟨⟨(R Z323 u23 23),Z5810,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R Z7574 u88 88),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,(R u49 Z2527 49),Z3862⟩,⟨⟨(R u107 Z551 107),(R Z6722 u30 30),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1979,(R u120 Z2874 120),Z4308⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6950 u30 30),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2176,Z3208,Z4790⟩⟩,⟨⟨⟨Z174,Z5301,Z174,Z174⟩,⟨(R Z1279 u26 26),(R (R Z7336 u16 16) u88 88),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2356 109),Z3632⟩,⟨⟨Z360,Z5856,Z360,Z360⟩,⟨Z1768,(R (R Z7649 u88 88) u92 92),Z1768,Z1768⟩,(R u49 Z2576 49),Z3974⟩,⟨⟨Z609,(R Z6792 u64 64),Z609,Z609⟩,Z2008,(R u60 Z2957 60),Z4592⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z6992 u30 30) u92 92),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,(R u43 Z2223 43),(R u120 (R u96 Z3305 96) 120),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4943,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R Z7112 u88 88),Z1006,Z1006⟩,(R u43 Z2247 43),Z3417⟩,⟨⟨(R u65 Z225 65),Z5410,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z7411 u88 88),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,(R (R Z2460 u16 16) u64 64),Z3716⟩,⟨⟨(R Z404 u88 88),(R Z6316 u30 30),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1856,(R (R Z7772 u30 30) u95 95),Z1856,Z1856⟩,(R u113 Z2708 113),Z4079⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z6870,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z2062,(R (R u60 Z3075 60) u64 64),Z4691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5035,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1083 87),(R Z7277 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u45 Z2307 45),Z3465⟩,⟨⟨Z286,Z5737,Z286,Z286⟩,⟨Z1509,(R Z7454 u30 30),Z1509,Z1509⟩,(R u113 Z2512 113),Z3773⟩,⟨⟨Z500,(R Z6545 u92 92),Z500,Z500⟩,(R u45 Z1892 45),Z2801,Z4229⟩,⟨⟨(R u96 Z811 96),(R Z6927 u16 16),(R u96 Z811 96),(R u96 Z811 96)⟩,(R u120 Z2092 120),Z3153,Z4746⟩⟩,⟨⟨⟨Z139,Z5263,Z139,Z139⟩,⟨(R u87 Z1187 87),(R (R Z7320 u16 16) u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 Z2328 109),Z3559⟩,⟨⟨(R u87 Z332 87),Z5826,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u96 (R (R Z1675 u88 88) u95 95) 96),(R Z7599 u30 30),(R u96 (R (R Z1675 u88 88) u95 95) 96),(R u96 (R (R Z1675 u88 88) u95 95) 96)⟩,(R u49 Z2532 49),Z3873⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z6747 u64 64),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1986,(R u120 (R Z2888 u88 88) 120),Z4523⟩,⟨⟨(R Z907 u26 26),(R Z6963 u95 95),(R Z907 u26 26),(R Z907 u26 26)⟩,Z2201,(R Z3234 u64 64),Z4797⟩⟩,⟨⟨⟨Z180,Z5312,Z180,Z180⟩,⟨(R u90 Z1286 90),(R (R Z7340 u16 16) u88 88),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2361 109),Z3639⟩,⟨⟨Z369,Z6006,Z369,Z369⟩,⟨Z1772,(R (R Z7654 u30 30) u88 88),Z1772,Z1772⟩,(R u113 Z2603 113),Z4006⟩,⟨⟨(R Z616 u92 92),(R (R Z6819 u88 88) u92 92),(R Z616 u92 92),(R Z616 u92 92)⟩,Z2018,(R u90 Z2982 90),Z4616⟩,⟨⟨Z990,(R Z7003 u30 30),Z990,Z990⟩,(R u107 Z2227 107),Z3321,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5004,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,Z7161,Z1013,Z1013⟩,(R u43 Z2251 43),Z3436⟩,⟨⟨(R u65 Z232 65),Z5718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u91 Z1410 91) u92 92),(R Z7422 u64 64),(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,Z2483,Z3737⟩,⟨⟨(R u65 Z440 65),Z6406,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1862,(R Z7782 u30 30),Z1862,Z1862⟩,(R u113 Z2720 113),Z4096⟩,⟨⟨(R Z746 u16 16),(R Z6889 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2077,(R u45 Z3108 45),Z4706⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5045,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1096 22),(R Z7294 u16 16),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u45 Z2311 45),Z3495⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5745,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1515 u95 95),(R (R Z7460 u30 30) u64 64),(R Z1515 u95 95),(R Z1515 u95 95)⟩,(R u113 Z2516 113),Z3823⟩,⟨⟨Z512,(R Z6588 u30 30),Z512,Z512⟩,Z1943,(R u120 Z2818 120),Z4236⟩,⟨⟨(R u96 Z822 96),Z6933,(R u96 Z822 96),(R u96 Z822 96)⟩,Z2097,(R (R Z3181 u30 30) u64 64),Z4773⟩⟩,⟨⟨⟨Z159,Z5280,Z159,Z159⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z7325 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u45 Z2332 45),Z3585⟩,⟨⟨(R u87 Z340 87),Z5837,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7604 u30 30) u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z3877⟩,⟨⟨Z579,(R (R Z6767 u16 16) u88 88),Z579,Z579⟩,Z1990,(R u120 (R Z2892 u88 88) 120),Z4530⟩,⟨⟨Z936,(R (R Z6973 u30 30) u88 88),Z936,Z936⟩,Z2205,(R Z3261 u95 95),Z4852⟩⟩,⟨⟨⟨Z184,Z5367,Z184,Z184⟩,⟨(R u90 Z1340 90),(R (R Z7358 u16 16) u92 92),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3671⟩,⟨⟨(R Z377 u16 16),(R Z6066 u30 30),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1780,(R (R (R Z7659 u30 30) u64 64) u88 88),Z1780,Z1780⟩,(R u113 Z2617 113),Z4020⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z6828 u64 64) u88 88),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,Z2044,(R Z2993 u124 124),Z4630⟩,⟨⟨Z994,(R (R Z7008 u30 30) u64 64),Z994,Z994⟩,(R u107 Z2233 107),Z3325,Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4929,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z7023,Z999,Z999⟩,(R u107 Z2239 107),Z3357⟩,⟨⟨Z190,Z5390,Z190,Z190⟩,⟨(R u90 Z1351 90),(R (R Z7387 u16 16) u64 64),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u109 (R u107 Z2420 107) 109),Z3684⟩,⟨⟨Z388,(R Z6198 u30 30),Z388,Z388⟩,⟨(R u107 Z1819 107),(R (R Z7681 u64 64) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2661 120),Z4044⟩,⟨⟨(R u109 Z660 109),(R Z6849 u30 30),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2050,(R u107 Z3042 107),Z4656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5011,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z7184 u16 16),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u107 Z2273 107),Z3455⟩,⟨⟨(R u14 Z249 14),Z5725,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1477,(R Z7429 u88 88),Z1477,Z1477⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨(R u14 Z470 14),Z6426,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1879,(R Z7792 u30 30),Z1879,Z1879⟩,(R u22 Z2743 22),Z4192⟩,⟨⟨Z772,(R Z6917 u16 16),Z772,Z772⟩,(R u120 Z2085 120),(R u109 Z3139 109),Z4732⟩⟩,⟨⟨⟨Z87,Z5202,Z87,Z87⟩,⟨(R u22 Z1105 22),(R Z7300 u16 16),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u109 Z2317 109),Z3506⟩,⟨⟨Z309,Z5805,Z309,Z309⟩,⟨(R u96 (R u90 Z1558 90) 96),(R (R Z7568 u88 88) u92 92),(R u96 (R u90 Z1558 90) 96),(R u96 (R u90 Z1558 90) 96)⟩,(R u49 Z2523 49),Z3859⟩,⟨⟨(R u107 Z545 107),Z6713,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1967,(R u87 Z2833 87),Z4284⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u107 Z2141 107) 109),Z3195,Z4782⟩⟩,⟨⟨⟨Z165,Z5292,Z165,Z165⟩,⟨Z1254,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1254,Z1254⟩,(R u45 Z2337 45),Z3612⟩,⟨⟨Z354,Z5846,Z354,Z354⟩,⟨Z1754,(R (R Z7646 u88 88) u92 92),Z1754,Z1754⟩,(R u113 Z2557 113),Z3882⟩,⟨⟨(R Z591 u16 16),(R Z6784 u30 30),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1995,(R u113 Z2937 113),Z4548⟩,⟨⟨(R u87 Z969 87),(R Z6980 u88 88),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u43 Z2218 43),(R u120 (R u96 Z3299 96) 120),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4935,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z7062 u16 16),Z1003,Z1003⟩,(R u43 Z2244 43),Z3395⟩,⟨⟨(R u1 Z195 1),Z5403,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z7397 u16 16) u64 64),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,(R Z2457 u16 16),Z3712⟩,⟨⟨(R Z400 u88 88),(R (R Z6292 u16 16) u64 64),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1849,(R (R Z7736 u30 30) u92 92),Z1849,Z1849⟩,(R u120 Z2673 120),Z4056⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z6857 u95 95),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,Z2056,(R u60 Z3061 60),Z4676⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5030,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z7229 u30 30) u88 88),Z1042,Z1042⟩,(R u45 Z2300 45),Z3462⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z5731,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z1497,(R Z7448 u92 92),Z1497,Z1497⟩,(R u113 Z2509 113),Z3765⟩,⟨⟨Z489,(R (R Z6458 u30 30) u88 88),Z489,Z489⟩,⟨Z1888,Z7821,Z1888,Z1888⟩,(R u120 Z2774 120),Z4220⟩,⟨⟨(R Z776 u95 95),(R (R Z6923 u16 16) u30 30),(R Z776 u95 95),(R Z776 u95 95)⟩,(R u120 Z2089 120),(R u109 Z3147 109),Z4743⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5260,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1114 22),(R (R Z7308 u16 16) u88 88),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u109 Z2325 109),Z3545⟩,⟨⟨Z328,Z5816,Z328,Z328⟩,⟨(R u96 Z1667 96),(R (R Z7577 u64 64) u88 88),(R u96 Z1667 96),(R u96 Z1667 96)⟩,(R u49 Z2528 49),Z3863⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z6725,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z1982,(R u120 Z2877 120),Z4312⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6959 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2177,Z3209,Z4791⟩⟩,⟨⟨⟨Z175,Z5302,Z175,Z175⟩,⟨(R u91 (R u90 Z1281 90) 91),(R (R Z7337 u16 16) u88 88),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,(R u109 Z2357 109),Z3633⟩,⟨⟨Z363,Z5862,Z363,Z363⟩,⟨Z1769,(R (R (R Z7651 u64 64) u88 88) u92 92),Z1769,Z1769⟩,(R u49 Z2579 49),Z3976⟩,⟨⟨(R Z612 u92 92),(R Z6794 u88 88),(R Z612 u92 92),(R Z612 u92 92)⟩,Z2012,(R u60 Z2958 60),Z4596⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z6997 u92 92),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,(R u43 Z2224 43),(R u96 Z3306 96),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4946,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R (R Z7128 u30 30) u92 92),Z1007,Z1007⟩,(R u60 (R u43 Z2248 43) 60),Z3418⟩,⟨⟨(R u65 Z226 65),Z5411,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u91 Z1407 91) u92 92) u95 95),(R Z7414 u30 30),(R (R (R u91 Z1407 91) u92 92) u95 95),(R (R (R u91 Z1407 91) u92 92) u95 95)⟩,Z2479,Z3719⟩,⟨⟨(R Z405 u88 88),Z6350,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1858,(R Z7776 u30 30),Z1858,Z1858⟩,(R u113 Z2712 113),Z4080⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z6872,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,Z2064,(R (R u60 Z3077 60) u64 64),Z4692⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5040,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1084 87),(R Z7282 u64 64),(R u87 Z1084 87),(R u87 Z1084 87)⟩,(R u45 Z2308 45),Z3467⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5738,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1510,(R Z7456 u30 30),Z1510,Z1510⟩,(R u113 Z2513 113),Z3774⟩,⟨⟨(R u90 Z501 90),(R Z6573 u30 30),(R u90 Z501 90),(R u90 Z501 90)⟩,(R u109 Z1918 109),Z2804,Z4231⟩,⟨⟨Z812,(R Z6928 u16 16),Z812,Z812⟩,Z2093,Z3158,Z4749⟩⟩,⟨⟨⟨Z141,Z5266,Z141,Z141⟩,⟨(R u87 Z1190 87),(R Z7321 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2329,Z3560⟩,⟨⟨(R u87 Z334 87),Z5827,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u96 (R (R (R Z1676 u88 88) u92 92) u95 95) 96),(R Z7600 u30 30),(R u96 (R (R (R Z1676 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1676 u88 88) u92 92) u95 95) 96)⟩,(R u113 Z2549 113),Z3874⟩,⟨⟨Z565,Z6758,Z565,Z565⟩,Z1987,(R u120 (R Z2889 u88 88) 120),Z4524⟩,⟨⟨(R u90 Z923 90),Z6967,(R u90 Z923 90),(R u90 Z923 90)⟩,Z2202,Z3237,Z4798⟩⟩,⟨⟨⟨Z181,Z5364,Z181,Z181⟩,⟨(R u90 Z1287 90),(R (R Z7341 u16 16) u88 88),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2363 109),Z3653⟩,⟨⟨Z372,Z6008,Z372,Z372⟩,⟨Z1774,(R (R Z7655 u30 30) u88 88),Z1774,Z1774⟩,(R u113 Z2605 113),Z4007⟩,⟨⟨(R Z617 u92 92),(R (R Z6820 u30 30) u88 88),(R Z617 u92 92),(R Z617 u92 92)⟩,Z2020,(R u90 Z2990 90),Z4624⟩,⟨⟨Z991,(R Z7004 u30 30),Z991,Z991⟩,(R u107 Z2228 107),Z3322,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5005,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z7162 u64 64),Z1018,Z1018⟩,(R u60 (R u43 Z2252 43) 60),Z3437⟩,⟨⟨(R u65 Z237 65),Z5719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u95 95),(R (R Z7424 u88 88) u92 92),(R (R (R u91 Z1411 91) u92 92) u95 95),(R (R (R u91 Z1411 91) u92 92) u95 95)⟩,Z2484,Z3741⟩,⟨⟨(R u65 Z449 65),(R Z6410 u92 92),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1863,(R Z7783 u30 30),Z1863,Z1863⟩,(R u113 Z2725 113),Z4100⟩,⟨⟨(R Z747 u16 16),Z6895,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u120 Z2078 120),(R u45 Z3115 45),Z4708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5046,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1098 22),(R (R Z7295 u16 16) u88 88),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u45 Z2312 45),Z3498⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5746,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1516 u95 95),(R Z7464 u95 95),(R Z1516 u95 95),(R Z1516 u95 95)⟩,(R u113 Z2518 113),Z3830⟩,⟨⟨(R u43 Z516 43),(R Z6594 u30 30),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1955,(R u120 (R u87 Z2820 87) 120),Z4246⟩,⟨⟨(R u96 Z823 96),(R Z6934 u88 88),(R u96 Z823 96),(R u96 Z823 96)⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3182 u30 30) u64 64),Z4776⟩⟩,⟨⟨⟨Z160,Z5283,Z160,Z160⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R Z7327 u16 16),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,(R u45 (R u14 Z2333 14) 45),Z3589⟩,⟨⟨(R u87 Z343 87),Z5838,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7607 u95 95),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),Z3878⟩,⟨⟨(R Z586 u16 16),(R Z6775 u16 16),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1991,(R u49 Z2902 49),Z4531⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z6974 u88 88) u95 95),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,Z2206,(R Z3262 u95 95),Z4853⟩⟩,⟨⟨⟨Z185,Z5368,Z185,Z185⟩,⟨(R u90 Z1341 90),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3672⟩,⟨⟨(R Z379 u16 16),(R Z6068 u30 30),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1781,(R (R Z7662 u88 88) u95 95),Z1781,Z1781⟩,Z2626,Z4026⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6833,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z2046,Z2999,Z4632⟩,⟨⟨Z995,(R Z7012 u95 95),Z995,Z995⟩,(R u107 Z2234 107),Z3326,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4930,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R Z7030 u64 64),Z1000,Z1000⟩,(R u107 Z2240 107),Z3382⟩,⟨⟨Z191,Z5391,Z191,Z191⟩,⟨(R u90 Z1352 90),(R Z7388 u16 16),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u109 (R u107 Z2421 107) 109),Z3688⟩,⟨⟨Z390,(R Z6242 u16 16),Z390,Z390⟩,⟨Z1833,(R (R Z7684 u64 64) u88 88),Z1833,Z1833⟩,(R u120 Z2666 120),Z4048⟩,⟨⟨(R u109 Z663 109),(R Z6850 u30 30),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2051,(R u107 (R u91 Z3044 91) 107),Z4668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5024,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z7187 u16 16) u64 64),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u107 Z2275 107),Z3456⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z5726,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R Z1489 u30 30),(R Z7430 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨(R u14 Z472 14),Z6430,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1884,(R (R Z7793 u30 30) u64 64),Z1884,Z1884⟩,(R u22 Z2754 22),Z4209⟩,⟨⟨(R Z773 u95 95),(R Z6918 u16 16),(R Z773 u95 95),(R Z773 u95 95)⟩,Z2086,(R u109 Z3141 109),Z4734⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5203,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1107 22),(R Z7302 u16 16),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u109 Z2320 109),Z3512⟩,⟨⟨Z315,Z5806,Z315,Z315⟩,⟨Z1588,(R (R Z7569 u30 30) u88 88),Z1588,Z1588⟩,(R u49 Z2525 49),Z3860⟩,⟨⟨(R u107 Z547 107),(R Z6715 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1975,(R u120 Z2868 120),Z4288⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6944,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2155,Z3202,Z4783⟩⟩,⟨⟨⟨Z172,Z5296,Z172,Z172⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R (R Z7334 u16 16) u30 30) u88 88),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u45 (R u14 Z2338 14) 45),Z3613⟩,⟨⟨Z357,Z5852,Z357,Z357⟩,⟨Z1755,(R (R Z7647 u88 88) u92 92),Z1755,Z1755⟩,(R u113 Z2558 113),Z3884⟩,⟨⟨Z596,Z6787,Z596,Z596⟩,Z1999,Z2946,Z4550⟩,⟨⟨(R u91 Z970 91),(R (R Z6981 u64 64) u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u43 Z2219 43),(R u96 Z3300 96),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4936,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z7067 u16 16) u64 64),Z1004,Z1004⟩,(R u60 (R u43 Z2245 43) 60),Z3399⟩,⟨⟨(R u1 Z206 1),Z5406,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z7399 u88 88),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,(R (R Z2458 u16 16) u64 64),Z3713⟩,⟨⟨(R Z402 u88 88),Z6298,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1850,(R (R Z7737 u30 30) u92 92),Z1850,Z1850⟩,(R Z2678 u124 124),Z4077⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6863,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z2058,(R u60 Z3067 60),Z4688⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5031,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u23 23),(R Z7261 u30 30),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u45 Z2301 45),Z3463⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z5732,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1500,(R (R Z7452 u64 64) u92 92),Z1500,Z1500⟩,(R u113 Z2510 113),Z3767⟩,⟨⟨(R u90 Z495 90),(R (R Z6460 u30 30) u88 88),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1889,(R Z7822 u64 64),Z1889,Z1889⟩,(R Z2785 u86 86),Z4224⟩,⟨⟨(R u96 Z809 96),(R Z6925 u16 16),(R u96 Z809 96),(R u96 Z809 96)⟩,Z2090,(R u109 Z3150 109),Z4744⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5261,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z7310 u16 16) u92 92),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,(R u109 Z2326 109),Z3547⟩,⟨⟨(R u87 Z329 87),Z5817,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u96 (R (R (R Z1672 u88 88) u92 92) u95 95) 96),(R (R Z7588 u30 30) u92 92),(R u96 (R (R (R Z1672 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1672 u88 88) u92 92) u95 95) 96)⟩,(R u49 Z2530 49),Z3866⟩,⟨⟨(R u107 Z556 107),(R Z6730 u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1983,(R u120 Z2880 120),Z4520⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6961 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2178,Z3211,Z4793⟩⟩,⟨⟨⟨Z178,Z5305,Z178,Z178⟩,⟨(R u91 (R u90 Z1283 90) 91),(R (R Z7338 u16 16) u88 88),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,(R u109 Z2358 109),Z3635⟩,⟨⟨Z365,Z5868,Z365,Z365⟩,⟨Z1770,(R (R (R Z7652 u30 30) u88 88) u95 95),Z1770,Z1770⟩,(R u49 Z2588 49),Z3984⟩,⟨⟨(R Z614 u92 92),Z6801,(R Z614 u92 92),(R Z614 u92 92)⟩,Z2015,(R Z2971 u26 26),Z4600⟩,⟨⟨(R u87 Z981 87),(R (R Z7000 u64 64) u92 92),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u43 Z2225 43),(R u120 (R u96 Z3310 96) 120),Z4882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R Z7141 u30 30),Z1008,Z1008⟩,(R u43 Z2249 43),Z3433⟩,⟨⟨(R u65 Z227 65),Z5417,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u95 95),(R Z7415 u95 95),(R (R (R u91 Z1408 91) u92 92) u95 95),(R (R (R u91 Z1408 91) u92 92) u95 95)⟩,Z2480,Z3733⟩,⟨⟨(R u1 Z414 1),(R Z6401 u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1859,(R Z7777 u30 30),Z1859,Z1859⟩,(R u113 Z2713 113),Z4088⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z6873 u64 64),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z2067,(R (R u60 Z3078 60) u64 64),Z4702⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5041,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z7292 u64 64),Z1088,Z1088⟩,(R u45 Z2309 45),Z3488⟩,⟨⟨(R Z295 u78 78),Z5741,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1513 u95 95),(R Z7457 u30 30),(R Z1513 u95 95),(R Z1513 u95 95)⟩,(R u113 Z2514 113),Z3793⟩,⟨⟨(R u90 Z505 90),(R Z6574 u30 30),(R u90 Z505 90),(R u90 Z505 90)⟩,(R u109 Z1924 109),(R u120 Z2815 120),Z4232⟩,⟨⟨(R u96 Z813 96),(R Z6930 u16 16),(R u96 Z813 96),(R u96 Z813 96)⟩,(R u120 Z2094 120),(R Z3179 u64 64),Z4750⟩⟩,⟨⟨⟨Z157,Z5267,Z157,Z157⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R Z7322 u16 16) u92 92),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,(R u45 Z2330 45),Z3561⟩,⟨⟨Z335,Z5830,Z335,Z335⟩,⟨(R u96 (R (R Z1677 u88 88) u92 92) 96),(R Z7601 u30 30),(R u96 (R (R Z1677 u88 88) u92 92) 96),(R u96 (R (R Z1677 u88 88) u92 92) 96)⟩,(R u113 Z2550 113),Z3875⟩,⟨⟨Z568,(R Z6764 u16 16),Z568,Z568⟩,Z1988,(R u120 (R Z2890 u88 88) 120),Z4528⟩,⟨⟨(R u90 Z924 90),(R Z6970 u64 64),(R u90 Z924 90),(R u90 Z924 90)⟩,Z2203,Z3258,Z4850⟩⟩,⟨⟨⟨Z182,Z5365,Z182,Z182⟩,⟨(R u90 Z1338 90),(R (R (R Z7354 u16 16) u92 92) u95 95),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R Z2381 u78 78),Z3654⟩,⟨⟨(R Z374 u16 16),(R Z6037 u16 16),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1775,(R (R Z7656 u30 30) u88 88),Z1775,Z1775⟩,(R u113 Z2614 113),Z4008⟩,⟨⟨Z618,(R Z6823 u88 88),Z618,Z618⟩,Z2021,(R u90 Z2991 90),Z4626⟩,⟨⟨Z992,(R Z7005 u30 30),Z992,Z992⟩,(R u107 Z2229 107),Z3323,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,(R Z7175 u16 16),Z1019,Z1019⟩,(R u107 Z2269 107),Z3451⟩,⟨⟨(R u65 Z239 65),Z5720,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u60 Z1433 60),(R (R Z7425 u30 30) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2485,Z3756⟩,⟨⟨Z455,(R Z6414 u30 30),Z455,Z455⟩,⟨Z1867,(R (R Z7786 u30 30) u64 64),Z1867,Z1867⟩,(R u113 Z2726 113),Z4104⟩,⟨⟨(R Z748 u16 16),(R Z6901 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2079,(R u45 Z3121 45),Z4729⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5049,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1099 22),(R (R Z7297 u16 16) u92 92),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u109 Z2313 109),Z3500⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z5752,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u96 (R u90 Z1546 90) 96),(R Z7485 u64 64),(R u96 (R u90 Z1546 90) 96),(R u96 (R u90 Z1546 90) 96)⟩,(R u113 Z2519 113),Z3848⟩,⟨⟨(R u43 Z519 43),Z6629,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1959,(R u120 Z2821 120),Z4248⟩,⟨⟨(R Z825 u78 78),(R Z6937 u30 30),(R Z825 u78 78),(R Z825 u78 78)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3183 u30 30),Z4777⟩⟩,⟨⟨⟨Z161,Z5286,Z161,Z161⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R Z7328 u16 16),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,(R u45 Z2334 45),Z3591⟩,⟨⟨(R u87 Z346 87),Z5841,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7608 u95 95),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),Z3879⟩,⟨⟨(R Z587 u16 16),(R (R Z6778 u16 16) u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1992,(R u113 Z2921 113),Z4532⟩,⟨⟨(R Z960 u27 27),(R Z6976 u88 88),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u43 Z2213 43),(R Z3263 u95 95),Z4854⟩⟩,⟨⟨⟨Z186,Z5371,Z186,Z186⟩,⟨(R u90 Z1342 90),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3675⟩,⟨⟨Z380,(R Z6097 u64 64),Z380,Z380⟩,⟨Z1782,(R (R Z7663 u88 88) u95 95),Z1782,Z1782⟩,Z2628,Z4028⟩,⟨⟨(R u45 Z634 45),(R (R Z6839 u30 30) u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2047,(R u60 (R u43 Z3005 43) 60),Z4644⟩,⟨⟨Z996,(R (R Z7015 u64 64) u95 95),Z996,Z996⟩,(R u107 Z2236 107),Z3328,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4931,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R Z7033 u64 64),Z1001,Z1001⟩,(R u107 Z2241 107),Z3392⟩,⟨⟨Z192,Z5392,Z192,Z192⟩,⟨(R u90 Z1353 90),(R Z7389 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,Z2435,Z3708⟩,⟨⟨Z392,(R Z6265 u16 16),Z392,Z392⟩,⟨Z1837,(R (R Z7687 u64 64) u88 88),Z1837,Z1837⟩,(R u120 Z2667 120),Z4053⟩,⟨⟨(R u109 Z664 109),(R Z6851 u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2053,(R u107 (R u91 Z3045 91) 107),Z4672⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5027,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z7193 u30 30),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u107 Z2277 107),Z3458⟩,⟨⟨(R u14 Z262 14),Z5727,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1490 u30 30),(R (R Z7433 u64 64) u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R Z483 u26 26),Z6434,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1885,(R (R Z7796 u30 30) u64 64),Z1885,Z1885⟩,(R u120 Z2763 120),Z4211⟩,⟨⟨(R Z774 u95 95),(R Z6919 u16 16),(R Z774 u95 95),(R Z774 u95 95)⟩,(R u120 Z2087 120),(R u109 Z3143 109),Z4740⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5206,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1108 22),(R Z7303 u16 16),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u109 Z2321 109),Z3519⟩,⟨⟨Z318,Z5809,Z318,Z318⟩,⟨(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R Z7570 u88 88) u95 95),(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R (R Z1593 u23 23) u27 27) u32 32)⟩,(R u49 Z2526 49),Z3861⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z6719 u88 88),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1976,(R u120 Z2871 120),Z4296⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6945 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2175,Z3207,Z4788⟩⟩,⟨⟨⟨Z173,Z5298,Z173,Z173⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R (R Z7335 u16 16) u88 88) u95 95),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u45 (R u14 Z2339 14) 45),Z3620⟩,⟨⟨Z359,Z5855,Z359,Z359⟩,⟨Z1756,(R (R Z7648 u88 88) u92 92),Z1756,Z1756⟩,Z2574,Z3885⟩,⟨⟨Z602,Z6788,Z602,Z602⟩,Z2006,(R u60 Z2947 60),Z4552⟩,⟨⟨(R u91 Z971 91),(R Z6991 u64 64),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u43 Z2222 43),(R u120 Z3304 120),Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4941,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z7108 u88 88) u92 92),Z1005,Z1005⟩,(R u43 Z2246 43),Z3412⟩,⟨⟨(R u65 Z221 65),Z5407,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1357 90) u92 92),Z7406,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R (R Z2459 u16 16) u64 64),Z3715⟩,⟨⟨(R Z403 u88 88),(R Z6314 u30 30),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1853,(R (R Z7738 u30 30) u92 92),Z1853,Z1853⟩,(R u49 Z2682 49),Z4078⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z6869,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z2060,(R (R u60 Z3073 60) u64 64),Z4689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5034,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1082 87),Z7272,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u45 Z2306 45),Z3464⟩,⟨⟨Z277,Z5736,Z277,Z277⟩,⟨Z1501,(R (R Z7453 u30 30) u95 95),Z1501,Z1501⟩,(R u113 Z2511 113),Z3769⟩,⟨⟨(R u90 Z499 90),(R (R Z6533 u30 30) u92 92),(R u90 Z499 90),(R u90 Z499 90)⟩,Z1890,Z2787,Z4228⟩,⟨⟨Z810,(R Z6926 u16 16),Z810,Z810⟩,(R u120 Z2091 120),(R u109 Z3151 109),Z4745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5262,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1186 87),(R Z7316 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 Z2327 109),Z3553⟩,⟨⟨Z331,Z5823,Z331,Z331⟩,⟨(R u96 (R (R (R Z1673 u88 88) u92 92) u95 95) 96),(R Z7598 u30 30),(R u96 (R (R (R Z1673 u88 88) u92 92) u95 95) 96),(R u96 (R (R (R Z1673 u88 88) u92 92) u95 95) 96)⟩,(R u49 Z2531 49),Z3868⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z6736 u88 88),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1985,(R u120 Z2883 120),Z4521⟩,⟨⟨Z883,(R Z6962 u30 30),Z883,Z883⟩,Z2200,(R Z3232 u64 64),Z4794⟩⟩,⟨⟨⟨Z179,Z5306,Z179,Z179⟩,⟨(R u91 (R u90 Z1284 90) 91),(R (R Z7339 u16 16) u88 88),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,(R u109 Z2360 109),Z3637⟩,⟨⟨Z366,Z5978,Z366,Z366⟩,⟨Z1771,(R (R Z7653 u30 30) u88 88),Z1771,Z1771⟩,(R u113 Z2602 113),Z4005⟩,⟨⟨(R Z615 u92 92),Z6812,(R Z615 u92 92),(R Z615 u92 92)⟩,Z2017,(R u90 Z2979 90),Z4604⟩,⟨⟨Z989,(R Z7002 u30 30),Z989,Z989⟩,(R u107 Z2226 107),Z3318,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5003,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R (R Z7144 u30 30) u64 64),Z1009,Z1009⟩,(R u60 (R u43 Z2250 43) 60),Z3434⟩,⟨⟨(R u65 Z231 65),Z5717,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u95 95),Z7419,(R (R (R u91 Z1409 91) u92 92) u95 95),(R (R (R u91 Z1409 91) u92 92) u95 95)⟩,Z2482,Z3735⟩,⟨⟨(R u65 Z437 65),(R Z6402 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1861,(R Z7778 u30 30),Z1861,Z1861⟩,(R u113 Z2714 113),Z4092⟩,⟨⟨Z724,(R Z6885 u16 16),Z724,Z724⟩,Z2076,Z3105,Z4704⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1093 u86 86),(R Z7293 u16 16),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u45 Z2310 45),Z3489⟩,⟨⟨(R Z296 u86 86),Z5742,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1514 u95 95),(R Z7459 u30 30),(R Z1514 u95 95),(R Z1514 u95 95)⟩,(R u113 Z2515 113),Z3800⟩,⟨⟨(R Z507 u78 78),(R Z6586 u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u109 Z1925 109),(R u120 (R u87 Z2817 87) 120),Z4234⟩,⟨⟨(R u96 Z820 96),(R (R Z6931 u16 16) u64 64),(R u96 Z820 96),(R u96 Z820 96)⟩,(R u120 Z2095 120),(R (R Z3180 u30 30) u64 64),Z4768⟩⟩,⟨⟨⟨Z158,Z5279,Z158,Z158⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R Z7323 u16 16) u30 30),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,(R u45 Z2331 45),Z3581⟩,⟨⟨(R u87 Z336 87),Z5831,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7603 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),Z3876⟩,⟨⟨Z573,(R Z6766 u16 16),Z573,Z573⟩,Z1989,(R u120 (R Z2891 u88 88) 120),Z4529⟩,⟨⟨(R Z932 u86 86),(R (R Z6972 u88 88) u92 92),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2204,(R Z3260 u95 95),Z4851⟩⟩,⟨⟨⟨Z183,Z5366,Z183,Z183⟩,⟨(R u90 Z1339 90),(R (R Z7357 u16 16) u92 92),(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3656⟩,⟨⟨(R Z375 u16 16),Z6050,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1779,(R (R Z7658 u30 30) u88 88),Z1779,Z1779⟩,(R u113 Z2616 113),Z4016⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6824 u88 88),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z2043,(R u90 Z2992 90),Z4628⟩,⟨⟨Z993,(R Z7007 u30 30),Z993,Z993⟩,(R u107 Z2230 107),Z3324,Z4893⟩⟩⟩,⟨⟨⟨⟨Z35,Z5007,Z35,Z35⟩,⟨Z1025,(R (R Z7176 u16 16) u88 88),Z1025,Z1025⟩,(R u107 Z2270 107),Z3452⟩,⟨⟨Z244,Z5723,Z244,Z244⟩,⟨(R (R (R Z1434 u26 26) u27 27) u32 32),(R (R Z7426 u88 88) u95 95),(R (R (R Z1434 u26 26) u27 27) u32 32),(R (R (R Z1434 u26 26) u27 27) u32 32)⟩,Z2486,Z3758⟩,⟨⟨Z459,(R Z6416 u30 30),Z459,Z459⟩,⟨Z1875,(R Z7787 u30 30),Z1875,Z1875⟩,Z2731,Z4116⟩,⟨⟨(R Z749 u16 16),(R Z6908 u30 30),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u120 Z2081 120),(R u109 Z3134 109),Z4730⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5050,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1101 22),(R (R Z7298 u16 16) u30 30),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u109 Z2315 109),Z3501⟩,⟨⟨Z300,Z5790,Z300,Z300⟩,⟨(R u96 Z1549 96),(R Z7507 u88 88),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2521 113),Z3854⟩,⟨⟨(R u43 Z521 43),(R Z6649 u64 64),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1962,(R u120 (R u87 Z2822 87) 120),Z4252⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6938 u95 95),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u107 Z2139 107) 109),(R (R Z3184 u30 30) u64 64),Z4778⟩⟩,⟨⟨⟨Z162,Z5287,Z162,Z162⟩,⟨(R u22 Z1213 22),(R Z7330 u16 16),(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u45 Z2335 45),Z3608⟩,⟨⟨Z348,Z5842,Z348,Z348⟩,⟨Z1731,(R (R (R Z7643 u30 30) u88 88) u92 92),Z1731,Z1731⟩,(R u113 Z2555 113),Z3880⟩,⟨⟨(R Z588 u16 16),Z6779,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1993,(R u113 Z2924 113),Z4534⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z6977 u88 88),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R u43 Z2214 43),(R u96 Z3294 96),Z4857⟩⟩,⟨⟨⟨Z188,Z5372,Z188,Z188⟩,⟨(R u90 Z1343 90),(R Z7377 u16 16),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u109 (R u107 Z2409 107) 109),Z3680⟩,⟨⟨Z381,Z6118,Z381,Z381⟩,⟨(R u43 Z1789 43),(R (R (R Z7666 u64 64) u88 88) u95 95),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2648 60),Z4032⟩,⟨⟨(R u109 Z657 109),(R Z6842 u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2048,(R u107 Z3037 107),Z4648⟩,⟨⟨Z997,Z7017,Z997,Z997⟩,(R u107 Z2237 107),Z3351,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20170 ok20170)
