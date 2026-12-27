import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s18501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13690830876) (lf 90117) (lf 90117)) (node (lf 127554691563656) (lf 127557510332520) (lf 127554691563656) (lf 127554691563656)) (lf 6510223439) (lf 17114783935)) (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339638579237) (lf 936826793187737614) (lf 31339638579237) (lf 31339638579237)) (lf 1843417) (lf 3342697)) (node (node (lf 114908697043081) (lf 9371954894725486215220) (lf 114908697043081) (lf 114908697043081)) (node (lf 139101174472885) (lf 9002776810074652622884) (lf 139101174472885) (lf 139101174472885)) (lf 7047274535) (lf 878307492667850806)) (node (node (lf 8191210140077751713934) (lf 14161362986) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1062977062656868400) (lf 57729259970569) (lf 57729259970569)) (lf 1657385143260282928) (lf 711652306021744664))) (node (node (node (lf 7158066364012550996100) (lf 927843783054671900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 9127264264) (lf 24741897609229) (lf 24741897609229)) (lf 123709085573265) (lf 3424537)) (node (node (lf 24740957921293) (lf 9298023796645367906344) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680295) (lf 12617859114) (lf 34638307680295) (lf 34638307680295)) (lf 794701) (lf 878285499884830736)) (node (node (lf 14295670917) (lf 9372080996614564446262) (lf 14295670917) (lf 14295670917)) (node (lf 106115691405471) (lf 882808892064038948) (lf 106115691405471) (lf 106115691405471)) (lf 15638241449) (lf 1135014321366990912)) (node (node (lf 125906229469349) (lf 16376389748) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 130854501072952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443547829) (lf 7084306412609045069848))) (node (node (node (lf 1006706695) (lf 1144026463994478620) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 103363220275208) (lf 130304812884109) (lf 130304812884109)) (lf 16443416773) (lf 3162411)) (node (node (lf 918828891447050372) (lf 138550545711156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558553) (lf 134152364916786) (lf 35737953558553) (lf 35737953558553)) (lf 1892581) (lf 107212987154460)) (node (node (lf 10671546503) (lf 9298167929425630068808) (lf 10671546503) (lf 10671546503)) (node (lf 175926222979120) (lf 1044926379994841126) (lf 175926222979120) (lf 175926222979120)) (lf 7315497005) (lf 756683904920027152)) (node (node (lf 8486322021408760414342) (lf 1099000915631702052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 1062977068025610344) (lf 114912724082829) (lf 114912724082829)) (lf 2023657) (lf 8265096191712208519192))) (node (node (node (lf 40134926082057) (lf 138549069316126) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 129751768203276) (lf 1466419) (lf 1466419)) (lf 1827015) (lf 3547567)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 134153170223166) (lf 105015911276699) (lf 105015911276699)) (lf 7047258149) (lf 918841537642201128)) (node (node (lf 12550627475) (lf 1044957718224109576) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 127550328602672) (lf 117111747289221) (lf 117111747289221)) (lf 140203773452495) (lf 9297915697060171284496)) (node (node (lf 31338833158153) (lf 14161510448) (lf 31338833158153) (lf 31338833158153)) (lf 131405666967755) (lf 16980599029) (lf 864783491727163420)))) (node (node (node (node (lf 1204357) (lf 16912449564) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 1004417078864248894) (lf 102815948431499) (lf 102815948431499)) (lf 6510223437) (lf 2089185)) (node (node (lf 2885804043) (lf 123156577386536) (lf 2885804043) (lf 2885804043)) (node (lf 103915996995749) (lf 97867541135396) (lf 103915996995749) (lf 103915996995749)) (lf 1777817) (lf 3277173)) (node (node (lf 114358941237384) (lf 9297996782744185028662) (lf 114358941237384) (lf 114358941237384)) (node (lf 1135012671898681516) (lf 936838887815643172) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15638257863) (lf 1008906383028650038)) (node (node (lf 1351843) (lf 14966734898) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 855781789896474674) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846315699) (lf 819738698689249304))) (node (node (node (lf 4630814725) (lf 900825483422728220) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 130851011411976) (lf 59926672416805) (lf 59926672416805)) (lf 123709085524113) (lf 3473695)) (node (node (lf 81000834017453136398098442) (lf 109962706092076) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015642742935) (lf 458800) (lf 105015642742935) (lf 105015642742935)) (lf 1024085) (lf 878307490117713936)) (node (node (lf 116560313335940) (lf 8265096210403906191418) (lf 116560313335940) (lf 116560313335940)) (node (lf 140200551833759) (lf 1071960076413943844) (lf 140200551833759) (lf 140200551833759)) (lf 16040960235) (lf 1144027565989544014)) (node (node (lf 8412526037914533249156) (lf 950357388916310052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443753096) (lf 1098982770468175928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298262528114529304756) (lf 9297933715856727310360))) (node (node (node (lf 10134560903) (lf 1144037459110920220) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 1062952875280138248) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 729111) (lf 3244337)) (node (node (lf 87420906365067) (lf 123157516910646) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 15838576696) (lf 1531963) (lf 1531963)) (lf 1876131) (lf 112163272884252)) (node (node (lf 1253401) (lf 9371954907919625748556) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 103365501911082) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 819734300642738192)) (node (node (lf 31338833174565) (lf 122608164323366) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 8781587032269226901566) (lf 130306155323589) (lf 130306155323589)) (lf 135256306680024) (lf 10603446300))) (node (node (node (lf 110510650499207) (lf 7084369466302363254814) (lf 110510650499207) (lf 110510650499207)) (node (lf 133603213615283) (lf 103363488645132) (lf 133603213615283) (lf 133603213615283)) (lf 1630359) (lf 3342661)) (node (node (lf 26939175854089) (lf 116561923440716) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816351084699) (lf 134154378182736) (lf 102816351084699) (lf 102816351084699)) (lf 6778560549) (lf 13087719478)) (node (node (lf 1302559) (lf 116011094343692) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 104466221613104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139654017663182) (lf 109960827043856)) (node (node (lf 57728186064937) (lf 116010422566962) (lf 57728186064937) (lf 57728186064937)) (lf 131405666967695) (lf 16980549821) (lf 1008898681950502940)))) (node (node (node (node (lf 1204359) (lf 918833285130780700) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204834) (lf 1099005867393450088) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 53331750363153) (lf 1843393)) (node (node (lf 13624254603) (lf 9297969753449839362088) (lf 13624254603) (lf 13624254603)) (node (lf 16443154611) (lf 129753378816036) (lf 16443154611) (lf 16443154611)) (lf 1728715) (lf 3219847)) (node (node (lf 1466515) (lf 9371810780636921724982) (lf 1466515) (lf 1466515)) (node (lf 69823350956091) (lf 801730897383931940) (lf 69823350956091) (lf 69823350956091)) (lf 15503777959) (lf 878307492936286266)) (node (node (lf 1351717) (lf 1827004) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 855787295239290930) (lf 128106595147913) (lf 128106595147913)) (lf 16443662549) (lf 918817891967795224))) (node (node (node (lf 13221568645) (lf 1008911876090232860) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 846766899026231304) (lf 95119232770189) (lf 95119232770189)) (lf 1008921229322158224) (lf 3195173)) (node (node (lf 112711552835723) (lf 138550008840236) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220161174) (lf 13959299120) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1024029) (lf 107212584484888)) (node (node (lf 3691192343) (lf 8265042170506912530496) (lf 3691192343) (lf 3691192343)) (node (lf 1144019871287656606) (lf 9003074047650059616292) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16846282987) (lf 1135030264486920288)) (node (node (lf 10847144904496058220550) (lf 116011094540324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 882809993186279486) (lf 15772278987) (lf 15772278987)) (lf 2023655) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 8264898036627138740254) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605713) (lf 90169349013516) (lf 35737416605713) (lf 35737416605713)) (lf 1777875) (lf 3506491)) (node (node (lf 113810124972175) (lf 123157785346106) (lf 113810124972175) (lf 113810124972175)) (node (lf 105016045559979) (lf 13154877508) (lf 105016045559979) (lf 105016045559979)) (lf 1892515) (lf 138551552344092)) (node (node (lf 10330573028832560988168) (lf 14161084424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681079912863791333380) (lf 936852087995236394) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413930598604) (lf 918813493921284112)) (node (node (lf 26940786663433) (lf 122608164356138) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027697860) (lf 8781695128555888640080) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16980598971) (lf 927828389891653660))) (node (node (node (lf 84122371432581) (lf 8264979101420431556638) (lf 84122371432581) (lf 84122371432581)) (node (lf 133602945163411) (lf 1098955282677432332) (lf 133602945163411) (lf 133602945163411)) (lf 6510288969) (lf 3457359)) (node (node (lf 44531361882121) (lf 123159530176596) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150620029082) (lf 134156257230956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15638241445) (lf 13691805772)) (node (node (lf 1288063580368977934) (lf 122608164126734) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 13490512007) (lf 129754989428784) (lf 13490512007) (lf 13490512007)) (lf 7449976881) (lf 8264961079325340647440)) (node (node (lf 128104447402149) (lf 14966816824) (lf 128104447402149) (lf 128104447402149)) (lf 131405532684431) (lf 2089087) (lf 1008900880973791260)))) (node (node (node (node (lf 1335435) (lf 1008906378532012060) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 630578717843881992) (lf 1417261) (lf 1417261)) (lf 123709085573325) (lf 3244301)) (node (node (lf 11476885643) (lf 9297996775047603634216) (lf 11476885643) (lf 11476885643)) (node (lf 16443154597) (lf 12617826342) (lf 16443154597) (lf 16443154597)) (lf 1663131) (lf 3408255)) (node (node (lf 14295441555) (lf 9298077847537477845046) (lf 14295441555) (lf 14295441555)) (node (lf 34638576148511) (lf 936838887815708708) (lf 34638576148511) (lf 34638576148511)) (lf 13282128667113555558440) (lf 918839888039215168)) (node (node (lf 88255274378863047984037892) (lf 15571083368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 104466221613112) (lf 128106595131529) (lf 128106595131529)) (lf 16980549861) (lf 1143997876691763224))) (node (node (node (lf 1351813) (lf 1008916274136809500) (lf 1351813) (lf 1351813)) (node (lf 130303739125901) (lf 8560036922513145774088) (lf 130303739125901) (lf 130303739125901)) (lf 1990867) (lf 3162407)) (node (node (lf 112711552835717) (lf 8265069181109560524844) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 16375513136) (lf 35737953558581) (lf 35737953558581)) (lf 1826975) (lf 954870333587488792)) (node (node (lf 10268893319) (lf 8265069192104676802624) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047669808) (lf 1044926379994775590) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15772246187) (lf 684626310076760080)) (node (node (lf 127005875298439) (lf 1044957720103157796) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679437) (lf 1098982775300456510) (lf 1679437) (lf 1679437)) (lf 17114783975) (lf 8264979098121896673304))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 9395699724) (lf 4362477609) (lf 4362477609)) (lf 1777815) (lf 3440961)) (node (node (lf 927820697673220230) (lf 112163071557696) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916399648923) (lf 15973449838) (lf 103916399648923) (lf 103916399648923)) (lf 1990851) (lf 954870333990141982)) (node (node (lf 118757524684936) (lf 122604673761288) (lf 118757524684936) (lf 118757524684936)) (node (lf 125907840344261) (lf 855781789896425520) (lf 125907840344261) (lf 125907840344261)) (lf 1135037413527748780) (lf 1143993478645252112)) (node (node (lf 57727112241161) (lf 1099000916034355242) (lf 57727112241161) (lf 57727112241161)) (lf 1062963875027648652) (lf 16846315707) (lf 1144001175226662940))) (node (node (node (lf 92919001391241) (lf 9371810767442782191646) (lf 92919001391241) (lf 92919001391241)) (node (lf 8929043885775664726162) (lf 1062952875548573708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14564368585) (lf 3490145)) (node (node (lf 10035389090457605734408) (lf 139654889193596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916399665325) (lf 8560036937906308562980) (lf 103916399665325) (lf 103916399665325)) (lf 16443547845) (lf 16913031292)) (node (node (lf 999886538786652302) (lf 14161313828) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486430125394151096454) (lf 1098982770468175920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315726417) (lf 7527172381168909221904)) (node (node (lf 127554691580068) (lf 134155384815672) (lf 127554691580068) (lf 127554691580068)) (lf 8781650092566125265038) (lf 1720444884563640382) (lf 12214255644))))) (node (node (node (node (node (lf 90119) (lf 13825064988) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 127558315638888) (lf 1400875) (lf 1400875)) (lf 5436465169) (lf 17114718399)) (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864371) (lf 91270471270436) (lf 64325255864371) (lf 64325255864371)) (lf 15101272217) (lf 3285391)) (node (node (lf 79724123619464) (lf 9372080995515052818484) (lf 79724123619464) (lf 79724123619464)) (node (lf 139100905971885) (lf 801730896981262372) (lf 139100905971885) (lf 139100905971885)) (lf 7449927719) (lf 900827140072210486)) (node (node (lf 303139) (lf 14966669354) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 1071984262045827120) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1657385142991847472) (lf 756688302966538264))) (node (node (node (lf 2483101701) (lf 1008908577555300380) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 12617580552) (lf 59926403964965) (lf 59926403964965)) (lf 123709085556937) (lf 3391773)) (node (node (lf 42333143965709) (lf 9371810772940340330536) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 127554758180906) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1024097) (lf 13087408144)) (node (node (lf 98966248243332) (lf 8265006138411358617658) (lf 98966248243332) (lf 98966248243332)) (node (lf 105015911309471) (lf 936852087592583204) (lf 105015911309471) (lf 105015911309471)) (lf 15638012073) (lf 1144021520621748288)) (node (node (lf 125906229502117) (lf 1004393987374891044) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 1044939574134423608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443416757) (lf 8264898033328603856920))) (node (node (node (lf 2617319431) (lf 1008919572671741980) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 1044909887320424456) (lf 846771849111306380) (lf 846771849111306380)) (lf 1098997070630109380) (lf 3195179)) (node (node (lf 918828891648401540) (lf 102266795671606) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737953542185) (lf 1540152) (lf 35737953542185) (lf 35737953542185)) (lf 1925349) (lf 1335324)) (node (node (lf 12282224791) (lf 9371954905720602493000) (lf 12282224791) (lf 12282224791)) (node (lf 12953567420) (lf 1098969576328593446) (lf 12953567420) (lf 12953567420)) (lf 139104127639757) (lf 774698303697944592)) (node (node (lf 1035927981061849222) (lf 116009617195046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871749) (lf 1071984267280367720) (lf 130305886871749) (lf 130305886871749)) (lf 2007273) (lf 9371954879332323426328))) (node (node (node (lf 79791760605864921497911300) (lf 139648580960286) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32439284441139) (lf 134149814779916) (lf 32439284441139) (lf 32439284441139)) (lf 2023647) (lf 3195205)) (node (node (lf 9346855575561) (lf 112163608428616) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610995) (lf 130855037943876) (lf 138001528610995) (lf 138001528610995)) (lf 7315693637) (lf 1008898686447255592)) (node (node (lf 12550627467) (lf 1099000913752653832) (lf 12550627467) (lf 12550627467)) (node (lf 7822338331541218279556) (lf 129749620293680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1144045712696983758) (lf 94567664025616)) (node (node (lf 57728185999397) (lf 14966816816) (lf 57728185999397) (lf 57728185999397)) (lf 114912858300559) (lf 16980599021) (lf 900812289282998300)))) (node (node (node (node (lf 1335429) (lf 17046683676) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 1099000917376532542) (lf 129205167038635) (lf 129205167038635)) (lf 53331750395921) (lf 2089153)) (node (node (lf 9597722763) (lf 138549740404776) (lf 9597722763) (lf 9597722763)) (node (lf 12685058227) (lf 11006312484) (lf 12685058227) (lf 12685058227)) (lf 1827019) (lf 3252619)) (node (node (lf 114358941221000) (lf 9371783759039157452854) (lf 114358941221000) (lf 114358941221000)) (node (lf 1564735) (lf 1044925280483147812) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 1008913531129298998)) (node (node (lf 1368227) (lf 1728568) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 882803388063350834) (lf 128106595147973) (lf 128106595147973)) (lf 9224480056519836713138) (lf 837753097467166744))) (node (node (node (lf 9463472261) (lf 918839882200645660) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 6125057697579801018376) (lf 59926672416781) (lf 59926672416781)) (lf 1008921229322191048) (lf 3490079)) (node (node (lf 81000834017453136398098436) (lf 112161729380396) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135802505322663) (lf 1540144) (lf 135802505322663) (lf 135802505322663)) (lf 696349) (lf 1008913528579162128)) (node (node (lf 116560313385092) (lf 9371954898024021098554) (lf 116560313385092) (lf 116560313385092)) (node (lf 1144019871287689398) (lf 8560145024297365651492) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 16846266603) (lf 1008922877850550356)) (node (node (lf 8412526040113556504708) (lf 1004400584444756004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1098986069003108408) (lf 13893214411) (lf 13893214411)) (lf 8523800631) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 1144052852273938460) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 78074720927756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 974919) (lf 3359031)) (node (node (lf 113809185431691) (lf 138550679928886) (lf 113809185431691) (lf 113809185431691)) (node (lf 172627486793778) (lf 15972810808) (lf 172627486793778) (lf 172627486793778)) (lf 1925351) (lf 116559171977244)) (node (node (lf 1261038683667218440) (lf 9372081008709192351820) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1663171) (lf 1098971775351783466) (lf 1663171) (lf 1663171)) (lf 139104127590573) (lf 837748699420655632)) (node (node (lf 22542605918217) (lf 1004407181648838694) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 9003056047545201262654) (lf 114912724033677) (lf 114912724033677)) (lf 17114833147) (lf 819741997224149020))) (node (node (node (lf 92919001325703) (lf 8264961087021922041886) (lf 92919001325703) (lf 92919001325703)) (node (lf 133602810945683) (lf 936825693676109836) (lf 133602810945683) (lf 133602810945683)) (lf 2023575) (lf 3375433)) (node (node (lf 44531361898505) (lf 138552156323916) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001260109995) (lf 129757942218856) (lf 138001260109995) (lf 138001260109995)) (lf 15906709733) (lf 13087752250)) (node (node (lf 157232243326990) (lf 122608164110348) (lf 157232243326990) (lf 157232243326990)) (node (lf 5302198343) (lf 107764756545584) (lf 5302198343) (lf 5302198343)) (lf 139654017630414) (lf 116557896908816)) (node (node (lf 57727649128457) (lf 122607492333618) (lf 57727649128457) (lf 57727649128457)) (lf 131405532717255) (lf 16980484285) (lf 11543085084)))) (node (node (node (node (lf 1335431) (lf 837769590141796380) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 1099008066416705644) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 5436416017) (lf 139654889996480)) (node (node (lf 10403045515) (lf 7084369471799921393704) (lf 10403045515) (lf 10403045515)) (node (lf 12685058213) (lf 134151425392676) (lf 12685058213) (lf 12685058213)) (lf 2056403) (lf 3416479)) (node (node (lf 12013723795) (lf 8265042165009354391606) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 7674647265562168016932) (lf 35738356211743) (lf 35738356211743)) (lf 9076870068535266164902) (lf 1008913531397734458)) (node (node (lf 29140078370853) (lf 14966833214) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 1071960077353467954) (lf 128107132035269) (lf 128107132035269)) (lf 16443662517) (lf 927825091356753944))) (node (node (node (lf 1155205) (lf 1135012667535654940) (lf 1155205) (lf 1155205)) (node (lf 130303739125925) (lf 8560027915313891016712) (lf 130303739125925) (lf 130303739125925)) (lf 1008921229187940496) (lf 3227941)) (node (node (lf 95117487743109) (lf 139649520484396) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107986125593821334) (lf 15570108464) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843423) (lf 878301993096364056)) (node (node (lf 3691241495) (lf 7600977398250670227520) (lf 3691241495) (lf 3691241495)) (node (lf 1581121) (lf 9003083054849314373668) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 1144037461594194016)) (node (node (lf 100616656707719) (lf 122608164306980) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 936853188714823742) (lf 13893197963) (lf 13893197963)) (lf 2023607) (lf 8264952076524132401176))) (node (node (node (lf 13355835527) (lf 9371702681051725103134) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 93467883945996) (lf 4362477613) (lf 4362477613)) (lf 1827033) (lf 3350935)) (node (node (lf 113810124955787) (lf 138550948364346) (lf 113810124955787) (lf 113810124955787)) (node (lf 105016045559963) (lf 13960183888) (lf 105016045559963) (lf 105016045559963)) (lf 1990891) (lf 139648916504604)) (node (node (lf 1261056277933662216) (lf 14966390792) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 97926681115941660810297348) (lf 1062952877561839658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135037413930598572) (lf 927820693310242832)) (node (node (lf 57727649128487) (lf 1004410480452206634) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 8781713142954398154832) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114816755) (lf 954849988058529820))) (node (node (node (lf 92918464454789) (lf 9371783745845017919518) (lf 92918464454789) (lf 92918464454789)) (node (lf 133603213598867) (lf 882808890453426188) (lf 133603213598867) (lf 133603213598867)) (lf 6510288921) (lf 3318163)) (node (node (lf 44533509398541) (lf 138552693194836) (lf 44533509398541) (lf 44533509398541)) (node (lf 9224227824150619963546) (lf 747687701318516772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443613413) (lf 13826023502)) (node (node (lf 87421577519247) (lf 1004410478573158414) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503843527) (lf 130854501072944) (lf 15503843527) (lf 15503843527)) (lf 7449944145) (lf 9297978747454954586128)) (node (node (lf 128104447402121) (lf 122608297689144) (lf 128104447402121) (lf 128104447402121)) (lf 8781650092566125297862) (lf 210015244697710) (lf 1135001672419213340)))) (node (node (node (node (lf 1597579) (lf 1144014369366392860) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 78074452492296) (lf 26941055131685) (lf 26941055131685)) (lf 114912858316945) (lf 3375377)) (node (node (lf 13624500363) (lf 9371783751342576058408) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574692) (lf 114360350015526) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 2056347) (lf 3473791)) (node (node (lf 14295670931) (lf 9298086854736732602422) (lf 14295670931) (lf 14295670931)) (node (lf 69823216705591) (lf 1044925280483213348) (lf 69823216705591) (lf 69823216705591)) (lf 15638257865) (lf 918841539252813888)) (node (node (lf 99517413531813) (lf 15839420524) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668971721) (lf 114361826410552) (lf 128107668971721) (lf 128107668971721)) (lf 16980549845) (lf 86871619387416))) (node (node (node (lf 1613957) (lf 927853678659469340) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 74770549178376) (lf 103915460010125) (lf 103915460010125)) (lf 1728659) (lf 3211559)) (node (node (lf 774698310208405636) (lf 9371954890327439704108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772813353) (lf 11945836594) (lf 31339772813353) (lf 31339772813353)) (lf 193520556769360) (lf 1008913529116033048)) (node (node (lf 12282175639) (lf 9298113881832055013440) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028280) (lf 1071947978161651750) (lf 175926223028280) (lf 175926223028280)) (lf 9224444023324234301610) (lf 7084234350616960499728)) (node (node (lf 819747502366670982) (lf 1062972118612672548) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 1044949475376562256) (lf 44535388872717) (lf 44535388872717)) (lf 17114783927) (lf 9298059816646293913624))) (node (node (node (lf 1122313) (lf 102265185058846) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 12617613324) (lf 3288670225) (lf 3288670225)) (lf 1728711) (lf 3473729)) (node (node (lf 927828394321764490) (lf 113262583201856) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103916399583387) (lf 16376103028) (lf 103916399583387) (lf 103916399583387)) (lf 1990819) (lf 1008913529518686238)) (node (node (lf 10671579283) (lf 116011094310920) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 1098976173398310960) (lf 112713432342661) (lf 112713432342661)) (lf 1957999) (lf 7084261372214724771856)) (node (node (lf 31339370061861) (lf 116010422517808) (lf 31339370061861) (lf 31339370061861)) (lf 1504262754050629702) (lf 16846250171) (lf 11274616860))) (node (node (node (lf 110511187435657) (lf 8265096195010743402526) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929061900174174208146) (lf 9529851918) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1777877) (lf 3514795)) (node (node (lf 79724190736521) (lf 8264961099116549947444) (lf 79724190736521) (lf 79724190736521)) (node (lf 139100906021045) (lf 9002758795676143108132) (lf 139100906021045) (lf 139100906021045)) (lf 16443547813) (lf 17046986878)) (node (node (lf 999903581552459926) (lf 14966620196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 1044949469739221040) (lf 1646665) (lf 1646665)) (lf 7315726385) (lf 8265042144118633463824)) (node (node (lf 1044928033423917192) (lf 122608298721342) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1712209) (lf 17114816751) (lf 12482723868))))) (node (node (node (node (node (lf 1106053) (lf 14227767324) (lf 1106053) (lf 1106053)) (node (lf 10994736873683535806474) (lf 129757338894444) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 53331750395977) (lf 9408965512754617893054)) (node (node (lf 7379454317793297612932) (lf 105564391079976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64324987412517) (lf 93469494558756) (lf 64324987412517) (lf 64324987412517)) (lf 1777865) (lf 3375473)) (node (node (lf 936828446616682632) (lf 7084387493895012302902) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864795044787683500) (lf 90163711967268) (lf 864795044787683500) (lf 864795044787683500)) (lf 16040927463) (lf 918841538581725238)) (node (node (lf 319523) (lf 1728560) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1071986461069115440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846332147) (lf 10200776728))) (node (node (node (lf 4630585349) (lf 1135009369000722460) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 104462731952136) (lf 59926403964941) (lf 59926403964941)) (lf 114912724066449) (lf 3359007)) (node (node (lf 42334217707533) (lf 9371954888128416448552) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642841255) (lf 129753781469226) (lf 105015642841255) (lf 105015642841255)) (lf 794653) (lf 878301992559493136)) (node (node (lf 116558434287748) (lf 9371810782835944980538) (lf 116558434287748) (lf 116558434287748)) (node (lf 140200551866551) (lf 1044938478649671716) (lf 140200551866551) (lf 140200551866551)) (lf 1049465172316979368) (lf 1135019269370642508)) (node (node (lf 6641602578041397330052) (lf 1004396186398179364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262138234951729288) (lf 1062953972912341048) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104664461525) (lf 9297915701458217795608))) (node (node (node (lf 2617368583) (lf 1144027563506122780) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 855787292420718600) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 729159) (lf 3244331)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (node (lf 35737953542169) (lf 13959299128) (lf 35737953542169) (lf 35737953542169)) (lf 1990885) (lf 1597468)) (node (node (lf 12282159239) (lf 9372081006510169096264) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1062952877293404198) (lf 565315) (lf 565315)) (lf 139104127639725) (lf 9663905808)) (node (node (lf 1384489) (lf 122606686961702) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1071986466303623276) (lf 112713566560397) (lf 112713566560397)) (lf 2007257) (lf 9372080980121890029592))) (node (node (node (lf 84122371432583) (lf 8264952079822667284510) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816619602099) (lf 846766899294666764) (lf 102816619602099) (lf 102816619602099)) (lf 1826967) (lf 3260741)) (node (node (lf 26939175854093) (lf 123158724870216) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015911211163) (lf 127557308317776) (lf 105015911211163) (lf 105015911211163)) (lf 7315693605) (lf 1008913530189774888)) (node (node (lf 837756402512576650) (lf 14966423564) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412634141899923931268) (lf 130849266139184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139654017663206) (lf 98965710602256)) (node (node (lf 57727112224777) (lf 122608297689136) (lf 57727112224777) (lf 57727112224777)) (lf 131405666967751) (lf 16980598973) (lf 927833887449874460)))) (node (node (node (node (lf 1597573) (lf 819754091852234780) (lf 1597573) (lf 1597573)) (node (lf 129204227498123) (lf 1062972121565462608) (lf 129204227498123) (lf 129204227498123)) (lf 5436448785) (lf 2072801)) (node (node (lf 10403029131) (lf 139649252048936) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460787) (lf 12617809956) (lf 134702859460787) (lf 134702859460787)) (lf 2056415) (lf 3449251)) (node (node (lf 1237139) (lf 7822284278442500816950) (lf 1237139) (lf 1237139)) (node (lf 35738356244535) (lf 1062939679261065252) (lf 35738356244535) (lf 35738356244535)) (lf 16040911047) (lf 1135014320695902262)) (node (node (lf 1400995) (lf 1826872) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 936846584397103154) (lf 128107132035271) (lf 128107132035271)) (lf 13724936101522781798452) (lf 864774695634042904))) (node (node (node (lf 1122437) (lf 927847081589604380) (lf 1122437) (lf 1122437)) (node (lf 59926403915789) (lf 738665108900970504) (lf 59926403915789) (lf 59926403915789)) (lf 941365585509941392) (lf 3522847)) (node (node (lf 95117487743115) (lf 113261241024556) (lf 95117487743115) (lf 95117487743115)) (node (lf 855784546461073558) (lf 12751192112) (lf 855784546461073558) (lf 855784546461073558)) (lf 1024077) (lf 1135014318145765392)) (node (node (lf 1237015) (lf 9372080998813587701818) (lf 1237015) (lf 1237015)) (node (lf 9371810785588751548574) (lf 9002866882067200196644) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15906726091) (lf 1144030866671910996)) (node (node (lf 1368103) (lf 116009483042852) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1098992666072973368) (lf 15772262603) (lf 15772262603)) (lf 2023667) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 6862945487022662680606) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 639588116121894924) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 581655) (lf 3359035)) (node (node (lf 87420906365063) (lf 139650191573046) (lf 87420906365063) (lf 87420906365063)) (node (lf 172627486793770) (lf 16375513144) (lf 172627486793770) (lf 172627486793770)) (lf 1990887) (lf 116561319460892)) (node (node (lf 1261056275853262856) (lf 9371954909019137376334) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1613893) (lf 9002812842170206535722) (lf 1613893) (lf 1613893)) (lf 130307497500845) (lf 864770297587531792)) (node (node (lf 57727112241189) (lf 1004410480183771174) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 9003074061943710777406) (lf 130306155323533) (lf 130306155323533)) (lf 16980599027) (lf 837756396002066460))) (node (node (node (lf 110511187370119) (lf 9371765731446508404766) (lf 110511187370119) (lf 110511187370119)) (node (lf 102816619585683) (lf 801717703244398604) (lf 102816619585683) (lf 102816619585683)) (lf 9076798002143725928598) (lf 3424585)) (node (node (lf 44533509398543) (lf 139651667968076) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010609527555859234970) (lf 130857453863016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443580645) (lf 12886237248)) (node (node (lf 157234323775510) (lf 14966439950) (lf 157234323775510) (lf 157234323775510)) (node (lf 13893181639) (lf 114361826410544) (lf 13893181639) (lf 13893181639)) (lf 7449976937) (lf 123154966773776)) (node (node (lf 57728185999369) (lf 1098994319501459506) (lf 57728185999369) (lf 57728185999369)) (lf 113813078204559) (lf 139104664527037) (lf 819749693805658140)))) (node (node (node (node (lf 1597575) (lf 864791188308672540) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 5239505895649074839560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510223377) (lf 3252619)) (node (node (lf 11476787339) (lf 8264961092519480180776) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460773) (lf 11140464678) (lf 134702859460773) (lf 134702859460773)) (lf 1728667) (lf 3359103)) (node (node (lf 12013756563) (lf 9298059833138968330294) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 103365099323428) (lf 69823350956087) (lf 69823350956087)) (lf 1908841) (lf 1144021520219095098)) (node (node (lf 88253503491431971867082756) (lf 14966882372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455598217) (lf 8707718984583891894322) (lf 114912455598217) (lf 114912455598217)) (lf 139104664576213) (lf 1008889885857382424))) (node (node (node (lf 11074117765) (lf 1144019866924613660) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 747672308155727880) (lf 103915460059277) (lf 103915460059277)) (lf 1745107) (lf 3309861)) (node (node (lf 112709673787525) (lf 8264952087519248678956) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220062870) (lf 15838576688) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1827023) (lf 900827138058944536)) (node (node (lf 10268893331) (lf 8265060184905422045248) (lf 10268893331) (lf 10268893331)) (node (lf 35738356228145) (lf 91263223595046) (lf 35738356228145) (lf 35738356228145)) (lf 16040943787) (lf 1144037463741677664)) (node (node (lf 127005875314855) (lf 1004407181514620964) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 1044939579771912254) (lf 15772246155) (lf 15772246155)) (lf 17114783987) (lf 8264961083723387158552))) (node (node (node (lf 11208417415) (lf 8264916051025648255006) (lf 11208417415) (lf 11208417415)) (node (lf 3288702993) (lf 9395634188) (lf 3288702993) (lf 3288702993)) (lf 1777863) (lf 3375425)) (node (node (lf 113810124955783) (lf 139650460008506) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528627387) (lf 15570796648) (lf 138001528627387) (lf 138001528627387)) (lf 1925315) (lf 139651063988252)) (node (node (lf 10268893321) (lf 1004392885984198664) (lf 10268893321) (lf 10268893321)) (node (lf 97926681115943859833552900) (lf 9003074050948594499626) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1067481769849749676) (lf 1008885487810871312)) (node (node (lf 31338833174537) (lf 1004417077522071594) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062963875027697804) (lf 8781713156148537688168) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17114816747) (lf 1008893184392282140))) (node (node (node (lf 110510650499205) (lf 7822284265248361283614) (lf 110510650499205) (lf 110510650499205)) (node (lf 6863008549520194945170) (lf 936852085981970444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5973286937) (lf 3375457)) (node (node (lf 44533509398537) (lf 138553498501216) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224218816401005428890) (lf 747687701855387684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906676933) (lf 15033983072)) (node (node (lf 105014032031887) (lf 1004417075643023374) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893165191) (lf 882809985133166640) (lf 13893165191) (lf 13893165191)) (lf 7449944113) (lf 7379562399781945344016)) (node (node (lf 128104447385737) (lf 127558314950712) (lf 128104447385737) (lf 128104447385737)) (lf 8191291231262545068174) (lf 210015244697662) (lf 1144008871808172060)))) (node (node (node (node (lf 1335443) (lf 864793387331960860) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 639585917098639368) (lf 26941055131661) (lf 26941055131661)) (lf 123709085573321) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 7379562412976084877352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 130853024677926) (lf 1499191) (lf 1499191)) (lf 1126021966727823514) (lf 3506559)) (node (node (lf 14295441541) (lf 8265096208204882935862) (lf 14295441541) (lf 14295441541)) (node (lf 69823216705567) (lf 1062939679261130788) (lf 69823216705567) (lf 69823216705567)) (lf 15638257833) (lf 954870336271843392)) (node (node (lf 95119098552453) (lf 15839518828) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 127555966140472) (lf 128107132035209) (lf 128107132035209)) (lf 16980549813) (lf 8264852997332330070040))) (node (node (node (lf 13221798021) (lf 1008918473160097820) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 1044909887320358920) (lf 130304812884133) (lf 130304812884133)) (lf 1744981) (lf 3227943)) (node (node (lf 918813498284261508) (lf 105565196386356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772813337) (lf 12617924658) (lf 31339772813337) (lf 31339772813337)) (lf 123709958062288) (lf 1135014318682636312)) (node (node (lf 10671546515) (lf 9371954901322555981888) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 801731996895559718) (lf 175926223028272) (lf 175926223028272)) (lf 8389501005) (lf 8264825971336519286800)) (node (node (lf 1035927981128999074) (lf 1071979317867429924) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912724082885) (lf 1062963873886077008) (lf 114912724082885) (lf 114912724082885)) (lf 16577781943) (lf 9298077831044803428376))) (node (node (node (lf 22541666230281) (lf 105563719991326) (lf 22541666230281) (lf 22541666230281)) (node (lf 4362477585) (lf 104463000387596) (lf 4362477585) (lf 4362477585)) (lf 2023635) (lf 3506497)) (node (node (lf 927828394321764486) (lf 123158187999296) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 138001394393259) (lf 114361960628286) (lf 138001394393259) (lf 138001394393259)) (lf 8929278100447367282850) (lf 1134996726899245086)) (node (node (lf 10671579275) (lf 122608164077576) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 104457765847088) (lf 125908377215173) (lf 125908377215173)) (lf 8523735119) (lf 7379409277394614468624)) (node (node (lf 26940786647049) (lf 14160429104) (lf 26940786647049) (lf 26940786647049)) (lf 1504262754050629646) (lf 9372081034555501134010) (lf 810740295393411100))) (node (node (node (lf 110512261177481) (lf 9371954882630858309662) (lf 110512261177481) (lf 110512261177481)) (node (lf 8929061901273685835922) (lf 114358739402766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564368537) (lf 3211625)) (node (node (lf 114908697059469) (lf 8264979113515059462196) (lf 114908697059469) (lf 114908697059469)) (node (lf 139100906021037) (lf 765702100364902436) (lf 139100906021037) (lf 139100906021037)) (lf 15369543845) (lf 17047249022)) (node (node (lf 999903581552459918) (lf 14161330214) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874309) (lf 1062963868517138480) (lf 57729796874309) (lf 57729796874309)) (lf 7315529777) (lf 9371954874934276915216)) (node (node (lf 1044928033423917192) (lf 116011631607876) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5436465229) (lf 17114816703) (lf 12885426204))))) (node (node (node (node (node (lf 1138821) (lf 15033171996) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 130856850522222) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 5436448841) (lf 2089213)) (node (node (lf 1138699) (lf 113260972589096) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 11006246948) (lf 64325255864357) (lf 64325255864357)) (lf 14564270233) (lf 3482023)) (node (node (lf 114358941237388) (lf 8264979114614571089974) (lf 114358941237388) (lf 114358941237388)) (node (lf 1135012671898730676) (lf 103365099257892) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16577798375) (lf 954870335600754742)) (node (node (lf 352291) (lf 1826864) (lf 352291) (lf 352291)) (node (lf 99135754491495030974873608) (lf 1099008059235991600) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16443662515) (lf 810731499300290584))) (node (node (node (lf 2483134469) (lf 1144016568389681180) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 114358336749576) (lf 26941055082509) (lf 26941055082509)) (lf 123709085556881) (lf 3440927)) (node (node (lf 80999653353768227677749252) (lf 105564659515436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617327796375) (lf 11945787440) (lf 100617327796375) (lf 100617327796375)) (lf 696397) (lf 878304191582781456)) (node (node (lf 116560313385106) (lf 9298086856935755857978) (lf 116560313385106) (lf 116560313385106)) (node (lf 140200551866527) (lf 1062952877159186468) (lf 140200551866527) (lf 140200551866527)) (lf 7449960491) (lf 1144026468625399884)) (node (node (lf 8412490009117514285188) (lf 122606552743972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769480) (lf 1071961172301299768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104664330421) (lf 8264916047727113371672))) (node (node (node (lf 9597689991) (lf 1144030862041055260) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 1044938476770623496) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 974937) (lf 3211569)) (node (node (lf 43432789811215) (lf 116560447045686) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953443865) (lf 15570108472) (lf 35737953443865) (lf 35737953443865)) (lf 1876163) (lf 112161125400604)) (node (node (lf 6715326495144419672198) (lf 9298167931624653324364) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1614019) (lf 93462246850602) (lf 1614019) (lf 1614019)) (lf 130307900154029) (lf 810727101253779472)) (node (node (lf 26940786663461) (lf 122606687027238) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 7674728344649111994430) (lf 130305886871693) (lf 130305886871693)) (lf 1908953) (lf 756691601501437980))) (node (node (node (lf 92918464454791) (lf 6863008537417445982238) (lf 92918464454791) (lf 92918464454791)) (node (lf 133602945179827) (lf 846770197829599244) (lf 133602945179827) (lf 133602945179827)) (lf 2023623) (lf 3293509)) (node (node (lf 44531361898509) (lf 138551887888456) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001528610987) (lf 129756331606096) (lf 138001528610987) (lf 138001528610987)) (lf 7852564517) (lf 1144006675268616232)) (node (node (lf 19059154956) (lf 1004392886252634124) (lf 19059154956) (lf 19059154956)) (node (lf 8412670170696942895236) (lf 134148203675696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407344877774) (lf 105562780467216)) (node (node (lf 31339370061833) (lf 127558314950704) (lf 31339370061833) (lf 31339370061833)) (lf 114912858267791) (lf 16980549869) (lf 954855485616750620)))) (node (node (node (node (lf 1138823) (lf 864790088797028380) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 1062977070374420584) (lf 837764100167843978) (lf 837764100167843978)) (lf 6510223433) (lf 2072769)) (node (node (lf 11476770955) (lf 8264952085320225423400) (lf 11476770955) (lf 11476770955)) (node (lf 12148170917) (lf 114360215797796) (lf 12148170917) (lf 12148170917)) (lf 1826971) (lf 3187075)) (node (node (lf 1269907) (lf 8265006136212335362102) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 1098968476816900132) (lf 35738356244511) (lf 35738356244511)) (lf 16040911015) (lf 1144021519950659638)) (node (node (lf 1466531) (lf 1728700) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 1062947375842525234) (lf 114912455614601) (lf 114912455614601)) (lf 16980549875) (lf 900803493189877784))) (node (node (node (lf 11074084997) (lf 954868679756480540) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 738665109437841416) (lf 103915460059301) (lf 103915460059301)) (lf 1008921229322190992) (lf 3178789)) (node (node (lf 112709673787531) (lf 123156845821996) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974220161190) (lf 13153894448) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 630813) (lf 1144021517400522768)) (node (node (lf 2080579607) (lf 7600959383852160712768) (lf 2080579607) (lf 2080579607)) (node (lf 1144019871287689374) (lf 9002947946860493013028) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 15906726059) (lf 1135030262339436640)) (node (node (lf 10847144912192706764834) (lf 122606552809508) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13758980235) (lf 1099008059235991608) (lf 13758980235) (lf 13758980235)) (lf 2089207) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 7084306415907579953182) (lf 10134610055) (lf 10134610055)) (node (lf 3288703017) (lf 7674485122781442850828) (lf 3288703017) (lf 3288703017)) (lf 974871) (lf 3391803)) (node (node (lf 113809185431687) (lf 105565599039546) (lf 113809185431687) (lf 113809185431687)) (node (lf 105016045559987) (lf 12752224318) (lf 105016045559987) (lf 105016045559987)) (lf 1892547) (lf 123158389325852)) (node (node (lf 1261056277933662230) (lf 9371954912317672259668) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 46734412161093) (lf 1062942977796014122) (lf 46734412161093) (lf 46734412161093)) (lf 139104127393965) (lf 900799095143366672)) (node (node (lf 31339370061863) (lf 1004417077253636134) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886822541) (lf 8707908152260916215888) (lf 130305886822541) (lf 130305886822541)) (lf 16980599019) (lf 918821190502694940))) (node (node (node (lf 110512261111943) (lf 7084387480700872769566) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213631667) (lf 9002812825677532119052) (lf 133603213631667) (lf 133603213631667)) (lf 5973385241) (lf 3359055)) (node (node (lf 26939175837705) (lf 138552290541646) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227824150620029098) (lf 130857722298476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638241477) (lf 13087801408)) (node (node (lf 157234323775502) (lf 1004392886386851854) (lf 157234323775502) (lf 157234323775502)) (node (lf 15503794375) (lf 127555966140464) (lf 15503794375) (lf 15503794375)) (lf 7449976913) (lf 138548129792016)) (node (node (lf 92919941079177) (lf 1099000916571226162) (lf 92919941079177) (lf 92919941079177)) (lf 131405532717199) (lf 1139548161054703804) (lf 918828887084204060)))) (node (node (node (node (lf 1204363) (lf 927841584031383580) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 76974940848136) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 114912858317001) (lf 3293449)) (node (node (lf 13624270987) (lf 7084387486198430908456) (lf 13624270987) (lf 13624270987)) (node (lf 16443220149) (lf 11140530214) (lf 16443220149) (lf 16443220149)) (lf 2056395) (lf 3383707)) (node (node (lf 12147957907) (lf 8265060179407863906358) (lf 12147957907) (lf 12147957907)) (node (lf 69823350956063) (lf 855774093315080228) (lf 69823350956063) (lf 69823350956063)) (lf 7047028777) (lf 900827140743299136)) (node (node (lf 88255274414894044227608610) (lf 14966980688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107668906181) (lf 9003074055346641010738) (lf 128107668906181) (lf 128107668906181)) (lf 139104664576181) (lf 1134990677302804504))) (node (node (node (lf 13221601413) (lf 927851479636181020) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884139) (lf 747672308692598792) (lf 130304812884139) (lf 130304812884139)) (lf 1728707) (lf 3326245)) (node (node (lf 112711552868493) (lf 8264961094718503436332) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653868811560468630) (lf 15972810800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2089183) (lf 918841536568459288)) (node (node (lf 10671562903) (lf 9298077853035035983936) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047669808) (lf 936839987327270950) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16846250155) (lf 1144052856904466556)) (node (node (lf 127004935774343) (lf 1004417077119418404) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634004080183119200394) (lf 1071961177536184382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880247) (lf 9297978751853001097240))) (node (node (node (lf 13356032135) (lf 9297933719155262193694) (lf 13356032135) (lf 13356032135)) (node (lf 35737416572945) (lf 97865930522636) (lf 35737416572945) (lf 35737416572945)) (lf 2023641) (lf 3408193)) (node (node (lf 7600770206283894702214) (lf 109964048269376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916399648939) (lf 15839232108) (lf 103916399648939) (lf 103916399648939)) (lf 1925283) (lf 13087522846)) (node (node (lf 14563877001) (lf 122604673695752) (lf 14563877001) (lf 14563877001)) (node (lf 117111747322053) (lf 97860293378096) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413930401964) (lf 1134986279256293392)) (node (node (lf 57728185999399) (lf 1044957720505810986) (lf 57728185999399) (lf 57728185999399)) (lf 1062962225558880396) (lf 17114816699) (lf 1134993975837704220))) (node (node (node (lf 92919001325701) (lf 8265006123018195828766) (lf 92919001325701) (lf 92919001325701)) (node (lf 8929061901273753084066) (lf 1044938477039058956) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 15101272277) (lf 3440993)) (node (node (lf 10035389090457605750792) (lf 139653010145376) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9224227823600260169882) (lf 7674593222366639472676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15906676901) (lf 16912769148)) (node (node (lf 105014031999119) (lf 1062972117136277518) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503777927) (lf 1071961172301299760) (lf 15503777927) (lf 15503777927)) (lf 7449747505) (lf 8265006115321614434320)) (node (node (lf 92919873962120) (lf 134154579509304) (lf 92919873962120) (lf 92919873962120)) (lf 8781650092566125297806) (lf 210015244632126) (lf 12080021532)))) (node (node (node (node (lf 1597587) (lf 918836583665713180) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 9127198728) (lf 59926672416811) (lf 59926672416811)) (lf 114912858284177) (lf 3490065)) (node (node (lf 1155085) (lf 8265006128515753967656) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 11408900138) (lf 31339772796967) (lf 31339772796967)) (lf 794709) (lf 3539327)) (node (node (lf 14295670937) (lf 9371954895824997842998) (lf 14295670937) (lf 14295670937)) (node (lf 69823216672799) (lf 1071946878650089508) (lf 69823216672799) (lf 69823216672799)) (lf 15638241481) (lf 1008913531800387648)) (node (node (lf 125905692598437) (lf 15973736558) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 129754989428792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443547861) (lf 6715371531134182948888))) (node (node (node (lf 1105927) (lf 1135019264605519900) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1071931485487235080) (lf 130303739076749) (lf 130303739076749)) (lf 14564368581) (lf 3326247)) (node (node (lf 918828891648401546) (lf 123157382692916) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737953558569) (lf 129754318340146) (lf 35737953558569) (lf 35737953558569)) (lf 942183) (lf 1144021517937393688)) (node (node (lf 12282159251) (lf 8265060189303468556360) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669808) (lf 936839987327336486) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8389500973) (lf 711647907975233552)) (node (node (lf 1035920284480454790) (lf 1098994318561935396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323595) (lf 1071971073140834384) (lf 130306155323595) (lf 130306155323595)) (lf 2023669) (lf 9298086838244058185752))) (node (node (node (lf 40133852274697) (lf 123155906297886) (lf 40133852274697) (lf 40133852274697)) (node (lf 11215908654132547092496) (lf 114358605185036) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1728663) (lf 3522881)) (node (node (lf 927828394254614662) (lf 138551351017536) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015911276715) (lf 130854635290686) (lf 105015911276715) (lf 105015911276715)) (lf 7047258181) (lf 1135014319085289502)) (node (node (lf 12550660251) (lf 1004417075240370184) (lf 12550660251) (lf 12550660251)) (node (lf 125908377247941) (lf 114354578456624) (lf 125908377247941) (lf 125908377247941)) (lf 140203773485263) (lf 7084306408210998558736)) (node (node (lf 57727649128485) (lf 14965735472) (lf 57727649128485) (lf 57727649128485)) (lf 12322920481182758518798) (lf 2072701) (lf 819747494782369820))) (node (node (node (lf 110512261243017) (lf 94569274638376) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 130851414065166) (lf 1482805) (lf 1482805)) (lf 15101272265) (lf 3309929)) (node (node (lf 114908697059465) (lf 8265096207105371308084) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115557138605) (lf 846770199440212004) (lf 106115557138605) (lf 106115557138605)) (lf 1892455) (lf 878304194132918326)) (node (node (lf 999903581552427150) (lf 14966636582) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 44535120437257) (lf 1071971067906097200) (lf 44535120437257) (lf 44535120437257)) (lf 7047094321) (lf 9372080975723843518480)) (node (node (lf 127554691580040) (lf 122608701374532) (lf 127554691580040) (lf 127554691580040)) (lf 5436465225) (lf 17114783983) (lf 13422362652))))))
set_option maxRecDepth 524288 in
private def p18501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30f262fc18718bd31660c68c58984f062c6134c0f831a303a605c18d1815304e0c78c1299f3143c602456b831a15aa0d5c189035506a60c481a886cf0d1c1b3458b8872162a177c18d05dd069e0c481a6834b06240d241c1831607020e1c18b0385083e0c6820e897b12cc25e41bf831606fa0dec18b037906ee0c581ba876f0d2c1db4363868e0d8a1b2c34706c90fd625a83f486f30d241bc4217831a085a108c18d042108560c682148427063410943f7896a0fda1f9c4b507e50fe625a83f88c0b12dc302427b831e09ea13ec18f04f909e60c7827884eb063c13a4277831e09da5edc18f17b533de09d8bf082ff12e40bf4179897205e25f3c4b917cd05ee25c817a82fb12e40be4ce788fe339a661c3231985324e2da8c9298d706346354c11831a30425f5c4b917d5060625c818099eb0dbc2364cf386da107c1d34cf187560f52677cc970041169621283a0888710d42d2844299db12d41b6846c99d7056408c8064992f12e464b4ce9872211b2673c4b3084612f2672c4f10a49338e06480cd0041338609b8cb298e712cc639468d825e05b2310c659089e111c3468621029d198634a83388cbf197c2fa86610d3d337e2e785cd09b9337624d85ee8cdb1a343364cdb866e0546665815099b30c6c2d585f499af0c6c65a4cd5816a0082666cccd0681334e32a833c8b071a142c14cd1862e31e42278c86867f0afc19f4ccf825e053a664c163075e12725f0c31f17c1306e3068cc88cdf1a5c3374153831a306a0a5c1530892052a666c14f199732b432c4ca5886a3292221c35d0885332625288ae990711bc0a74117826e12e40bc81590192045a19fc259067d2fce59c81ed17e5045e08b80648cf319e433d865d06811896187812f067618946414cc7863a2fba662c12102360082661c4b90286057c0c042af87561272156c2ad08d60aba5f7cbef02d9322625c8c8899831a5419e469380f62fea032c07100ca0082327c6930c9d192e34b864a997f16d42dc84dc997b198432f4cbb8d3619c634386709973017c0a84cb7863e321265ac263059532ce25c832717cd32c621c849c864312e41904c85990a2f82190c32117cd18b6330862c995f109c25e4cad8d1a1882645c5b10b5a1372642c69d191531e663c816c98ef0c546428c8c8d2b31dc34a4cab8caa0ce2654c5d50ba61372649c4390ba6162a315c62b19260cf2653c4b70bae0c9c3024ca586ae110a651c4eb0aa5328621a8442993f19ec33c4c9d822209d264dc12f190516860a0837108d9164e2c985a109b932661318b9085470af41514c9782ba03240bc4c958cf2324e33d865c8ceb19d4648c6970d29323e2d9814304ca0ac2646c5ab062a17d2645c5ab063e17d2644c32302862f9a643c5f5190b1a5434b86550675320e187816c9903028c29e8a6098ff10d42cf853109b916662c7859909b931f633d862a8c471a4c3114c7b86262f9463cc33b0c4b189463bc6970ca931d609d85bb056131ce09b8be6876b058c1da849c8ab312cc2ac419980520662607c08f181d31160c585111889310e2d88c42822b134c26b811504f531c60c682ef181a084a637c033018131b604780ba98d714bc047823904291a3e12f868f0c6130f62858c3c8187026424e40bf817e001c0614c69890a11b2633c52f042131962448c638b5e1722148c18f0521317e2938c5e98c3013c236429182220a446094c5f8112081262ec5b318b7121429185c898b302541094c57893a2f7c1e280c098ab190431746678ce6199a1e3c3c70939314e0888033024531461e2849c989f0dc40104c4d831e132c26981c3002209f2625c18f001e005c0e184cd04f9312623c846c988f00ec2208128988b015c0e04c438a2211b25fec03b17f931062948552987f058c0b08020987b01440e14c3b89a6159261cc0e504bd30de27b8552986b14dc24e4369868e0f3c1b44c33831200e414981aa98630f0c24e4c29852630a2617c49707a930b61a383689857015c23646898a0a1492341c6830d1130a60c4803504760692612c1891849309e02881be8d1f1a4432346398d1e18e2612c039035118f60c4803d09fa06a230ac6150c790fc61a4805307e214341bc4c238aa23086295852d0939307e23e81588373137401081b909ba00842de8c1d828a0ad2321c6910c85306e297821298330d1c01e84fd06c9305e1a3803d09fa0d9a320c68f0c8130561d783d49827161c13d468b831200f427e81a68c671a2c3194c118a72026c10a4c0f8a6a084a2acc4770979155e2ab84c30ab101160c380450361037634b862481b7036c00780dc8087010c28081b0981b026c24e4c0b812a14bc10b4c09896611fc21484bc980f12cc21a847708d90e5e1cb838b08d9301629a8566980714c42b14c018bb6176426e4bff97d606041d4c15d00410e8e1d4845507452ff61a3844109f20da2298c5330a6212725fdc48702b12fe60ae809c97ef113c2fa4bf58ba217ba5f9ca351476075c51e456b8a6a085a2b4c56b099615a25f8c48902b12fbe2fa869d8c5619ec34e4bed8a721272177c2db01320852176c2ef09360bb25f5c13d02b606025f4c5430a9213722a2c5450a9613725f3c15f02f52f961898be097c715cc2b78bc097c304cc0b64bdf811a024424e4bdd89ae130c01c81aa97b7044413c4bd9830606625ebc0330179) (ReplayFast.packedGroup 6 0x12e41a283b91136257c07080e901ea25d404580d7007e01440d889ce92bf018c2bb800313aa149c0c3489b896a12cc215489780b612d423084b308a60dec1d083cd085e038407e8063008225b2273c219096a27442938c5f030e021c4b8895d01f63572270c4e70a4e274a1ccc037079e13d41b288970aea0e620cbc27f032a13840cb439989ea00dc1e783650aee26641cc839312bd225e13f85751136149c011889718aa065244bc27f0046065431a86170aea225c44dc9d7072615dc4ea489786f600dc0c380870006018c426c0e10179139e25a84b913a6317c0c38973010e000c0d88bcb1399138627384e109d2008c4ff83cf17fa28441cc89628ca712dc25c86530661192607d80da8c8706cc6624503912e213418b889a8113377c4b38deb011237644d9408986660bfc4d28219096a12cc25c89a7048a37744de85270a06036c4b780890c8603b46dc89b68a07149c10c84b509720384056864304be000c044864912de185406f8051134606c628181b08ca7194c1974de18a4e37826f6c54709b937ae6ef8967046a26ca6f4c0950ad5194e247848d0ca5379e2ae85f69bcb105425d465384ca0bd231fc6530c7d378e02380d69bc30224321c64304bd377e4b2823b1321377625a84b70ad1376e2878c269bb30c0c6ea4dd7804e06526eac4b70966184a6e9c4b50972374604a8bcb80a2037a4f3c9e713ea277c0ef89ae93cf2f2c4f381e3134d2f2e0ed81e913712cae59582871795362e0aa8d8a9b9f015c02883f48c87190c0c34dcd890632ba6e5c58704f1372629485509b8f01240aa8bfe9b8b11ec2cd8ca09b87034c5fc4dc1821e024c0104d3788e212ea3f7c2f90fdd33ae2ae8ceb0b5634da6dfca69160e08b45b84dbd8422085c047824c9b7714842e44399806213bc1cc83649b6714bc27b82330aa92bbe5778aed956e15ec5764a35846200d40604a33842e090a516ca2d16362be40ea8a32945b28b40e481e1147128b652181cb168128ae51681df03a607ac5154a2d945a07940e68a34945b36cc5164a77964a29dc1138b6e84fb044413e4db9879a10ba6dbc4f7034d29d65918a75044e2db2580cb011662087c5874db580fe10c26d9c1d915e536c600b81289a4b2f7c6924daf806604a26a8c50f1aa136b606a80d3004136ae26784d50acd36a626185669b4f2f7c05e4da58d3619c46754d6d9ada32826d1cca1022235b601d812297c30c7c6b68be097d7310c0e145a197d6368c0c085a109320dd41fa4da388d205041fa8da187660082671cd9719c60ea66cb817f02fa05041d44d9f80e6019c0104d87806a361a6cec49707a1366e0af817c9b330dd406783f49b2f056c09e817a8c6f18dc1a24d9582b6127268ac1411a2933ae203836b19d5335e66b864f0d3233626c9c3b709392fbe2d58bee8bab17543024d918c6618626c6c24318160932533cd8d14ce36445a44a678436089c5334d91844229a26c6cb071b1a2bfa5a9c21b04522d4a6c7c22316e1363610e8a649b1704340a34d8980720e6e27d81aa871b0e6c1c6846c9b031424283846c95b7360456d4d8789ee08fc0d54d8581a205e26c1c131029d360655e8285151935fe11c81529afb082c26e46438c86191a641ca4b143603bc53d412b995a320a093c12b0012049a6bdc50b038535e600380809aef18444534d75812a008261bc52f186d35ce15e814e9ae3023c1094d6f869612726b6c69d0bf135ae29c809b042535a601a81aa9acf14a426e47ef84ca175c17846698a7a1fba31bc6690c6d157e2b0855f09b9359627a83649ac7057406981789ac30de42364d5f82662fba6aec04701b1356e1d783d69ab3022c05d4d578bae18126aac36d07e5354e2d6858a9aa301440e14d4f9a5e17ba6a6c5d105f617ba6a5c07902b13526137858a9a8f148426e4d4589fa30b2572cae5153607345474d4388d605626a0c13702b134fe2ae83dc87bf3244337855d0be6112c1ef4d3d8a52155269dc32902f534e624b85ee9a6f19c434d85f89a6b00b4100416b995a05aa699c55d0ad22bba698c329056134be24b83d686bb11e42cf835d194134b6291852106c934ae00881229a53337c24e4d27806200ac1ec4d25806602ea691c3ad09b934862db82670b150bae175849c9a3f057c0c04627802e048a0b5c62702d50e1623d859b194205341a6844d0709347629883ef076d346e1d783d286c700c41b14d1989e6154a68bc3ad093904fe0a2813e99e701f4242852319e5345609e80209a2705e40af832a9a2314f42c04d05890a148c68283a49a1f0eac1f94bef86322fba686c4ef06c930760d98c1c9a17023c0604d09807a13f40d54d078a460e9c682c4670b91340e650812106c934066508cff80760d9267ec3ab07e933ee1df849c99d715741ed4c7f8a460e8a633c5b30b912ffe01680848d2f0514348c04d08d91a1e1af8ca0827f04fc01046818b2231fa33dc47d19d519ce1628ccc8b4312e45ff419989d206621a8c4b90b4108160c68c668087076402141b1830a06c20d7c185035d061e0c38204840f061c1034345868a0d421a9c34506a50d561a28354832f060c0cb41958306065230fc67b0c3d198e34886628c631a44318461d8d0e1872326c6970c99194e32986808cd3194c33446178ce6185a652c479194932be2598cae993b063c64e4c3d8316)) (q (ReplayFast.packedGroup 6 0x12640bc486d861a0c44436462f831618ba4dec1311ae5138618a84e08fdf0c943f749838436363a27cc4b713050d0e27c8342937301246c543b38766370a4dbc08f146926ce04a820e8333050c69d418383060662190c1370641268e14c8d88888711e42214651859619443278c7d0d3222e24cfc62b02dd0fe61fc83f706ea36824ccc43518910fae1f58566932f127404b8d1c932b057c25c85d1093926460af817880cb04dc0ac8c9700c9260e21b8349091216bc236497788ee32824b2c34b09aa0d24267842112c925c62ee849c92db05542364967979e2dec2b88bd092cb15941f94925945628b245cc31d0bea113c0b642e585ca127242bc855169e08a45a348558436088c5b147f18b761fc23f9c489086e0d242d987f1827611b23d4c143056919265c98ba105022ca2323c19b0535032e06583b307e916062068d10868711041b340db8a3a351a044c2550a7e1602001c0890006038425a84b912ca261c07280da8113000c3238631113609fc4b2897b0c92261a001c343000618c4323887f0f52265c1a180030c62191c43f897708a6119401980bb011e0564044889b130e25b46ee80ed12491ea625a84b308ca114c4bb8db502b10d0e3238289000612cc25c860f0686215425188568ceb19d42fb43438006191c1a1830b0512183c3d484b5096e12cc09787f1094a22ec45c816d0aba18b434f85f68fe312cc3f884a30fe51ea625987a709461ea2492c98712da260c6f0899e86870d0c144464789ce254c0478d7f12cd139e4f1897113a10da64aa8646866300dc27a83688513278c14489b30006226c453828912a6086c4b3818513a10a261478331091e1234231846505ea065414443318532000c198820513290cc6231848d051e0a642c589250342062424784b709720bc44ca852f1322006c26e84e7036a0cc24cac48d0bde37524c8c00302a50a261588288924b000c4928039034d249627d84f1124925fe002800701bd25de23284531a9525d60c7818d05e906160478d7e8087061402149738d2a17e24b8c21b136525be00580c092cf28144f182291365258e01a8db692c325ec4c3821b1305257e2788959806a069a4abc5eb0c25255628581bc92a725ac4a989b285130a244fd4953844e278a462c4f103ea2312492c46308a61722462c02f034d027e0f9809e8c8f191c4d7895903ca27d2451c4cb0aa9226e4c38333096e12e44c68991066a264c6ea82fb065d1a3e28781c08c7318e434789a703c2255a347c1e703b6255231cc9df135e07744ac44e5873a020a17fc68f130d0a2625b84b90c720a2427081b1836221e2144c639096e12e44348911030f0c74482409f8a16012c0e04003897212dc04f82ff05f20cbc001889b030e118c232863109ca0a24158489b8966225e3fe8887894a2372217c187085d219e2ae88ee90a7143c0de484f8aba200a347c97f039e2632329c317063e23120c3c4b70972061c46a831710b5061e25b84b9061e0c44431409f8006027c4f1818713e113960e289e513e6073c0f381e909ca272a323c64703da07844dc464792c2078c4aa4633805a020a318c9e70c8e18cc4ef81c903c218c2323c9e7038a269c4d781cf03ce268c03189548c6707140e381db03ba271c03189588c6307144f389c500c6255a281c04b037d13960de81bb0a16012c4b0425f809606ea0c3c1cf1391027e0e289e313e2079c0f4895d1406018e02580518a1606fa001c003096a12dc2b4899f096a12dc446803f8aba221a001c051030e000c04f821904fe066c121803f04be25b2020c04100c5097e4bd8dd70c62191c1998c39130d00fe6e98095007e07da0d1c6331bad065e2d58d5e80a313940c38003013e068c121825f032e140c02889e284bf12dc25c82df065d065e0c38003013e068c121821904fe12dc25c8197041210bc1978992832f12d425c897b130e375c318864704be038407781971bc6254a324c68f1bad13960c38003013e068c12684e5053518e625c86390c830c5c18a831110cd18e625b84b910c60c4c4664503830e27ea053cd91014d139625b84b30bce184a06dc0db12d9068e2728187091e12340d1865305e5068e272818703460a3c273c48f091a118c25b846509720bc415983308347123414c84e50416066c0d1818908c6114c281858b09ce18be0df801509b9140e231845304ca06f4273c50b0b9113960cd84e5030e06544fd44e5896e12e428184b709721394427831d1145139625b84b9061e0c4442944e1863e0c6c437442f896e12e4467839990ba0c744704319865e0ac20d8c3191249065e072896c832b12dc25c832e8007000c0c3c30305fe3752001c0031bba281a044c4b50972192201fc4b50972008e02380de800702244f1896b000608e4011895d030e040401f418793c602244b58003004625744f1896b000608e425a84b30ae215d401f8431073a283a028c33513e1008e11c8023007f15dc2b88a0c804709fc10c8023032a18d430b8667047200fc1bd8051030e038407e80630ae201044bb4187896a12cc217405187720f2c011899d132a13941a2403f896a12cc44d80b70861000e04489e312d6377c10c8245032e18bc31a86390c82199c30b839909c213a401484e7112e00fc1bf8003079a226a001c4b5097227542938c5f030e25d4043800303622f2c4e7403f896a) (q (ReplayFast.packedGroup 6 0xd6c05a83d29a9f153c6a74e4787d215a20bdc13702f5309627d8c249aef0a3c64e4ae788da0e440ac44df89be2b9a429c15f0bae0c9c17945b9837a214c2dc4c8f9bfe2f6c2c4849c97f701fc5fd4c11982214bc06182148027004c00c80d898d30ebc06c4be3831e063417b4bc5887209ea04bc09701b12ef652a80e3143d1fc625b87f0956f04e434849f5871e01341bc48b382ea27d2454c323191d1d8e3b184810c12184425e8caf11662adc45347638c1235dc30688b111521d8a36ec4830db92d4e2838d81072e2d2623d8366964f14942d98c6895ff2bfc5f18bbb0ada2ef257fcbbf178615e45e2498395fe2d4c4c18b4895ff2c1c593821f15fd391609b89908b03157420185810cdf1a143378c9107b6112c2f94e438b660ac2720c13b056138fe67b802d025116a6260850b0b52172271ec31d0ca138ee15c833a9c73345c26e4e37883237ba71ac9970c0938ce1248293048d05ee241817b1981386e02b81be82f7386c0bd4c77858231da34ac69519b132561628473192a0cea718c3171c0f381c66940b1816202e40104e2f9aba175c2dd82f3183a30fa716c50b184d155610c8554988b142c0e0cc45038201542364e2b951a2aac0e38a989c53039c52a4d838582360a65cc475197101b62438b87004201b41d0431f863e33aa713c13702b2019407f815b02f13896266827a9c4704e4066817887fb01ec2438357084a04741d08119170e02bc68d43dd87fa0f72710c36f0749387e08781649c3b09142f78bf50b9e085a4a3c4af0962251a1b4c369141d27c64f882490349386e0ac8047005a370270cc02f1c2f13c40d44dbf887610d40944c2585323092534c095042d29965348a648a6f14dc10a4b1b862e197e0b6833d089e197a34ec3170bee1a743464a79960a2c6c0e98af494d329a46df822714f129a6116822914d129965938a651b7d38566218d609c2714dc1084d49821e048a699c435087216a2689c1371a263302679c5bb0c09271606889c4998304dc0bf4ae787020d12456c0e11bee104c49848ab862a330464648a99156183445885570a7a34cc573840707fa22a44568cf310fe2ad208bc11702b60192699c8ab0a7a22cc3b184211a6622b23b1c5df11561d8c2ab853d04ba2ad255bc7630832097445685690aba2ada62cc317058a0cea626c52f18b1312e0a282b08d9704ec2d986cc8d0f167c23d86868c4b0b1431246418d961902506c5b71a9114e629c8a0c854b0a9416f8c4b189a085a708c4351a49383e1d6853a9c1b166c65245878b0e16a245ccc9101ba22e2705c55d1c0d34de2088d369c13146c1cfc36f073d31ee15c8c7a9c0f32442fb4e0589f616a2701c2b918ed29961158a649c030b3c15a4a818bb2176c06d8c010b6217220dcc26f0371293e52780ef150137fe21d843904f124be207892e9bfb036c1004dfb81ba05be063816e992b325425d4df9875e02726b7c4371add37de20784150ee937d61eb83d9075610c26f9c32f056937c609d83189bdf0eac1fb4deb8a9e17ba69cc3d907aa110469c42af896a0aba69fc0c71a7d35561d584171aa932c626e8c01196124be200892e9a87115c6a14de3801600740914de197be0302616c4f51859377e0888dd9807204a26ebc86d02050d0e01d834280b306cc02c4dd384a60cf26e1c22d156936e614583189b6f04ec1964b55861e2d526dac30f062e209a6d0c0b70a9e331a6c8cd2117d217ba6c7c3171015362e24f8804856f063c0c582b69aff10d42e885e905b2314465046cb862e1b2a6b9c577158916562ca8d489abf094c3d34d5d831e06341764c55884a31526a5c5a70bdd351e2dd83251aae0adc67c82f69a8b13d42798ca09a7700cc0924cfd883633f2177c52f05dd3476212835707a531860298c609a2309743b7488b84b2222a686c4270ab1331e1d5841b07a932ee12c87e698fb097419e462b99960d020b6c62b02d9317e05b83d880d30d5c23c8b8700d20e8262ac0b70215271e20c89c71a1d313e12e80c7133d312620c84bc987b10a42ac4c39890612f25e8c3e508d9095e3ed82570e89061e18f81868b7b16f467a4bcf8b760c946ab4bcb889e05c25c9c539076d2e1e1a48c4e96ab0c5c46a4b4f862e0c4c48f48af84a622ba444c25911112d2e18b88f6819f033c01045b98b72181249ec3131191033e09f81b300ce033c1ba8058925724f44918317125524f6187831d12792cae01a89d693cf13044f3497189b213541a58970960307dc61e8200946b2cac5d14a2d807a3512515c03913bd09f613e829a9423044413d4a0f837606f402a8c42941b026c10b4a078312063412141b9831e09b40dc4a0588ae116415949fb872634324fac3e3093927c627b81a893cf132c2a849e58a5e085a485c1f912160802229c4530939277e27b81aa93af13ec0d44999896a0db44cc49d589e6274e6e485d50aa1273e25b85d7181a0bca485c04b038521ce0978cc68d970c4c187890a8c831904365887290ff0964129887e84a309441a049cd842a130c0d549cb869210dc236486d815a02cc01046df96021b7c114821b16a91b7e5c3822316951b360c7818b05651b2e187886c8bf31b2c366802087bb15742fc8cbb07b91b7609d8d4a88ff1b7436f8020883b11fc20e84bc93930c44186881a938f115425e49c5884212f422a845907ea) (ReplayFast.packedGroup 6 0xc541c08e0b0b051a9e02f83a30e051a9635b870507470b041d146a189022a5409986a70d4a1b04350860918ee1aba190c3450642184409987110d821ae6006801f15ee0492190c5f90e3e17e4099871306421ae21a2c5f90d760d1437a46bb8bf21aec36783530c1a12b437c46cf8dea17c42408caf152a1c1436783150d3e32f463b86b7067e1b6a368c481195d04ae09586588d771aec55c86fc8d8304dc00d80150d811b3e3938c8d0e091b0606c89908d73003400f86b88be715742d585f28d7704cc37546b9824a1ac61a3800d003e11ec58445a7868e003400f85a68d5b04dc34946ab8622157470345a78b4e32820a7c311029d169e2d38122894f10dc1a4847d0fe111fe2d18ca486a717e436784b109561caa099c353026611fc2fc86cf0c1e1ac223fc3470e3e11fc3908dc5093e1c7223fc4a30e3d0d4e09983458c221bba13dcaf70e390596304872282671b6413d81650266183435e41338266059413d84b30fe61834386413382ca09ec355847f0db20b240998353094e1ab45f783448d5b12bc36844a78266183418787251b9a05b412e86ac868b12cc1a285cb094e1cb21a9c29d090212cc1a985af032e1afa0b2c27b0d56177c25982c9086e007c00d81650d8109ee36c85f90d761224355847f06660b2426c8437003e0d2436786b90e161fc413d46b9832e1cd430386b189621cc2355c5f90db21aac188830d0e1e16bc27c86bb150a1aca355c5f90db21aac35d8af70d6212ac35c46c18c1225c2355c4b90bf21bcc26a84cf09f21fcc2b186c10e6a1c2c66c869f197a0cfc372862918fa1aaa36dcdcd0c521b82360c60d09f21b0439b84b10da91b0616484b90fe613e4199855d06562b7a23fc5f90db6183400a801b001a007c23f84b10d8109ee3f985b3113609ec6f845f98946129424f85f889f304dc27c46d9966e1bcc36c830f193618b434f8b3d095612c46f3872c967b1b6464d862d0d3e0c3c6f386d48db31b1436c8b3d09561c1c252872a8e5b0d1c3968dc50e6d1cae1a3872a8e1f1cd4387814315451b6659e8347001a007c00d80150d8211fc6e284ab0db12cf60a48b3f167a1b0436c8af7094a1b6a59ecb3d0e0f05242408af7152a1cb463b8706967f00340a4801f087a049259bc347167e182459b85f9094a1cae3988dc50e5517e61a3800d003e006c00a85f91b8a1b4259bc4ab166d2cfe3048b3d89461bd259bc49f0d9d2c2609185a319412bde1a3800d003e25dc2d18122954716cc5514a8589022a12553c5d1154d272e23d85b313952ae62d78dab194d2a9e25c815f1add2a8e259848113952a7e0fa8e18952b16cc542c4b90286272a517c4af11d1285e0728a168cff1ffc400834f100919f633e86110cfe1a0e25888068cff19f4308860f11e919f63078665894612944044663894a201231fc1f71af6080231dc5ab0582321a314c1371995053e239833b0caa19646488cad17ee053a2cbc13100be11d41608cda8747097418a8e0b19550d6e1d383a306b62e1a0e4c1c916c111ae2cb846a87cb0f942b442a38262098c151416f88060c5c314816e82e304bc06383170c5205c20b5c0c7025e05ac65c4617985638522c6c43b1b2914665f682f68a0307cc03144e396862bd41428b3c89bf137c5af8b3f038e2c6226fc4df1612073c57b44df8392076c59b44bf947628dc0e38a2e8117022c5eb4353802a007c0a389ca83bf2d040ef8b34868b006c00f81651add0a9e1868c98804b394c26f821f004a2a1a14ac03718ad009601284df043e2abc332821909fa30ca012c4df043e394c543802509be087c5598665044b08642788c32804b19941a684df044a087c7298219004a0dec1c0837d150e00e44d1829314aa287c55881010176003c00b80810252055c65040458252048c020c47d1941009633284df044a087c7298025150e30a452a402589be394c0208025038a138c112821f150e287c0f78683152a140431f80448083199426f8225043e394c10c8041097e14045438a55152a00d40f782951552287c55c858d04fe0a0c6b48aa7098a04445ed82a70252307c0914041838a199427184df044a087c729821900822a1c52a8683006a287c28c867d05260d4a020c1c50c76138c26f8045150a19f433f86630c2e0d141dc81c509be087c7298a87152a334c0f780e10082287a542c1c509c6146231dc4e31c9e18ea341c219150e295453d802f1ca9199626f821f1555163627180251c9a1994341853f0b190d4e331835289bf08647298a85153e2a8461984f10af62a8a1a9c02507020d4c26f843d077204a400b8c6e9cab03ec6ac4e538452088c54f4e51801e02ea727c6631c9b15041a24e359c6a296a08ac2d9022918fe31f85189c6b2b5c1128aa09a7f08745504d218432155a669c0bf14a62a7c52a8221150e2aac10c84f7186502fe10c80be94a7086466980bf14a50a5614a839a99a7334c1158225153d334e552821d1569294e52a8a61043e294a665c07917e118a631486711a7d072e54a8a870396287a4eecd1508d9276e18b88b919a5270e4ee89db053e270a235c5cd1a4105f665983270bae11ac71a817c85d70ba4175414b9996052a725c02b0102003c05e4d1d8912045a676cd810a49187e30f865c87fb121467640699c9212642128d1d07fa043c6a480af00d23312724c499084a)))) (q (q (ReplayFast.packedGroup 6 0x16ac46543dd87ba23ba51cc3330c2522c617c88b0946f05fc19e4a298a9a37b23d4c40115c916ee2dd83290f51286e193815f05ed1c862b58de90e410f061e0849c941b0914595824893a31ed415f87a2939f0e3430b49c7899a271a447c2bf0572223a371c41301ed13e624a8178899312c447a4117891218a427c81170d5a1324268818b03121b8c29281c88d5f0ae435749c789a6159a4dec0d119f926a628782b481ab358c06a802092e30c9c6cd496f812e11b229dc3b10a7525b609c815892d700346714965892e126417849638c22251e33188f08d5f0c34131833902ff1abc1654071865204dc2dd82b700e205fc0688014927f12e436587f31a3901c61948ce300e233da479c49707a5135e26b802091c703bc55446ff85fa1bfa451c8a9024d224e25888f2911b16bc3024883815e3352440c4691a3d215e1e5824c8cf3097433c4855862e31641628659190e32b42238cce897f3234160866083cb079452042ab897e0b92154c2a90556185a1a9c0391a69025e029845b093a0d4c04b47dd938e31a424e47a1806a385a3cfc7dd094a223a3bdc77b058a0ae43cf477b91260af43d047799b320eac3bc47698ed22c8a3bcc005001e030217ac5d105e91da65a8821b16d91d965468aa104362aaa1f9c34906960fcc00a4737811e085200cc01912dd1c5e4f189d1043a25aa2dbc4350939136e26d85b7004209c42c5470b8e2e1c2a0abc1571b7e25b239ac011000a04a2385c70b1609064e0c9824f16091cc623e871e8e4f1c4c70f4725804a2a920e9c72503a62a441138a608e4b2a1c6e18a548e47083c4d98721813205e238fcd091b12328238ecb95174a0a0c5e6471790ae2bf410f8b1c8e2b079c58e4713800e36c2388c28313511c3e5ae8b7905062d62386cb8f050a2eba385c855168d1c1e07a80e9149d1c162b1827a8e07142c2818cf6837b0ab428781bc8e03133461d46ff8ba237aa0dec1bd037e16ec62546fd9102220c18d888c8df309a42c546f588f63282379c4250a9e0f62378c48109791bbe1868cb50d5e38ea375c07d1a091ba623d8c668dcb175c17b46e18c2e0aca108c2131ad608440b1849c86ab08441aa82128db715241eb46d98db21b6c5ad8281161d1b6e143828316051b665b38b05050a2d5a36bccff12ed1b3e04a80d88d8b1b1407680f514351b1650f80eb14f51b065588a2701de297a35fc4c11145163e2c7858a84d709ac2c54221804a298455282211521102e23d846c880b101420788e2880b10142058768874312141d046bd9ada049a23bc4771ad91aee0028d2a8d7302dc1ea46b38d961c220ccc19909621aca313c0070c4d182e7118cee8333182c0cc46b796a614920ccc1990ff91ace2e581990c16237a354c4ef09da32820ccc5cb033223040cc8609094622fa2e9cb6f16da15cc5b9427784ba1d920ccc5d70ba628442e585d706660c1c0cc85fb0bfa1acc5db8b9105062ee42e18bb50aea2da20ccc6a90bae126c13b81990c1212c43e4830f0946208a153c50d06f109de2e585d706660c1c35485d304ee1adc18582a709621fe235bc6b70572175c2e58333060e2b0a35bc5d711851ad601c8e168d531aa42e58609094a23d2359c5fd17310a8e4de844705451abe32686548d53172c40446a788762f12352c61705691a8e1bd85248d4311742e445ed839e0a7c44944d5886a10ec6ec44378a0a10e421b84eb1acd133e2948566898f00cc6df43ed8bda0fb21a1c37b0685114e228845287db13cc69943bb87761034204877a87771de420a893e86a712d422d83ed09390b9e6fa843285cb0b9c17241d98c26170c2f7412582220492014c25d0ed9006e5588aaf15662a1c52a83bb06fa00a2006cb3706a60054006834b09aa0d2400d84cf098e15942ca83f30d461064378860d0df2154436280bd190100a601481d8864313a41904637846630da315c529194517e62528946868b17641a2459592ca0052177c23705dd160e11f8962897f026c5c9438588ea0e121d1c5d71a8d0d560b189ce868b16dc2ca4187862e061a1a0c2930072048a190c02906a907ae08e8ce283bf00ac6ac41db8bb228320ecc4e90c6e060a08ac1150a61074e114822b14a1072e0e581d703a62a0a0ebc1d1039e12fa0e9c1db152d07360e681d317e607a40f38a3883a7073451b8b3503d62d020e6c1cd03ae07440e98a4283af073451d81d916c107360e781d703aa28f20e4c1cd039229e40e781d7161507360e681df03b6078c59c41cd95ea2bcc0f48af88393071c0e681c8863f0634003801b012a0ea213dcaef02cb05942b8857515d5059655a812b8ada2aca06bc37b06f1005609586d706a60d0400a834502c900562f8834106a604ac37984d50036133c00a83450ac6157413d80d70d52031c53f427b896609ec3f98c091b9a1c0438b831f0e3509ee13d843d001a0c821a2c61106a50d061a984b306821fcc35c43418dd22cdc37e8be50c5a1a7c646412b8bf204ac37a4321803e0492099c2c10c56360a095c321068a17e409986a10746097430487150e1e1b0435f82c102620d04095870687471a842408a9502660e8c37f8581862a323434f8cbd18f90e8e2f886a10c1a120454a86f309aa133c36085630b021c341d186bc8b03097400680150b021a9467380810aba0974201834715c628a435386b30d6a) (ReplayFast.packedGroup 6 0x110c27e81c3010207240fe879e87bb135c146c28d067f129426443398c0e23da051c5b312dd028605180a112921bfc45d42bf988607ae21a8687180238e20a4c5b11916300468b406589560ccc03285f10292120430689c50da207ac2fc833f187a0afc19c85a7096215a418385aa867330f44e283dc857f30f436889c50c1a12c418a829d0ace18a408f82bf19ae0ce444845678f7e1ef42b387ba867f12ac19f81488bf307ac36889c50c1a12045178c3d18ee0f742d38333060e27142f88569096216ae4338ad88b4f168c68186a918cd0f7625889091236246448a83111b4a379a0f5c6d1138a18342f88c8903d60cfc61e84b107ba1efc3de87bb0f6e159e18a8cea867f1b4451741eb8c1a31dc64484b11195052603284ab128e052426b84a50ace37141a3833f0be212e419987af026e325c194870903d5159e252856683d70cac0f545678ace0cfc18a85ab0b4e18a44478c868b4f1ee466b87b28acf37141a3811f08d6159c25287b48acf37141a3846b067e1294165c11f0b361ee418a85ab190e33644e886990d3e193c65e82cb1ba6098432387a687eb17c4309433f89ae0fd41348dc5007612e421a815f0ba2127455381370c52388c08c863d192e0cfc0108c31078a06344ba822105fa306a1fac4d704d2057c25c856706461eac70187ac829312ac03283f5094a251c26b81490dc217e41d14149829211ec2d386a508d737142cd847b086a12e42d9814308d6319c6c086cd09de0e5c66f84dd0a4a340c6c883ad051634a4159815d0c851a9627c83a30cf70b044644621895e245a2fcc2c5117d0fd625283f489a316cc23d843518ba1a92134caa705f609a21fac4ab00ca0fd40af8149128e12e4268832309ae159e23d84350ba2166c24e8da312ca0bdc28c82fd18e1135e2f88a3889a331dc47d82c5120e0e8a1fac3f500c909a62d1815f086a12e42e882691b8a30c45fa43f5915231dc46443b7858a0e8e6438621067504b664488c680cb01940968609095e23b21b0c4351a8a308a096c12d12e50cfe09b8c970972057c2e88a431c46127426b83b684d317440af82fb12ea12e40af84351b8a00ec2cd847b04d235346b28c211a8a322c26e851b0b910ca636587f30cf504b630380650bf1045e1fa801480cb1b44032407186660cac19f8ace80cb12ac09684890c5201c42ef8607119a1cb421a811f1b8a3834343811d023218f408b83290d960192194c33306561bec6714117826e325c25c815f1912290c4ca8e23141e0ef401084d10e661ca437385250f5101c6199861306663384038811f060e12943148889155501c60388ce10cc624a446381170dde23fa096c12d051b181c4b9412d825a28e414684a50f5d0a36252828d0d620e8c23d85af065205740ad8d6d18260d840a18d3086c3126419983071a92110446480331c9200e41b083d7115e151c5194329851a1ac41d18199086a16bc25c82af093a0eb43978143065233cc4d485668e5f12e414684350d620e8c0cc849d075a0ebc29c8333060e1a1c23d85af1bc62324160872f0b22110426e87a306c2222445780db016e092412183bf033a3454236850d17362e742b98ba08f471094704472f886a127429c86f5194a30c41e28361049222ba1d1c68708f610d42d785a30dea32941d1815d0f46129408d812108f610d425c88c906c21cbc44488af1a2a33140cd8d9f08da015c0fb47a3886a12e40a18329056e16ec66281b311dd0e8e2d784b9074612942d788c906c2222445780b70b9214743978ca9093a30c429c8e328e5f12c439743a38972050c19485bb0302034430b4361826611d42588940851b12ac4a3412d825a28e20e6cc210aa504b60af84b909560ccc2d783270bae329c5f18881002a04b41d1843508f60a3429883610ace1334282850f0a1a11b468a802d007237f40e687a309461e921d1c6630f8104b619388810956214c096847b128d04b60968327110200540af85d717c616bc65384b90fde050c1d1826d114635b44d48680825b04b41b0c0b701920ebc1048bf8825b22541938881002a057c2eb8be30b5e329c25c8947086a04b429884730ace1414286846d1a2a00b41b083a511c922562eb815f097211d44a38435093a0ebc096c5af097210d465383271102057c29885670a1a11b40a0812d099a175c00a8be31a2a00b401c8cc51bfa129444a88891999220606888811379214e19984ab128e0a362d78ca70bae057c25c8435093a14c46b5856710a6286c2828309051a11ec2e448cd8cc6253a19fc33f119922564478895058623ea483c31511911a5618a869489f30c54188890681ab04dc25c8d6301aa13e40104a55801a00824b7c96f1985290e0688e448d5b04dc25c848900ca1ab40ad8d848cc30ae4330465386660c543298858948316cc7204a3d8b562f8251dc2690b3a35342a48be90a86322c28e85c8946f23bc1594973894a23da49fc50d1805249e1888a3684d317442d682690b1d191e18186468e0707cc38144f989f22ada1acca2907b20f541ac8d2291df11b46218e1a9187322c2e448998622234a370c31111a11a5618888c2867f0c3446a43398d2a0cfa15fc927113224242ae8259057e0c542d5897306711ab609b84890b6624fc71f86ad0876044437048eb884e317a1eec489195e0ccc4e28d1318e6031418588eb07ba)) (q (ReplayFast.packedGroup 6 0x166c0d984b10dba344458d41218b3607f205ec0830b66014c02180a30276301c21a8481096600a419989770c12172408e86a9071636041b28525017a0cbc62484d0814700a40218053014212c409085a30b36028c18b87b101a62302051c59b01450486258805300862bdc01480830b6610d424084b3066618240c784771b46378c008810d1c860cbc51b81db12ee00ec2d98481096604842e4418f8c12028430688f90366183447c818f0902319c28a8977069a317418b8b1b0f62239c469868d08ea21cc45c862d089619ac34f83830aee17da0c7c60d15ee063c0d9c88b1635063e2408c670c1a25dc01d84b30dee063a090c51d024234b20c7cd2d0a3a16cc13281db024205c60a281b3056502f63f986cb027616cc0ed81eb187e30740d982e10565020e02180530052020c05084b10179048661f81ea817b183408f80bc814312c430688608107010c05080830c1a12c405e408380a6010c05085590c1a182424083fb0106048425889210f6e1dcc0b884af1236106448c4121862612c40908c85095e252a090c313084631240908867147904863bf87c5128a09742cb40838b460484041416780fa31fa050c02900861824431885918ee1e6a041c977084210a421386d71aca27ec26084c30e09014e021860d00a501965d48b17050a2e22021c33f005212ac02184a5128e01940c7885f01060ce442f818f0666181c49585b31be2098432888d08107181c101824b0406174423d859b0b66172428a86cb1b8a00ec1a688bb04a62d2c6e9816d0cae1964224844d0c4619b4257816712920284706877d1286020c1c183ff1299080e23d859b0b66172435486cb1b8a0d1c1a282fd0dfe2fd467f851b0a89063e6f18dc5068e00ec313813f0b3611ec6d1885f0c0e16cc101818f06660c620c7cdc50076166c23d8435068a063a101c203040e0c5c58d80d31abd081e3e188bb025e094c33984af08ea252470689428407240445a82531635063e1a386ff05fa2fd46b2854518ba16f44448986808700a419f84ab00ca010c2528607031e080c10388c918f6065c47e42078c0e080c5a7859b0cbe094c2578c85116e1bfc48b418f90d62194701887c80870194252804280cb12942ef872b00ca181c478811f031e081c08f827711122c6a13bc3330f86229409782c718f22b0c17d892a840f21f43ce8851058e2b0c1d182fb062221c20c7c85f0b3a11ec63386a90a3a37140908d2d031e047c103824b915e2c6a0c7c3030c8e37ac0c78cde840f1674633851d06661ccc3e18cdf14763644097892b060605b412988ba80cb23c442f811f00c9080e48f8c7b120106be7078d0081ab005425a89ca81a704bc1628c78817b232c63d88c0810710d420d83ab0dea0abc6cc8347187d01c623d84350fe204ec2d784b7064a2f3c15882b5135209bc02b811d187e1a0423d85af056a10d425b88ef1b76157c26840658f5e24f4097867b18f1010e43d891d18f623fa014c0290c1a00a403284ab0666010c0418893023e182418380bd065601c434a8ace817b04dc08e8559023e10d424084b90b662a8c3658cf7180e046406a838f0c2e27d471282b2810712ac03280290086014c2588609010634440518af70f62226446980bd076e230205ec5b30286301c21a84810972168c4bb8c670d9a048408d86a9071636044938e070b4e1494130855b056606cc30b802101a638da051c60911f1020e3b787b1040624b43e2892104ba0b04098830d066e195432c864b195a0a8c2578cb91206252c23f894480a712ac4494043890212e4304815f112610d4051813718e6391408e8559023e010c06983e307ce312420e88b3017a0b94603836105aa38d42df876312ee306412540438ab2391c08e8435002a004c021835d17f604b461181a90556294c3b18245048e0b546d34043802600542ac811d086a0b24240842d0d0e0524603861700a60de404b86cf01b213fc6c082e305aa2a840438ad5157a2b6454c8527040e191430a80431446020c0e281af053e2b0a051c89303fa12c413b8af7086a120425c80a304061ec213bc8a90f6234444658315097d080e63b88ca814716cc0a18323056e028c7218da30b3e300462182b483fb182425888f8825b12042118357194a16442e1839f03d500a603284ab051a04b41ee84a50bbe12e4395827703fa04dc47888d10dc204746e2859b086a1acc24488c90b6611b42e4838b0a1200a435489271c0e0cf466f836504c2156c32a858b17d2193426e82cd0406383a0fec1fd0bbe1cac2f884b90666049c21a847b0b3635b43138de30022056c0868d9702f20cac06c85b3133211b41b9809707e20f9c66f86a91a8a179457f42778b021db20fec1fd023e23c20fec1fd0bbe1cac13b88f108d613e43da8c7d0c421964706866d195a244c02f8413070909de14e831504ee18ec165427798ee1f020fec5df0e561dac08f846b0e7a31dc3b8412d851a019425583dd0ba204b4244813703fa251c21a80a3094a2322051c15f0972028a0fec94704d2380c13b88aa825b17440af84b9025a10d423d8aa70b363714134849d1bc6189c01d8d6d1a2a00444c880d9012e0fbc1d8846d191617046a2827a825b04b464485d102be12e44a3843508f62a9c2cd8dc504d212746f18627007635b468a80111322380c06c8097076211b464585b10b82) (q (ReplayFast.packedGroup 6 0x17ca06cc4831892017c259815f18e639142b482d5008e03643ee80071b7d031612e8029018a1f6207bcce709063124259813b0b6600b46df817d0c2e3802063c483097a0fec6738c490052016c06383df0eb21d4c1b583170aba17dc34d867107b5031e24184bd07f63124014880304ba031c07b861b0b0237ea030c61100c1065e01487d90f9a1aac3e84013832e00a4009860d1011065e0098611032e183441941978c2212ac306811f1275022601488048027004c308860909ca2382009c11f0026022417c805f00f218446e681970c7621fc2ef83370aae2ad20cbc5df0595022630885f1023e065c3218088832f37342f885951a3a12b431040898c22017c6e6807b06c601e42f8832d09620c6c04483630fb6096433f8b74811320ac0fe838f10520d3c2108407178d004e00982f90c22177c241805f032e02240af8c731c8a0b3c16882d5052603ec0f9855704421d8a0f9c05f008e0a5c30885f10966339c62486330ad21f7422e85c903e612c41c189c30a4e20520cbc5b30276099414b82b30e06319a044c4830b1e312425883f70e9a229c044882c82f7276c2cb40138906017c0bd813705160a5c00985b30566140463340138c2217c4195801282f718442f88643032d004e3088615032e004c256862102f61c6c01486c88c431c6401486c6832f191425486470c42065c486464790ea00a43e946458c8a21bc01487cc8c8b188465b89048be71d6c014873e87bf1dd4014874e811302243428c9107be17cc063886880c301843fe46438b6604ec6dc42bf857e2382270caad14ba03bc51241b19442238c52c4187830e06c4488431d863a21720c3c18709c118c6367820680bf18c4306861100be237a270c4e110d118ee256882a8c63017c25886110ff9187601482530fd517e617c83370aae18b455a4597895a1f3a2adc28b0561017e2cb86d100bd1066014878518ee1fe20b6c0290fd61e143e4825302d9017e304805f09c9037601480c504ba1d247018746818b194c01488ab0c3a381c19e87cb0ab6195471b80dd192203145e585f480bf017c2cb848100520ccc1c185f880bf142402f84d107170ccc2ef8c89060d017e30484e50c12165c02f863107150fde316802911561f2c29383171c6210641d5855b07ee03144cf463185f2188c316c02904a609743a14623890200a42fcc7c9062e17e2310c0290c4209743a58749032e1cfa310c02911561f2c4ed88128c3b00a44558e070aba205a1c5c6090716165a12bc02904ad0e2e240802906660e2c1c185f88c2b0a2c52045f9805231244278e0680bf017c45484d08a4f00a43a487ed0a4e205a268c02906660e0c01488ab0ff1017e268802906660e2c3c2802906660e0c3a28c7d1c0e196c2ad855d0c3a200c6aa8e3700be1ffa2dec0290f9221543fb45ab895a21022d4c4ad0ea1167e0a185b3090212cc21a85a70b460a2c62d8a368b2f162c284458f895a12a4474458b895a13fa2c0c0291b1d159e256802910821f3c42a88108a83157434e416d862e04bc0b640898aba100c04445278aba100c3378088862b323418a866080bf031402f86e28a2b00a41c240538052014c3ab45098c1a13221efc40307bd13fe0148800808704bc02144f980521f22272c0291015135e07680f3142903c60788a4c89a3120c6a044c98052202225fc0290ff112be014878488ff00a43ed447780521ffa1a5c11304e90d2666f858b0a89045e1a4834b022d1136297844d040911d60078d7888d726c44f0822712d111362e88210889707c427883bb92aa142c0288057077511260028e508427086410944438ece10b60148744883b012434840bb843202ea026c04d07cd102e23d8485182d0fe646e83f38052201a1ddc055164d07b620983ba83cb0eac6e741e383c62c9451881ed1629078e0f281e103c6291a0f2c1e517390fbe21a840a87d7003c003808482d705ac3e343e7897227720c0cd1503010f8e04a817701bd02ae09f82b2815300d401e83d6800302a400080aa86cb0dec1b243b1873a0ec2025c04b03e60f76015810109c90ec628281f519c90e8e0e28e2c873f222446e4351890a0d421c7c82b106a20544168ceb10510c6e18d89c9104e0c54409431b903a20d418d881487171ff41c2c7fb0622202a1c1c7fd04ba1d121aec84f10150d1e4ed884482d71d043c187e502d61f8a1a2c52f0a72030c10b43399b6a1ff202ec05d0e750cde19b87630a8220fa19bc53f0cd1005629c8c348027120c0098c490029004e241817b1982312400942cb805212bc165417d82fa0aca191c21917ea17bc29b89828633009456b4313844e2a32171c63111dd0b865288a6304420a1416b8a56859b04446d742cb896224da14fc611117d0a7614e80610c1e132214ec29f00c3183414e405d80ba1d7c030877480bb017c02e889c857f157446d4277980209da15bc435057d0aae01488de854700a445e429f8052237214ec611005212c446f428d84a6333213bcd7d05e509861f983f8849702dc37942078bae286a101c5d90df1077e2d6858e81f703ec0ef41fd92c620ba0f5c48715cd06ce26685a8831f0c94717417d8966339c62486168243320c5de80e9142d02f614b8ca4814704e423640a18a620faa041c15f02f9014e12e89da80870c3c0b64029808600a402980830142028c05e81210962) (ReplayFast.packedGroup 6 0x10b4275852909ba372433e81f3180210dc2e18c9305b2134215dc2c30fc20aec40a42c385860ae43ef44d1855e271a255cdf7115a1dda253c5c3094e19f40f980130c2617642da8c93059e1812253c00d0cfa099411e81f3017a10b400984a717b612ac51485070b861b642638613096e066430282d31862147437a80f7073d12ae275867d002612ac30985af13a512ae2758551017a129c5ed867d03e6099411e82d3090612dc2558c21098f12cc4d689f7050a27a2259c4b30e2226fa259c281050e27b2255c1d71841129e33e81f300262f3c30944838026120633e861288ff12242e444759b2e322413c820688e311c4538828514d911c6140828714dd11be10f89a6889f2c4c59782831631112633c8de4885b10b401486c2885b19f43764421831a06245038a6707ed0916122898307ed106637f83f6880f13046d444058a6206b218bc00d031a35d2151c2a30fed0a461488a110b1217ba124ce3504920fda186c2391a15098e42d88d5062e233a0bfc30d04c605fc19d43f78fd600a433e88a686b7349c1ad436b86d60e121f6c935005220f21f1c02910750f7e0c68d7c87b712943fb438f815e305211ac2351ae10e2e23f888485ab0b545bd8b810ade2e0a16ac2d50af215cc5c242d585aa2df21c2c9670aee15f45ea436b8aea15fc5e94369836a28121b1c28515150d665328c6d13050c7623984710f1d0c0e0b1820905e90a5e05b829684bf097c0e4401f8012007c08880aa83db07b418e42f1892612346c08cde826707e4099890a802b005410b42ed92ca0c0c1764277980230fc01082f104e609da035c06b12d90d3e08882888583121416043478b762f3c6ed8cc2867f0cfc1a3880882fb05f467643478946201a19ccad30afe2b5219bc4a505390ca624c83d3047e0f4218ec4050ed90c56258876086130f2442b425f84be0da2183c401082a1d4a182c5790afa2dba06ec5b301b90c0e1e8818507a50a5e1ab8ca5052e10942c883588603338430942fb826e182a17cc4350b3637141cb85c882fb1704674417b826e325c25c817d0fe605ea16ac56d16fd0b2e29c849c858316c467a427d801a37020d0c435055d037606e82b481b716742e685cf04fa036c0d088c2855300346624071894e01c208ac0bd022909f605e827c822f045c2d0405f8052017a0f6c0e103d90a6e02783e280b3051402c4297890a1e8a149c7790891047e08f8730851702f46a54289817a0a6a132c0bd0611094605e830483e702f418341df8b9a077a0ebc0bd07d906ce05e84c6800702f400141af817a0a220a4c45d029106b626181ae832f16c44d44187817a3642038c6cb00e105f609d832882f71b2c3564157805a055a0b8c5db0a3104ce2d881b2810712e4041413180262aaa096c4d909b5025e2308096823706b40eb40d58406036c2e440bd802602f4098830107f102f605e811f01f205ea05ec0bd0c0e04c205ec13106020c0c0bd861d113600a417d83851b16035405e832f1559035620c80290f32206c2398132817b04c4145847b1b8a10d418182fb028616cc06a8081017a156c2f283971c220acc51b81710e460aa41d9812c817b04c421a85b31b8a11ec05e8081072e169a05ec1310b661b3421a847b017a0a2c08d855b0bd60acc0b782a882f704c425283010ff905be1d5841b198e3664441416d921e00a440c41518fb200a443c414d86220c72098c0130cca04c447a414b90ee00a43ea41318cca004c341412d8b661b3406a8cc481f300a46c540f7893e198a06ec43508f623ba063c013112d022600680da8103168c374406180260fca02fc05f0f0e0ae43c4405f85820b1440640538b6604ec159404d8c82061a021cb5d174a15ec5d140138c1a004c03080c70991004e02986090c1a017c3088013008601841838081009a322427c404d899200a404484d10daa1b4c254804d108d022601487d901ba159a040c0610052010c00987970f0e1e0439c879904ba0c541c5878880a7183430480610086004c02f808900a60be407c88a909922bdc01484d10da6013602685aa80a71844009805309020184014804300be016c04080f7063613440148759103631f4160814a81ef120425980f70b3e02f423a408980a60184021801300be016c04482f901f222a401484d10eb2211c3fa881b08de0b04098815104a103e6014816d0fb10226030805300be139406c842d011211bc188805b18fa195432c8c91195a17d4227814c810300a43eb87d90be61f3412e8197189205ea026c481005a10d40af84b30d0e04b40a48475009a020207bc5b302861b3454a84350d2e331206cc0290ff5010e304805300c2010c014880b02d216f2021c06100860294063c6d10b150296284806080a7018401480130f09010e03080290026017c02d860d0902036406380431096014c3ab883f062e209405288b08087018401485f9005203dc12e8043095a207a07bc0290b51031e0308611002600a40b4860d0902036462480c705f218b4311880a818f00a419c80f700521d4c12e80c681ef00a462785410eb1036601487970f321ce4256816f0f2231243c940a584a61034052833d0c3e03e2009c60d0025031e01483471041004e0308013099237342c5401380c2004c014858b1011004e3048012818b00a43fb40138c22004c183806100be03dc06c80c7018a))))) (q (q (q (ReplayFast.packedGroup 6 0x346e2800f066e362c1fc40db893e20c2040c0bd0b3a17bc66e8d9d1a5e03f405783a902f1016622884390a0d00fe195896a801f37140c48013084e12f46e6896b08a2115422c8c97001e00fc27b85e70bc6069c0408453036226540ba806700b20caa040c4f7034e157c22c8c9708ae06244b5849902f2033452a857304d606d409282f506d20caa01fc00f084e004c6ce854f0bdd003e28485b4801b062425c8c17086a3434309859b081600340078017075e05744ca82fb093a178c1c7816f07f60aa435e8569033602041f581bb0656036c01f81d5073e129418e84bb063619d440541d5947e2ddc59d81d50df900fe15f802910161e14163803e81b70cac2b480db16ba2d9428a82be81b70cac1cf84a506362e9c2b88ba4801b305c686840b0c2613f40c484b907520a9c006836b0b16151c1348081051e036c0ef828b036a150c1bb83ee86d7102c2cd8509016e0dac617828b0c7900362cd840b09fa06241e482a906d618f405e828b030e00342e4436b8022066c3148d6c855310d41de89950792102c0c484b90b16151c145808101b50a9e0c483a9182e3434309843509fa12e41548a550b1606a40ad81110a1216640ef84cb07de022415385a3077a0b5616a836b0af60e122d1cd0d0c26166c20c80b70a1212e42db85e5042e0922265c4cb075a0b0a1f7c4a707dd1636289819689a3162c1e841b1897216340c48a5509a200f41e941878b5a16c412081b10bdd020634385a308f610d40a18081001a36040c3421984321cda1fbc21918810c0e18183f68b7b1ae41fb43df87be0fda14bc29707ed16ee10c871e86b308641ac427784ee0fda2dac8eb07ed0ca619483f68b5736341fb40b181620fda184c30907ed0d261a483f6889b086422645a98432256208fc219023d136e26d83f689b313641fb41cd843207320a9c21902a5169e50683f68b4b08646f0401984320062149c2190525168610c86be8b3f086469242118432084207dc21901f516666d083f68497092c1fb435584320d522cbc2191821165610c8ca28b2708646264591843234f22c7c2190c550a5610c82948b17086468445899a9e0fda2c3c2191ad114de10c85368b03086470945799c3a0fda2b9c2191ad50e6e10c839a8adb086468c456798aa0fda2afc21913bd157610c8a2a840b086410242d385a60fda2adc2191399155e10c88c48aa708644af4551843226ca2a7c2191345153610c8c6e8a970864607454784321a2a0d8c1b107ed15162a383f68a8308645ee423f847e0fda0cec19d07ed06ae10c81aa847708ec1fb42fd85fa0fda118c23107ed08e611c83f6817302e41fb423384660fda117c22f07ed082e10583f6841b08341fb419b83360fda0d3c219034d069610c81a4841f086410740c18432030210ac2190429093612683f6848f091c1fb45278a9a0fda28cc54b07ed067e0cf83f68487090c1fb450f8432154a132c21904c9094610c8250815b02b41fb40b381660fda104c20907ed14366f583f68a13153c1fb40b7816e0fda283c0890a03129c2e444f99302278410d89b089e72b5c54682291555139635d8bfe85e314d40cb400d801a0bc21efc00d07bd0a5e006829684ef003413b42fb801a0bea058c00d016113760068dac81b7003406d40d5801a03520b7c00d02dd0d2600683488157003405543e7801a0f9a0c0c00d0301136e0068dd689b300345144149801a0522268c00d1105129e0068c8a890700346cf4069801a01a21d4c00d1a29063e006818e86c30034713406d801a01b21a9c00d15010c560068cb0830f00340c340cf801a033a0dcc00d03710b4e006886c827f003409f42c3801a34a215bc00d187d0ab600683a884bf00342af4241801a337a11ec00d0b2508de006859883af003465f41b5801a2fa20d8c00d0a89065e00684dc82d7114422f8158828b04d462341338026255a07bc5eb0009028e23484590b490176497893107fe24e2010c5af1aad001605e8005024e122433e80130042003405e8005024e1cd4161867d04ca08f411b81f3085a004c24181990b92075c2798587014618143728c75187e00b4100868f03920172051c1f3017a004c192813304be017600d87e7093e1fa200dc013005203dc44f40058cfa004c00284b70c25001600d82c30cfa004c00280218b5e184a002c00d08f610d433e8265047a08dc12081f3017a10b400985c90b2211043098353033228a400282d3064a180c193849d055e097c1df83af004208040fc89b9056d008621a80bd141e144c1b7837701be01740108119010a040c0d8844280bb00b408e810502d606c418a4005817a066421a86050a1e14342b081f908da043402e8bdb040e1b940b18021000a04740a3405d821a02f42dd87f1028a189c09180df005a040c0d88aa91442388412b805c8037003423d8435058619f4132823d048208640f980bd085a004c30984b7033216bc2e4859108820d4c51480a3064a33cc0da850f032e158416c826d039207e42dd813b028a12743138123077e037c016810b02421d7c12b801a836b0ab40da81bc86a712dc4ea82d306c1028e21a825f13ce3324051425f838a097a051c43501460084008810d02322fac0fc877a814704741a9877a80430034216812300420ddc05142c3801a129c2828529058610b4275870109b90b0e00684a70a0a) (ReplayFast.packedGroup 6 0x9e400881131ac1032e0f8826d056a04ec1a0404f896e034c1c7811308d2117c05e842d04f2013c1f383b3138d013e234842d035a013c52a81c10196271a0e0c12f15622b743608ac5066a1d9a069c0bd01a637fc23683f11a3e06b608280e30be601c43b3415780a600840e040538cfa014c0f98225045e004c30982070731014e05e80391c2e07c411280f7045e2a7c33e842d0bd217942e385c11aa6181c291808900a6055c25c8d411b7e3524202812680a710b4029801f0681055e05e842d0072385c6a980890a460bf407b822f153e06c4196804d0e3a1c3c2b8857d02ae036c5e44157845e03dc01c82fd065a01340ab81b10e3a1c3c2be80bd1b7e08ec0098533035a305c39383d70a6212d42158a08835b0bf4026832d023210b40ac806b09c2119452a85b70126136c1ad4157817a36fc6a48127035a264c298411b8a46305a06dc42d0026148c0448e0f0a7610aa04fc2a902ad006e33e801b09de13b427584f1098a130400985c70b82148406d811b03fa027c25282d083fb13c427681e5830606c208dc0bd01d628446e281270e6a06fc02940db898a06c405e8013023609a40f280eb1422371436c81fd04b2036a0f2c11b04d206c404f83330db1027e04f82cf05ae04ec15a82e103660b2208dc1b1017a004c0e386131b8a049c08d817b07061b620e3c607068e07ca0e0c60701d5060e0f2838515260a04146409f817a027c508411b94220b3416b82e0813f0b5c62982e0803719f40d884ed09e202f42628bdb098e1b6427784eb0982171c2e085210a3e0aec08d839f0e1a027c2be81570382138c0e38b8d0306049c114801b0fc108a6216802904ae0d8413441838452060c31a8667087a3714190853d111622820e3c01305a210b40d88285075e0a845d64157854e27aa04fc4c70db2071c271809f0c72311208dc1b10db20aec26380bd135e2c740e084e3063e046c6e3841d09ca055c1bc85710afa2c7c11a84de863f06c418f842d00260b442be844f075e0a86014825704d21f7c1b082a1192a1e0a1d7c01305b50aee263838505520a3415d81c1050200a42f68afa873f2eac1428b8a80cb0cb40268064853b0a7441843998026053444b438f885a076c069819708be04521c2c28705060c7a010c2cf00410dde4dc83fc86d7026460642d1913e00a43f4416f85a20b5c0b7429197ea0a421b4c5d10a6d0d8e2f085dc85b70b6c44f435b8cfa110a1a9c3b703610d2626a80bd131d0cce12c87fc83fb32ec0fe421d930225a410e89e08647102420a8750863f0a3458843078abe13420e6cc21039a15542f183c6855b365c26e82ac85470a8c183840310850c7621d810f18610b965f3831f075103c622980f10b910a8e1838754817702ec0468bdf041f178c0e640c38ae60b942b985810186083a062c0c5101d0a7e15183db053d0c4e216835280b310b402c4303885a140217dc32708e9007e00b801e85ef27c412142f19b7a0912002c00503610b1e0c682c685c70bf418142e18442091a121ca6704850b260e282e2849b0b840d84149864615e2079c519069103c6231814881db2994126400b800e002c004835a81d3011c18b40e581ca03a452580f314f503a60768e2881cf1b145588a7d01d2289a071c0e3144e0b240738a1c81c7038c07842ef95560c4c52d42dd8a120f6216dc4a50fc10b261648707144d0b2638384d6858f141417842c18b6611fa15ec57307a905be16d816e8567164c082428d95120a1c1408ac084370a0414384b315b60a3401986d90452086c5cb8b4d061a0bbc63582dd078d0a361408287051a2d6a154c2a9050e0a044f742a993820a0c4d542a793f20a144d7428d844e11c2063c14d0cfa031a145c013094a0fe2131c42f13250536014828a81eb33fc020408586f60212075c67d03e5039e07680e71431038e07580e281e3293c07a80f08297098c1cc814d00e2218a053c0a717b104be00984ab00e204bc0a5428b80e21f22134c7c700e21f8207bc0f70361092e35384c683cb2b341b18aba838707940e14235896a2f420efcae9158a0a1c54741bb95ca03fc49240e59562297c0728a7c82d3124c6ff82f6825f1054207875c81f3102420083e301f1017602e8029010103e620484011265037605e8587098608d2038c0dd00e20b24199860703e50376014880b00e20b2419981f302d20cbc18781b119a238f414185e915c101c6038806081a73804159407180e2034c30384c881a701c4014880901b200a417e82531636202a038c0d300e1014609d85b3056a122463380dd0e6a0142069c5df0666004c1fa4071825e03640698029101601c407c412f837612fa069c0d300260fcc25184c905fa06c425782c5025e11cc14640d3866607cc069860716a9034e014878b01a606c20eac11914a906ee63d81b1817a06c433e88bc83630ccc05e82a281c71c1c52780e314d506964918029104505d627b850e82e3017c3c6880f057a20520b7c1710421059e27b83f6824b0f641e984f7075a143a006c67d001903f601c896a8103003c42183ff1071003e2078401106d003601c800f001a109424280fd024a1674040854700fa341a040c425024a16740c480810dd613dc0d341258b16059c0d240fd884a062425c8509049616642de838f09fa12441d683a9094e0b041cb856305a9003e3688612801b)) (q (ReplayFast.packedGroup 6 0x10a01fc337004a00fc11782fd0c1e17ac2f285e9000a06c405e860700a60c6c03b8a35009e09d436c857b0e3901de3078607004a0bf4029832a80c3120c0fd4053807e050c01282fd0e4217ac002827a809f12e421d815b059500fe01f860f00260a7401f84a500a500fe01282fd0c1e06c4014803f0c0e013c1ad805f00c201dc3cc4061804a0bf4303835b0a2a018203bc2c508e61122030c5eb000a09740b28e0680bf00a400981a510921e541888352809f013c01f8607004a0bf430785eb000a02cc05b8071085a0594030805f02a201dc185896a80bf01c4014842d00be0c2c188896b0f99017e02f85f680ef00a40d887991082102464a405f805206c434f8cbd09420cec1628790807f181c02785e9000a01dc160802505fa00a4038860f02a2017c18d803f01160d6a01fc02505fa183c216803e80ef00a401282fd0ff6013c2f48005058201c401481b100ee380c3e540778622017c01282fd0c1e10b4045835b007f02cc01f405f8052009417e860f0bd200140d88013034a21241608cd702d9013e307801307f2181c03285eb004a091c03b860f004a0bf402785e9000a02f43748126809f00a405e805f0636013c04b881b06a61e2204bc17f036101de014802505fa183c2f4800505820c6c045807706b5022e01481b104ba0cf432a865d1922327c6f284470bea209c357881a808700a418d807103620cb43e582b9008501de00285e90582009417e860f085a0cac07e814c80cb014c009860f110d014e30787fc809f00a4027402580ca014c2f580bd004a074c2a0807680cb183c12885e500a60194012808b12f225ec0b7408b80a60374012407780a2084a032c0530446183c2f5825100ee014c11185eb0e4a019430782510bca17a40d881b302de2684142898880ef0b5c39240658c1e0944029822d032217ac2f4824c80a7014c30785eb0bca17a40d880bd15e226744cd8a91050a2afc03b822117be0b34032854d04a210fc6bf40778c1e0b5c1284065817a0b340208c5280a717ac2f48ac915e202f42c581b105062afc01c811100890146313811f0e25013e409882718ee1e2a026c11d03a9008601a84f10355006e08d863c801b043c6d7400983ae1812002c5c70b8600340268021000a17ac2f2800905b20b5c17e8465019d002608980bd069604ec35e4005809a008408980090a46171c2e1800d0cfa006c0f98265000a0c4c16b82d9009e119422f842d05c2014402982d300ce01540fb40538362004c0294051836202dc1e0812f03bd013e16b8113085a04dc0a1814105c218fc16980b11c95008602680090b82171c2e1800d0cfa004c0278dd50c2607cc010800500a1014e097843303bd014616c851d017a01446ff8c8f014211b2028c2d7085a076c044811503660b82027c04d001217042e385c3001a19f400d80bd0bd6179402782fd00a2044464e86bd00a6387c0468099048d014e04e85230a3a02f4099806b1c7e11b41bc81a101e9014617e809d0a46147405e84b908da04445088c9d0d7a05ec028809702f10146028806b06f101460ae8375025a01dc0ac404f8266034c128404d8b8600340f240098b8e170c006867d036202f402880eb0c0e002408680cb0d7a04ec029827500ca01341c2828d05022cb2004c00d0b86014404e80eb0b82171c00d81b1017a013c04f8008809f022c00685c300a2027407586070bca19f407b801b017a036c0274133836226844bd82871319036e0d8832f029626d44f982871415013e50884cd0a4a134c2e085c702fa0be41cb838d0e261c9c166804e811700342e18051013a006c2e385c101d602f425c80098012022c0f58524813b06c405e824a811706c405e84cd1b02284426340098d7a049c004843b1b8a0be435b4053826e36da028c5c70b86003433e801b0026014c09986130bca02746ee808b059e0b6416b80bd01b610ec0b480510d79036e0458505022a1592045c2fd1aa60b1c04540cb827a04dc35e409d8cfa004c029861305fa179409985c3001a06c404e80cb01b60e1410d8b33166215c436c40db85fa032c069c2d705b2033e17080bd03660b3414a8dc4819706c415482d7019626ec1438a128197032c23789a481970a1c11189d8813b19f400685c300a604cc009861305fa027416b870a813b0bf40d880130db2064c12982da81171c2c0d883850dbd014e2e0867d00a6329c1cc40538c0e19f42e085c3001a006c3018053038e1a240af80bd04ca141404e816906a200141038247022210b416980b10116366a04ec3df05ae324a029c6030036181c002867d04ca17042e1800d096e02f402981db058e091c0288c530379014e34480bd033206c42dc818317b637fc1c589c706ee072a006c0bd001a1ad2027c3d9074211841b68d92801b014c112823b01ee08bc05e867d002607c40ce804f0a4602742e185c70b82184c2f282fd001a032c6d1812681970bf4065400d817a1a9c54f84b9028611b467b80bd153e10b40098da3182e034c1f280db04e20b9c006842b0766033a069c01307b2042c0f686c106b5032e09d8df2813b014c02782250cfa004c30982fd1aed013e112819d03e2014c11d822f017a2a7c33e801b085a055c28285ff0c06170c2e386070a4607cc16c804f019637fc0698273138e08d41f483e1013a295409c834081a737fc25b842d04be) (q (ReplayFast.packedGroup 6 0x28c03486930491030e010800f030a034204cc24b0052210a044c08304aa0d6a036c48b035e0c1a010c02101f204ac007854b01a50086067808301f215c410f84f1001e00840af806d058e14d42a785c104060862029c05306d21202007c077001e020202fc49b041d003e09082b3001e048404483c9084a090c02f8637013211340d581910702050a04cc14b02e60e040d2405f8242017c0f28265090214bc0dd80c2811334846d9826480bf109c3068d20801f04842c98105029e14bc2ca85e309d6155403283bf040e171c02f82150132093c11d851d00b20b0c0d7800f0375017e27582070a5e129c032824f0476022428e80d51aa6017c18a855d0375053e29785950bc6053c0a8821082430d6c03b81210b26020213cc36902dd03be07780ec84ef17ec24042758b9605ba139c57b01f104ae0958aec83ab036c06e838102e9030e06181d481cb041c072835a84e3032c605812e8207040c090835a845708ac068413f88b204fc622416984e215f42b7816884e303d42b8816c84db079c096422192c208842f18bde84d303d409d837d02f101c62ac807084cb04bc0dd81e5089901be037824284c70db412142618aa200941068a688373082c10481b884bf13fc10941958cfa0652075c67d01d5096633e826284af19f415540c58cfa03120b8c67d02e1094633e82be839719f40e541af8cfa06ba126c67d1ba9092e33e8938842719f446c41fb924a07ec11d40178a5e084c2c98007002e0982026c119009a02c460a4249821e34ea123c485169101ee03d824280ff01fc121424599ce090a0e4c1c90475036633e80d9119d029e33e80a6848711dc33e88d6847719f41c54235805600bc065422f8cfa0fe2032c54f025e0194065422d8cfa1ff2095c571025508ae2c180d281770224253847e800b001405d4229800a174a112c0050671025e002809681030014040421d800a0872111c0050521088600284f8830f00140c3421b800a162210bc0050a19081e002842083fb00141ac41f7800a09da0f9c00505d907b600285aa83d7001418441e5800a11aa0f1c00503c5077e0028cdc83b700142d341d9800a0bd20eac00506a9074e00282f6839700140ec418f800a063a0e3c0051c55052600281488383001469c41bd800a35720ddc00512a506d600286488367001453b41b1800a0bc20d6c00512d106ae0028a02834b00145004193800a2c920c8c00513fd05fe0028a7282f700145d84179800a2daa0bac00515a105ce00289fc82df00142f7416d800a2efa0b4c00516e505960028bc282bf001456c415d800a26c20acc0051651055e0028b2082a300144f0414f800a278a0a6c0051765052e002895a828700144ae4141800a0bca09ec005148904ee0028b6e823b001458340f5800a2db2076c00514b502760028a9880db0014550405d800a05d431b852b0a5a1c5c10e849c80a314fc07c4033813a0862007c03900a2156a001c67d01ea16741a78005048610b4002811d01ea046c00183cd0c1a178c01980ed14aa0a4c02e87688007150c2a484a7079e37141e685e30b3a000c007851b036a34ec019843917be01b209cc005177503d60028243000a091400280f5016a04742a485e7079e139c27c81cd021e011207ac11d0236178c07a4137800a2b4a07ac00501ea090a099c005025e0f34122412f800a090a096c0051585047e002898e823b0014284824481fb04fc1584063800a2dc40e280fd14922e7c0f481cf1782018c5a240fd800a03f45b8411b800a091208ac553046103f60f38b9e81f3001456b4077800a01da07bc00514e903d600284e709f2167a076c005011e023427384f9078d03ae00285b708a606bc2dd84e681bb001456a40db800a288a069c005063103460028764819f001427940cb800a03b2063c005049102f66188c2c814f0ccc3ed4027804e029a05dc4cd098a090428640a18a5e143a04fc09f03ba1c5204fcb6303c22c3204ec4c30b51025e1828bbb0af62db2045c03509ee02ea041c0051555020652d8d3f155501de56b8aab0456296a03ac28f1bbd01c65168ce7182d019629785e70ad9018600282ee80bf126c247849505d2165a029c5d70a6d001633e8004809f1bd409340418c4e01043894043809a11f4035403f805e157a002c005018d009610b856b0ba9004e563857b1591003e24285c88017116c21c858c800b001400980250c2625c407540058516004c01286130b5e00fc05e800500a611640a1813d0282002c075826502e2329c00785af194e17245628dcb07d218c2007cd51017a10b406480d1138e0bec11781bb00c20e2a005c0530516004c0128613000a05dc0b9845f08b216bc05e842d002603ac1328199194e03dc007800b01a2013c040400b87f61d54151840d08260ab41f6800b1071003e13280f7097210b420a8043132e003c3b584a90ead003e1fd80d112d6002c00740438026017c068804280bf0a8c0d0832280a7004c0128613196603aa027c0c901d610b422f83a900ea159c041403f804a013c155803e809f12c401f4043885a004c02e829701f100fe3fe80710f920094075801306010096303803f066e009417e860f0362010c032807100be1f343c087d9058a053a021c337004a0bf430785e9000a06c4021881d106a335c1608814808700fc01282fd0c1e17ac2f480050582) (ReplayFast.packedGroup 6 0x183407083ab07ae1cd4058843b001a0aba04dc25d0459022623d814b0b3632841e580c680ef052c00580b7018d01be0e0809b000602fc0a5842d00ee055c0a881d9093205840548a5513ae02d403780c70796170c04440778c0e01da057c10d025101de08f807701a6052c21680e5000601b408f8077184a034c0a581cb015e031c1e5808901cf01fc09340778006052c216800500ee054c05085cf01ce173c005842d033e141a073c14b000602a40d48e1709821c12072c2370ad2383a06dc14b0195034e2e785cb032902fe05f859b02960b3403a80ca819f052c00580c1816e032a05fc14b044502ce0b480f8815b024423f40a1892e05ba04fc413026d027627b80a10465021627b83c90056372203dc3c906c9018e04180ef01b5015e28286a280ab01f4085404b882208ba024c23b006b020c136804b03c6071406d805700aa046c06384f1006a04041ee808504b601244c2817c806b00d402a8062806b00d4041857d1536073c5624055838a01542c180ac80af00d417f40558106078c06d804b025e2a7c0d7802f040e13ac01a81c504b6015c02a83b10a0a14a404280e50d4608f40cb84a7008e030403d846d013a044c1338a550192051a02ac03500ae078c06d81c500aa027c0e78a9d0aee2a6a04fcd731595015605f808500aa1a8a02bc09f12f901560f1804b025e2a7c0d7802f00ae015204ec20709d61414294819719261c02025c04b01b600d404e81d10105012e02580ad806a071a047c08f1099012e01a8085009625f44c2809f839e262a042c5c703c5012e0f181c5005e2a7c27881af00960154351805782aa360202ac1e3038a02142e0841c8097078c54f81af038a045401784f1017e0394074810d03c607140be403583c601540f1850b038a309c0f1810301ce012c05981c50f4213c42d480350a161a8c12d809b01a602b40d7818b038a015c2e0809e8167078c0258985130e112a02ac50b038a140a025c1e30a1607140258a87155207842818a1e8097078c28581c50096015428180e680ab0e8c0f1404b83c6015408d84eb025e07140d2850b0316012c351825b01a6026c05680b30b8218e402b809f827e273a02bc95103ce262a02ac1e30a1607147168055020603940e680be80ab027c0678239038a078c28589550a0606fc0c381b100aa015c2618b2712a207744bc409f83c6033c105808f04b604242768239029203ac0e281e30a16033c2818239016e097c29e809f01b5042628581c50a0618bc21c86390775039e0738108819f078c067852f02e9078e041812d03d203720e6c0cb09d61a8a0e4c0af08d907060788dc4837b002c05b81788287026c131812081c303840a1410b82160d6a083c10706b50426084835a81c7038c1ad40d381a60d6a03ec07d06b501ee03d835a816f02dc1ad41bb884e0d6a0dcc41b06b503fe07f835a820304041ad407380e60d6a033c06706b50336066835a819303241ad40ad815a0d6a059c0b306b506ae16f81b880bb002c02e41a788c224fa092c1850249005e0c68016817710b405d41a5845602020cac58506c5007e0c682e4803b007400f419182960702019c033046100160058004830f065412c40a1801602820c2c00b05b9059e005816682ff002c10d417982960f520bac00b0b29058e005850e82af002c20c41538016085a0a8c00b05c5053e005858e8297002c284414386f610c2095c37b06cd04861d38242823f105c12141058726090a079c395048503c61ab824281c7109412140d3883e090a03ec07d048503061c88242817f0e7412140b586e2090a057c36f0485026e2428242812f10b40cb40918a46090a045c24308520d6a03cc07906b501de005850904e901b6211824280d3025c07c402b945a166c015803d00d234b431e406989fa00ac60c818900160a3c034816f030e146c0794069983200ac27e818900d100ae0c484fd145a306423c802a80cb038c029c10506b500ae005859b030e172200cc0c7062e040a005c00b00ee003c0058235003207f4306800b005605bc02980d28057003c00582350b3a0e6a005c091040a01b4015800f0ba2022c01f84f7035e02bc005821d19920ed42aa400b82c600fc0d784f7005e069c0f782070a5e026c24e845d0016164403280f0815f054c048c02b0101022e015826480db00ac048800e80570614007802b003202bc00183cd00da0d2404540af803202fa048c55704c902360bf8157044e05e2034c51b0481006600c80d3003201a404689b7019d0236048801900d20234057859d04f1024600c80d2811b01a405a8019015e02440468278812301a400c811b0a9e162c0b7811f1b3902361cd80ce803301a404680af02a602340348549015e003c01581010032000c2c1806d090610ec08781cc811b01a4007802b01820c3411085571b0e06bc04680910bc6179c5ef84530d410066090801880d301dc030812b00d20202095c1af0ab904860c4818d0005047e080800e81d7095c40440d5890e090a068c1bd03ed030e10081e30475028e0fc81c880d3047c2264053811e014a02fcc63090100a61ae802904a10086249848d00bd003e007802100d200dc1e784f506620064060830d011a024469085a1048203aa044c3a5048501a6010800f0186361c0d784f7006a062404480db02ea047c0e6849b0b4a0f3409b837f0486)))) (q (q (ReplayFast.packedGroup 6 0x8401e85270a8a001401a8023025e006419488f30282002406c8043016a006413480a7033601e4044806f0c4a0a7a011c05b040e008401e85270a8a075c002810704c2011c04a8d5700461584068802d80e60122010c00500b600d402a8017025e13dc0b380211119005e297809d02ea01a401d400580b600d43018609005a0014007801b0166155c00b812e800b0014036402d8c0618042fe84b700e200b400d805b025e006402885c30b8e00dc0268d1b01bd013602d812f0032014401b8329007a014c6fc802f03ea0132016c05b007a027403a85c30b8e041c01680951816037c16f8037051236fa03ac05b00ee00f404e8207006a01d426c807b0a22028a03dc05b0a2637440834075887201d423685c51aa60a9405140778536041a03ac439099a115401b80d680e3016c01e86030bfa081c6f78d0f06e61364038809d18160b7c5e78d530386170c051407180b600f41038d0f06e6136409780190652068400d85c300ea354a02ac0c7057a00f201ac05b006a015411d405f890206f4001814b0b3a0282025c407138e141416384cf00960f6202dc0b700be016a036c06501e9017e09b80b700be03ec007405f87fe103c05b800b01d614fc02f80f9029e37bc378809880bf02dc005805f079e00ca02fc0b700ca09a402f406584a602d202fc0b700b7012403e800e80a312441e9404d840e074c52a826b09b204346c0403d807a0f62025c01905c100161ff8004805b25fc0168052808714140fa86a2807703dc046837d036500de20e8c6100a5000600081a30c3100ae0158019020a03cc061402b807600dc015803b008627ec01b8019019604040614043803207aa015c01903d600aa01ec019019500de27a807a8057032c08d8037011d0076065811b04f6040467c81fa803313f401e8019003a00ac1b281bb009602d2015c01d003202a4015806d011603ac021804b84ba04c2021c4ad04250076038801880370144114857f0aee059200cc019015200ac2404019808600f427e8247015218f42d78199096e007400c85c91a5a024400d809f1ada368c05b831d1926025a021c01d0b860894041401d8152006400e809b025900a60c7820903560c9407e401d803200f427e80a90056091c2d9863d003a170c06e80830af615d407c808502bd007602f81f1003a048a00cc02901520064025814517e100a6054863d00b600a41e583c9003200ac1a481890156006c0638481049a06641b58042805300a427e803d00ee02a431e804d00fe0244056846702410136054863d00b6019427e803d00ee0624095806b00990196014801900b602a427e803d00ee00ac1a48189047e15141e184a701562a7c126848100ca31840cc827d093900a627e803d00ee02a4015863d06920624014823f088204ac00d87351c0a01fc090858500ca118413e80bc80530d0c054863d00b600a427e803d00ee00ac1a480f100fe02447028143024216142308129021e314416a8c05018d006602d8245003230e204bc029012e0f5200cc05b09fa00f409580a90c7a01dc1e483cb0882062408c804300d600640fa80c7041a0c0a04bc3ad012d016e054863d09fa00f41b2805a81573194240405b80fe02446a18bfd08fd00ae001802a809702a427e803d0c7a0d3402d807900fe0d9402583fb079208bc69b86770cda02ac1398082809701e403f804b026d005600a80c681570e1c22283888153066c0244027866e009a053c337014d026e19b817080030cdc0004089866e1e12037c3370f9101a627a816280a308a409c857502d900ce02880ea805302cc2828068801b0cdc04d4005881e0262001c33700520314001814b001610b401980b7001a00140a982230b9e01bc093809f038101be05d819f030500360058033017236fc01480030c0e052c2cd85e10b8a16fc2e18127001a02bc157806f07a2122c23681a705a901be1e28343093a01fc23081208067000c0a5842d032206140bc8713024e1cd401d849109160eb4050848914aa08dc2df8343026a0722014c337018a000c303814b085a00cc0c8818519e21c4c39a863d00762954088802880670cdc0628003029600cc0a9822300de3672019c337001602e46df80c50c0e166c2f08b2b059a00341578028800700cc0018c25066e033c001823b018a00cc05f860704b6170c014811f00c7145c09d40038066166c001800b0bc2170c306812701b602dc05c800d1b7e080415780e100fd00a601485690369000e01980030296002c216823109f60d240ce806301c602242cd812b07ae356c24583ad0b8a170c11b81ff036e310c0868a548113018c071800b033a00cc27d8003046201e40f78337006602fc0a5842d0b3604ac6ad85bf015605c409640638016000c1188033029602241eb83ab00c6166c30680e101cd018e001800b0462018a044c03308820d0c623812701e604345f8407781aa11f4095404181ae11b2019c003008201dc0ab80330c7a05fa03bc337017e060c062406f8c7a060a020c1530b9e1234249814b03be055c21680050006005438980410c4e0d7c05d4003801610b4001808900ee00140a985cf00de067c05440b5866e08b2054c0bb024d01be0a5800300ee0284054806f001606a470b863d0db602dc11d851704b604ea03bc14b0016076c00184fb011201bc005819d025601dc0a5842d0bc2) (ReplayFast.packedGroup 4 0x40c6ad809319f500262748026800f001400381bb02960cfa003c0090016005401c8e1709aa0014003802b0372038c28e85c30b8e17041268045002204340204015800e02a4005c007018100260028003800e00ac05b817f0b3a000a003c0050376002c19f4005800a1bc402f400580b6001425b8207000e041c08580cd019200c452a83a90876056c659801504e2017400c400780b6081c1ec8035003604bc00b852711e614bc01081d7000a007c0038025001200b401b4009825e081c29781d7000e00940048053198601cc2dc80570145007e02d820707b200d400d812f002e149c479852f004200240eb8005003e098408b804b19f2028a00fc02100b6006c097801f0009008602d803507b2006c0978017000a0c9c0f681068037016c02883d909ee0084011805b000a042c0bb84b70c06006c0fa85c702f9008e02d81068043016c01e83d9013a00141038021005e008c01d403d824a0ca201dcdf90301008e02380c91b2e2952010c05b0215001602d8035000a00840118053006e03640f68019016a01bc187813d029a0dfc0bd4037840e00f4293854503ae175c6ab803703e600ec1948233028100ee09780c300ae0b1c1378b00806f175c103803d0a4e15140eb8d57096e0f0c00c812f018610dc16382eb0b86354a011c05b040e)) (q (ReplayFast.packedGroup 3 0x27940438009068a066413f8013000203b2009c193023a15d413b8158801305740b98009035900460c684b70bae0824002806700e60adc52a843b19f5003e0038005001e038a005c007000a038c005800f814e018c11d400b81d60014005819b00ca14fc55a83cd013a0202005c00f006606740cf800b0b5e062405b80050056031c00383d70a7200a404d80131551003e0cc800b096e00141e684f7001e040c01f802f0a8a00446998058801f001427b83c9001603fc007819d009e00140cc84b71a6600466a48cfa801716bc0c484b7000e0014071807917e211fc0b5848900d604d41a1854f00720a640588a550332) (q (ReplayFast.packedGroup 1 0x400680828003001400180050376120400380050372002c00e83cd00c2003c00281bb01c6001c00581b9026600741e483cd03aa071425b83b90022) (ReplayFast.packedGroup 0 0x8003045d000605284ad0001000e250800184be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18501 : (runProg 6 (evenMask 217) (s18501,get4 s18501 0) p18501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h46 h56 h64 h74 h78 h80 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z6582 u30 30),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u56 Z2057 56),(R u128 Z3244 128)⟩,⟨⟨Z189,(R (R Z5328 u23 23) u87 87),Z189,Z189⟩,⟨Z1309,(R Z7112 u88 88),Z1309,Z1309⟩,(R u124 (R u107 Z2274 107) 124),Z3800⟩,⟨⟨Z392,Z5646,Z392,Z392⟩,⟨Z1558,Z7421,Z1558,Z1558⟩,(R u49 Z2579 49),Z4476⟩,⟨⟨Z776,(R (R Z6242 u16 16) u80 80),Z776,Z776⟩,⟨Z1853,(R Z7678 u88 88),Z1853,Z1853⟩,(R (R u56 Z2864 56) u64 64),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5141 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R (R (R Z6769 u16 16) u80 80) u92 92),Z1101,Z1101⟩,Z2084,Z3434⟩,⟨⟨Z261,Z5380,Z261,Z261⟩,⟨Z1371,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1371,Z1371⟩,(R u46 (R u45 Z2331 45) 46),Z3976⟩,⟨⟨(R u74 Z505 74),Z5707,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1601,(R Z7454 u30 30),Z1601,Z1601⟩,(R u124 Z2669 124),Z4584⟩,⟨⟨Z924,(R (R Z6288 u16 16) u80 80),Z924,Z924⟩,⟨Z1885,(R (R Z7738 u30 30) u92 92),Z1885,Z1885⟩,(R u124 Z2987 124),Z4942⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5171 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z6839 u30 30) u92 92),Z1141,Z1141⟩,(R u74 Z2201 74),Z3517⟩,⟨⟨(R Z298 u78 78),(R (R Z5519 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1419,(R (R Z7351 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2506 113),(R Z4124 u78 78)⟩,⟨⟨(R u107 Z556 107),Z5809,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7526 u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u56 Z2750 56),(R Z4752 u78 78)⟩,⟨⟨Z986,Z6344,Z986,Z986⟩,⟨Z1973,(R Z7787 u30 30),Z1973,Z1973⟩,(R u128 (R u124 Z3083 124) 128),Z5042⟩⟩,⟨⟨⟨Z161,(R (R Z5233 u23 23) u87 87),Z161,Z161⟩,⟨Z1254,(R (R Z6928 u16 16) u80 80),Z1254,Z1254⟩,(R u107 Z2235 107),Z3620⟩,⟨⟨Z353,(R (R Z5550 u23 23) u87 87),Z353,Z353⟩,⟨Z1504,(R (R Z7375 u16 16) u80 80),Z1504,Z1504⟩,(R u49 Z2526 49),Z4284⟩,⟨⟨(R u109 Z663 109),Z6012,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1775,(R (R Z7647 u88 88) u92 92),Z1775,Z1775⟩,Z2830,Z4797⟩,⟨⟨Z1003,(R (R Z6458 u30 30) u88 88),Z1003,Z1003⟩,Z2025,(R u128 Z3185 128),(R Z5078 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z6608,Z1076,Z1076⟩,(R u56 Z2063 56),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u1 Z206 1),(R (R Z5335 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1338,(R (R Z7296 u16 16) u80 80),Z1338,Z1338⟩,(R u124 (R u107 Z2278 107) 124),Z3847⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5661,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1571 u78 78),(R Z7428 u88 88),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u113 Z2604 113),Z4494⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6252 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,(R Z7689 u92 92),Z1863,Z1863⟩,(R u113 Z2937 113),(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5148 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z6776 u16 16) u80 80),Z1108,Z1108⟩,Z2093,Z3464⟩,⟨⟨Z271,(R (R Z5422 u23 23) u87 87),Z271,Z271⟩,⟨Z1403,(R (R (R (R Z7333 u16 16) u80 80) u88 88) u92 92),Z1403,Z1403⟩,(R u46 (R u45 Z2335 45) 46),Z4012⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z5738,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1617,(R Z7458 u30 30),Z1617,Z1617⟩,(R u113 Z2708 113),Z4670⟩,⟨⟨Z933,Z6306,Z933,Z933⟩,⟨Z1889,(R Z7746 u92 92),Z1889,Z1889⟩,Z2997,Z4964⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5186 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R Z6852 u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2214 43),Z3547⟩,⟨⟨Z328,(R (R Z5527 u23 23) u87 87),Z328,Z328⟩,⟨Z1466,(R (R (R Z7358 u16 16) u80 80) u92 92),Z1466,Z1466⟩,(R u113 Z2510 113),(R Z4160 u78 78)⟩,⟨⟨Z565,Z5831,Z565,Z565⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7569 u30 30) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2777,(R Z4756 u78 78)⟩,⟨⟨Z991,(R Z6368 u30 30),Z991,Z991⟩,⟨Z1981,Z7805,Z1981,Z1981⟩,(R u124 (R Z3102 u92 92) 124),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z174,Z5248,Z174,Z174⟩,⟨Z1287,(R (R Z6973 u30 30) u88 88),Z1287,Z1287⟩,(R u107 Z2239 107),Z3641⟩,⟨⟨Z359,(R (R Z5560 u23 23) u87 87),Z359,Z359⟩,⟨Z1509,(R (R Z7386 u16 16) u80 80),Z1509,Z1509⟩,(R u49 Z2532 49),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z724,(R Z6066 u30 30),Z724,Z724⟩,⟨Z1782,(R (R Z7652 u30 30) u88 88),Z1782,Z1782⟩,(R (R Z2837 u87 87) u120 120),(R (R Z4817 u23 23) u87 87)⟩,⟨⟨Z1007,(R Z6494 u92 92),Z1007,Z1007⟩,Z2032,(R u128 Z3197 128),(R Z5083 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5119 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1090 u87 87),Z6684,(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2067,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u65 Z227 65),Z5350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u74 Z1343 74),(R (R Z7303 u16 16) u80 80),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u109 Z2322 109),Z3868⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5671,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1576,(R Z7434 u92 92),Z1576,Z1576⟩,(R u113 Z2617 113),Z4516⟩,⟨⟨Z883,(R (R (R Z6260 u16 16) u30 30) u80 80),Z883,Z883⟩,⟨Z1873,(R Z7697 u30 30),Z1873,Z1873⟩,(R u124 Z2975 124),(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5152 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R Z6784 u30 30),Z1127,Z1127⟩,(R Z2100 u120 120),Z3489⟩,⟨⟨Z283,(R (R Z5429 u23 23) u87 87),Z283,Z283⟩,⟨(R Z1409 u92 92),(R (R (R Z7337 u16 16) u80 80) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u46 (R u45 Z2339 45) 46),(R Z4052 u78 78)⟩,⟨⟨(R u43 Z522 43),Z5756,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1623 u87 87),Z7484,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2718 113),Z4704⟩,⟨⟨(R Z959 u23 23),(R Z6314 u30 30),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),(R Z7769 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u124 (R u107 Z3033 107) 124),(R (R Z4977 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5203,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1215,(R (R Z6917 u16 16) u80 80),Z1215,Z1215⟩,(R u107 Z2226 107),Z3595⟩,⟨⟨Z335,(R (R Z5537 u23 23) u87 87),Z335,Z335⟩,⟨Z1494,(R (R (R Z7363 u16 16) u30 30) u80 80),Z1494,Z1494⟩,(R u113 Z2514 113),(R Z4184 u78 78)⟩,⟨⟨(R Z590 u16 16),(R (R Z5966 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1754,(R Z7599 u30 30),Z1754,Z1754⟩,(R Z2781 u120 120),(R Z4760 u78 78)⟩,⟨⟨Z995,(R Z6416 u30 30),Z995,Z995⟩,⟨(R Z1990 u110 110),Z7834,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u109 Z3141 109),(R Z5066 u78 78)⟩⟩,⟨⟨⟨Z178,Z5263,Z178,Z178⟩,⟨Z1296,(R Z6999 u92 92),Z1296,Z1296⟩,(R u43 Z2247 43),Z3684⟩,⟨⟨Z366,(R (R Z5572 u23 23) u87 87),Z366,Z366⟩,⟨Z1515,(R (R Z7393 u16 16) u80 80),Z1515,Z1515⟩,(R u113 Z2552 113),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z6136 u30 30),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1819 107),(R (R Z7656 u30 30) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 Z2844 56),Z4844⟩,⟨⟨Z1019,(R (R Z6536 u30 30) u92 92),Z1019,Z1019⟩,Z2041,Z3211,(R Z5097 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5133 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z6719 u88 88),Z1095,Z1095⟩,Z2077,Z3375⟩,⟨⟨(R u65 Z237 65),Z5371,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u74 Z1353 74),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u109 Z2326 109),Z3882⟩,⟨⟨(R u74 Z489 74),Z5685,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1584,(R Z7447 u92 92),Z1584,Z1584⟩,(R Z2652 u60 60),Z4558⟩,⟨⟨Z906,(R (R Z6276 u16 16) u80 80),Z906,Z906⟩,⟨Z1879,(R (R Z7733 u30 30) u92 92),Z1879,Z1879⟩,(R u124 Z2983 124),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5160 u78 78),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1131,Z6801,Z1131,Z1131⟩,(R u109 (R u107 Z2140 107) 109),Z3498⟩,⟨⟨Z292,Z5489,Z292,Z292⟩,⟨Z1414,(R (R (R Z7341 u16 16) u80 80) u88 88),Z1414,Z1414⟩,(R u109 (R u107 Z2421 107) 109),Z4100⟩,⟨⟨(R u107 Z547 107),Z5769,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7507 u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2726 113),(R Z4733 u78 78)⟩,⟨⟨Z982,Z6332,Z982,Z982⟩,⟨Z1943,(R Z7774 u30 30),Z1943,Z1943⟩,(R u107 Z3042 107),Z5007⟩⟩,⟨⟨⟨Z139,(R (R Z5223 u23 23) u87 87),Z139,Z139⟩,⟨(R u56 Z1219 56),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u107 Z2230 107),Z3616⟩,⟨⟨(R Z349 u87 87),(R (R Z5543 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1498,(R (R (R Z7367 u16 16) u30 30) u80 80),Z1498,Z1498⟩,(R u113 Z2518 113),Z4232⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5992 u92 92),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1769,(R Z7635 u88 88),Z1769,Z1769⟩,(R Z2786 u120 120),(R Z4767 u78 78)⟩,⟨⟨Z999,Z6444,Z999,Z999⟩,(R Z1995 u110 110),(R u109 Z3150 109),(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z184,Z5276,Z184,Z184⟩,⟨Z1304,(R Z7005 u30 30),Z1304,Z1304⟩,(R u107 Z2270 107),Z3762⟩,⟨⟨(R Z379 u16 16),(R (R Z5586 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1550,Z7406,Z1550,Z1550⟩,(R u113 Z2556 113),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R Z772 u80 80),(R (R Z6234 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1833,(R Z7665 u88 88),Z1833,Z1833⟩,(R u56 Z2852 56),Z4868⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6564 u92 92),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z2047,(R (R Z3236 u47 47) u64 64),(R (R (R Z5103 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R Z6584 u30 30),Z1042,Z1042⟩,(R u56 Z2059 56),(R u128 Z3246 128)⟩,⟨⟨Z190,(R (R Z5329 u23 23) u87 87),Z190,Z190⟩,⟨Z1311,(R (R Z7293 u16 16) u80 80),Z1311,Z1311⟩,(R u107 Z2275 107),Z3823⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5652,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1563,(R Z7423 u88 88),Z1563,Z1563⟩,(R u49 Z2588 49),Z4480⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6244 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R Z7679 u88 88),Z1858,Z1858⟩,(R (R u56 Z2865 56) u64 64),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5143 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1102,Z1102⟩,Z2086,Z3452⟩,⟨⟨Z262,Z5381,Z262,Z262⟩,⟨Z1383,(R (R Z7327 u16 16) u80 80),Z1383,Z1383⟩,(R u46 (R u45 Z2332 45) 46),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z5712,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1610,(R Z7455 u30 30),Z1610,Z1610⟩,(R u124 Z2674 124),Z4588⟩,⟨⟨Z927,Z6296,Z927,Z927⟩,⟨Z1886,(R Z7743 u92 92),Z1886,Z1886⟩,(R u124 Z2988 124),Z4947⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5173 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z6843 u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2202 u110 110),Z3519⟩,⟨⟨(R Z299 u78 78),(R (R Z5521 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1424,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),Z1424,Z1424⟩,(R u113 Z2507 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u107 Z557 107),Z5810,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z7529 u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,Z2768,(R Z4753 u78 78)⟩,⟨⟨(R Z988 u87 87),(R Z6354 u88 88),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1975,(R Z7788 u30 30),Z1975,Z1975⟩,(R u128 (R u124 Z3089 124) 128),Z5050⟩⟩,⟨⟨⟨Z164,(R (R Z5234 u23 23) u87 87),Z164,Z164⟩,⟨Z1255,(R (R Z6930 u16 16) u80 80),Z1255,Z1255⟩,(R u107 Z2236 107),Z3633⟩,⟨⟨Z354,(R (R Z5551 u23 23) u87 87),Z354,Z354⟩,⟨Z1505,(R (R Z7380 u16 16) u80 80),Z1505,Z1505⟩,(R u49 Z2528 49),Z4294⟩,⟨⟨(R u109 Z664 109),Z6024,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1779,(R (R Z7648 u88 88) u92 92),Z1779,Z1779⟩,(R Z2834 u120 120),(R (R Z4799 u23 23) u87 87)⟩,⟨⟨Z1004,(R (R Z6460 u30 30) u88 88),Z1004,Z1004⟩,Z2026,(R u128 Z3186 128),(R Z5079 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z6624,Z1077,Z1077⟩,Z2064,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5338 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u74 Z1339 74),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u109 Z2319 109),Z3854⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5662,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1572,(R Z7429 u88 88),Z1572,Z1572⟩,(R u113 Z2605 113),Z4496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z7690 u92 92),Z1866,Z1866⟩,Z2942,(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5149 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z6779,Z1111,Z1111⟩,(R Z2096 u120 120),Z3465⟩,⟨⟨Z273,(R (R Z5423 u23 23) u87 87),Z273,Z273⟩,⟨Z1404,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88),Z1404,Z1404⟩,(R u46 (R u45 Z2336 45) 46),Z4032⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z5746,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R Z1620 u87 87),Z7463,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2712 113),Z4676⟩,⟨⟨Z934,Z6308,Z934,Z934⟩,⟨(R u109 Z1918 109),(R Z7752 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u43 Z3018 43),(R (R Z4966 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5192 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,(R (R Z6885 u16 16) u80 80),Z1146,Z1146⟩,(R u43 Z2222 43),Z3572⟩,⟨⟨Z330,(R (R Z5530 u23 23) u87 87),Z330,Z330⟩,⟨(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z7359 u16 16) u80 80) u92 92),(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z1489 u13 13) u30 30) u61 61)⟩,(R u113 Z2511 113),(R Z4166 u78 78)⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5837,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7576 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2778,(R Z4757 u78 78)⟩,⟨⟨Z992,Z6372,Z992,Z992⟩,⟨Z1982,Z7810,Z1982,Z1982⟩,(R u109 Z3134 109),(R Z5061 u78 78)⟩⟩,⟨⟨⟨Z175,Z5253,Z175,Z175⟩,⟨Z1290,(R Z6976 u88 88),Z1290,Z1290⟩,(R u107 Z2240 107),Z3652⟩,⟨⟨Z360,(R (R Z5564 u23 23) u87 87),Z360,Z360⟩,⟨Z1510,(R (R Z7388 u16 16) u80 80),Z1510,Z1510⟩,(R u113 Z2549 113),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z6068 u30 30),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u43 Z1789 43),(R (R Z7653 u30 30) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2838 u87 87) u120 120),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨Z1008,(R Z6496 u92 92),Z1008,Z1008⟩,Z2034,(R u128 Z3199 128),(R (R (R Z5088 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5127 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),Z6696,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u56 Z2068 56),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u65 Z231 65),Z5353,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u74 Z1350 74),(R (R Z7305 u16 16) u80 80),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u109 Z2323 109),Z3875⟩,⟨⟨(R u65 Z446 65),Z5675,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1578,Z7438,Z1578,Z1578⟩,Z2626,Z4536⟩,⟨⟨Z894,(R (R Z6264 u16 16) u80 80),Z894,Z894⟩,⟨Z1875,(R Z7702 u30 30),Z1875,Z1875⟩,(R u124 Z2976 124),(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5155 u78 78),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1128,Z6788,Z1128,Z1128⟩,(R Z2101 u120 120),Z3491⟩,⟨⟨Z285,(R (R Z5430 u23 23) u87 87),Z285,Z285⟩,⟨(R Z1410 u92 92),(R (R (R Z7338 u16 16) u80 80) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z4076⟩,⟨⟨(R u43 Z531 43),Z5761,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1625,Z7486,Z1625,Z1625⟩,(R u113 Z2719 113),Z4706⟩,⟨⟨Z970,(R Z6316 u30 30),Z970,Z970⟩,⟨(R u109 Z1931 109),(R Z7770 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 (R u107 Z3035 107) 124),Z4986⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5207,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1216 56),(R (R Z6919 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u107 Z2227 107),Z3613⟩,⟨⟨Z341,(R (R Z5540 u23 23) u87 87),Z341,Z341⟩,⟨Z1495,(R (R (R Z7364 u16 16) u30 30) u80 80),Z1495,Z1495⟩,(R u113 Z2515 113),(R Z4186 u78 78)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z5968 u16 16) u80 80),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1755,(R Z7601 u30 30),Z1755,Z1755⟩,(R Z2782 u120 120),(R Z4761 u78 78)⟩,⟨⟨Z996,Z6424,Z996,Z996⟩,⟨(R Z1991 u110 110),Z7837,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u109 Z3143 109),(R Z5067 u78 78)⟩⟩,⟨⟨⟨Z179,Z5267,Z179,Z179⟩,⟨Z1299,(R Z7002 u30 30),Z1299,Z1299⟩,(R u43 Z2249 43),Z3756⟩,⟨⟨Z369,(R (R Z5575 u23 23) u87 87),Z369,Z369⟩,⟨Z1516,(R Z7399 u88 88),Z1516,Z1516⟩,(R u113 Z2553 113),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z761,Z6144,Z761,Z761⟩,⟨(R u107 Z1827 107),(R (R Z7657 u30 30) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2846 56),Z4847⟩,⟨⟨Z1025,(R Z6540 u92 92),Z1025,Z1025⟩,Z2043,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5137 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,(R (R Z6732 u16 16) u80 80),Z1096,Z1096⟩,Z2079,Z3392⟩,⟨⟨(R u65 Z239 65),Z5372,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1355 u92 92),(R (R Z7314 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2327 109),Z3884⟩,⟨⟨(R u74 Z495 74),Z5691,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1585,(R Z7448 u92 92),Z1585,Z1585⟩,(R u124 Z2662 124),Z4560⟩,⟨⟨Z920,(R (R Z6278 u16 16) u80 80),Z920,Z920⟩,⟨Z1880,(R (R Z7735 u30 30) u92 92),Z1880,Z1880⟩,(R u124 Z2984 124),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5165 u78 78),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1138,(R (R Z6819 u88 88) u92 92),Z1138,Z1138⟩,(R u109 (R u107 Z2141 107) 109),Z3500⟩,⟨⟨(R Z294 u78 78),Z5502,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1415,(R (R (R Z7343 u16 16) u80 80) u92 92),Z1415,Z1415⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4104⟩,⟨⟨(R u107 Z548 107),Z5777,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7509 u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2731,Z4741⟩,⟨⟨(R Z983 u87 87),Z6336,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1956,(R Z7782 u30 30),Z1956,Z1956⟩,(R u107 Z3044 107),Z5027⟩⟩,⟨⟨⟨Z141,(R (R Z5224 u23 23) u87 87),Z141,Z141⟩,⟨(R u56 Z1220 56),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u107 Z2232 107),Z3617⟩,⟨⟨(R Z350 u87 87),(R (R Z5544 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1500,(R (R (R Z7368 u16 16) u30 30) u80 80),Z1500,Z1500⟩,(R u113 Z2519 113),Z4236⟩,⟨⟨(R u109 Z657 109),(R Z5994 u30 30),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R Z7641 u88 88),Z1770,Z1770⟩,Z2787,Z4774⟩,⟨⟨Z1000,(R Z6450 u88 88),Z1000,Z1000⟩,(R (R Z2017 u37 37) u47 47),(R u109 Z3151 109),(R (R (R Z5074 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z185,Z5298,Z185,Z185⟩,⟨Z1305,(R (R (R Z7056 u16 16) u80 80) u88 88),Z1305,Z1305⟩,(R u124 (R u107 Z2271 107) 124),Z3763⟩,⟨⟨Z380,Z5593,Z380,Z380⟩,⟨Z1552,Z7409,Z1552,Z1552⟩,(R u113 Z2557 113),(R (R Z4418 u23 23) u87 87)⟩,⟨⟨(R Z773 u80 80),(R (R Z6236 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1837,(R Z7673 u88 88),Z1837,Z1837⟩,(R u56 Z2853 56),Z4871⟩,⟨⟨(R Z1038 u88 88),(R Z6572 u30 30),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2049,(R u128 Z3239 128),(R (R (R Z5104 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1065 u23 23),(R Z6588 u30 30),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2060,Z3263⟩,⟨⟨Z191,(R (R Z5330 u23 23) u87 87),Z191,Z191⟩,⟨Z1316,(R (R Z7294 u16 16) u80 80),Z1316,Z1316⟩,(R u124 (R u107 Z2276 107) 124),Z3826⟩,⟨⟨(R Z402 u88 88),Z5653,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1566 u78 78),(R (R Z7424 u88 88) u92 92),(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u113 Z2602 113),Z4484⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6246 u16 16) u80 80) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z7682 u88 88),Z1859,Z1859⟩,(R u113 Z2924 113),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5146 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z6771 u16 16) u80 80),Z1105,Z1105⟩,Z2088,Z3460⟩,⟨⟨Z263,Z5411,Z263,Z263⟩,⟨Z1397,(R (R Z7328 u16 16) u80 80),Z1397,Z1397⟩,(R u46 (R u45 Z2333 45) 46),Z4004⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z5716,(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1611,(R Z7456 u30 30),Z1611,Z1611⟩,(R Z2677 u120 120),Z4644⟩,⟨⟨Z930,Z6300,Z930,Z930⟩,⟨Z1887,(R Z7744 u92 92),Z1887,Z1887⟩,Z2989,Z4950⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5177 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R Z6848 u30 30),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2212 43),Z3521⟩,⟨⟨Z300,(R (R Z5522 u23 23) u87 87),Z300,Z300⟩,⟨Z1425,(R (R (R Z7356 u16 16) u80 80) u92 92),Z1425,Z1425⟩,(R u113 Z2508 113),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u107 Z558 107),Z5816,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7535 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2769,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨Z989,(R Z6356 u88 88),Z989,Z989⟩,⟨Z1976,(R Z7791 u30 30),Z1976,Z1976⟩,(R u128 (R u124 Z3090 124) 128),Z5056⟩⟩,⟨⟨⟨Z172,Z5242,Z172,Z172⟩,⟨Z1281,(R Z6937 u30 30),Z1281,Z1281⟩,(R u107 Z2237 107),Z3637⟩,⟨⟨Z356,(R (R Z5554 u23 23) u87 87),Z356,Z356⟩,⟨Z1506,(R (R Z7383 u16 16) u80 80),Z1506,Z1506⟩,(R u49 Z2529 49),Z4296⟩,⟨⟨(R Z665 u78 78),(R (R Z6040 u16 16) u80 80),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1780,(R (R Z7649 u88 88) u92 92),Z1780,Z1780⟩,(R (R Z2835 u87 87) u120 120),(R (R Z4813 u23 23) u87 87)⟩,⟨⟨Z1005,(R Z6464 u88 88),Z1005,Z1005⟩,Z2028,(R u128 Z3188 128),(R Z5081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5115 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,Z6660,Z1078,Z1078⟩,(R u56 Z2065 56),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u65 Z225 65),(R (R Z5339 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1340,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1340,Z1340⟩,(R u109 Z2320 109),Z3861⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5666,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1573,(R Z7430 u88 88),Z1573,Z1573⟩,(R u113 Z2613 113),Z4508⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,(R Z7691 u92 92),Z1869,Z1869⟩,(R Z2968 u60 60),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5150 u78 78),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1114,(R Z6781 u88 88),Z1114,Z1114⟩,(R Z2098 u120 120),Z3467⟩,⟨⟨Z276,(R (R Z5424 u23 23) u87 87),Z276,Z276⟩,⟨(R Z1407 u92 92),(R (R (R Z7335 u16 16) u80 80) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u46 (R u45 Z2337 45) 46),Z4044⟩,⟨⟨Z512,Z5752,Z512,Z512⟩,⟨Z1621,Z7466,Z1621,Z1621⟩,(R u113 Z2713 113),Z4692⟩,⟨⟨Z936,(R Z6310 u92 92),Z936,Z936⟩,⟨(R u109 Z1924 109),(R Z7757 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u124 (R u107 Z3028 107) 124),(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5197,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R Z6889 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2223 43),Z3589⟩,⟨⟨Z331,(R (R Z5531 u23 23) u87 87),Z331,Z331⟩,⟨(R (R (R Z1490 u13 13) u30 30) u61 61),(R (R (R Z7360 u16 16) u80 80) u92 92),(R (R (R Z1490 u13 13) u30 30) u61 61),(R (R (R Z1490 u13 13) u30 30) u61 61)⟩,(R u113 Z2512 113),(R Z4168 u78 78)⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z5846,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1731,Z7586,Z1731,Z1731⟩,Z2779,(R Z4758 u78 78)⟩,⟨⟨Z993,Z6376,Z993,Z993⟩,⟨Z1985,Z7813,Z1985,Z1985⟩,(R u109 Z3137 109),(R Z5062 u78 78)⟩⟩,⟨⟨⟨Z176,Z5257,Z176,Z176⟩,⟨Z1292,(R Z6982 u92 92),Z1292,Z1292⟩,(R u107 Z2241 107),Z3654⟩,⟨⟨Z363,(R (R Z5565 u23 23) u87 87),Z363,Z363⟩,⟨Z1513,(R (R Z7389 u16 16) u80 80),Z1513,Z1513⟩,(R u113 Z2550 113),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z6108 u16 16) u80 80),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u107 Z1815 107),(R (R Z7654 u30 30) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2841 56),(R (R Z4821 u23 23) u87 87)⟩,⟨⟨Z1009,Z6526,Z1009,Z1009⟩,Z2035,Z3202,(R Z5090 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5128 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,Z6713,Z1093,Z1093⟩,(R u56 Z2069 56),Z3322⟩,⟨⟨(R u65 Z232 65),Z5358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1351,(R (R (R Z7308 u16 16) u80 80) u88 88),Z1351,Z1351⟩,(R u109 Z2324 109),Z3880⟩,⟨⟨(R u65 Z449 65),Z5678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1579,(R (R Z7444 u30 30) u92 92),Z1579,Z1579⟩,Z2628,Z4552⟩,⟨⟨Z904,(R (R Z6268 u16 16) u80 80),Z904,Z904⟩,⟨Z1876,Z7708,Z1876,Z1876⟩,Z2978,(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5156 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z6794 u88 88),Z1129,Z1129⟩,(R u109 (R u107 Z2129 107) 109),Z3495⟩,⟨⟨Z286,Z5438,Z286,Z286⟩,⟨(R Z1411 u92 92),(R (R (R Z7339 u16 16) u80 80) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 (R u107 Z2419 107) 109),Z4088⟩,⟨⟨(R u107 Z542 107),Z5763,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1630,(R (R Z7502 u88 88) u92 92),Z1630,Z1630⟩,(R u113 Z2720 113),Z4708⟩,⟨⟨Z971,Z6320,Z971,Z971⟩,⟨(R u109 Z1936 109),(R Z7771 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u107 Z3037 107),Z4997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5217,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1217 56),(R (R (R Z6920 u16 16) u80 80) u88 88),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u107 Z2228 107),Z3614⟩,⟨⟨Z344,(R (R Z5541 u23 23) u87 87),Z344,Z344⟩,⟨Z1496,(R (R (R Z7365 u16 16) u30 30) u80 80),Z1496,Z1496⟩,(R u113 Z2516 113),(R Z4188 u78 78)⟩,⟨⟨(R u74 Z593 74),Z5972,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1756,Z7628,Z1756,Z1756⟩,(R Z2783 u120 120),(R Z4763 u78 78)⟩,⟨⟨Z997,Z6428,Z997,Z997⟩,⟨(R Z1993 u110 110),Z7843,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u109 Z3145 109),(R Z5068 u78 78)⟩⟩,⟨⟨⟨Z180,Z5271,Z180,Z180⟩,⟨Z1301,(R Z7003 u30 30),Z1301,Z1301⟩,(R u43 Z2251 43),Z3758⟩,⟨⟨Z372,(R (R Z5579 u23 23) u87 87),Z372,Z372⟩,⟨Z1517,(R Z7401 u92 92),Z1517,Z1517⟩,(R u113 Z2554 113),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z764,Z6148,Z764,Z764⟩,⟨(R u107 Z1828 107),(R Z7660 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2847 56),Z4859⟩,⟨⟨Z1031,(R Z6552 u92 92),Z1031,Z1031⟩,Z2044,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5138 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,(R Z6736 u88 88),Z1098,Z1098⟩,Z2080,Z3395⟩,⟨⟨Z244,Z5373,Z244,Z244⟩,⟨Z1360,(R (R Z7317 u16 16) u80 80),Z1360,Z1360⟩,(R (R u109 Z2328 109) u110 110),Z3885⟩,⟨⟨(R u74 Z500 74),Z5693,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1588,(R Z7449 u92 92),Z1588,Z1588⟩,(R u124 Z2663 124),Z4568⟩,⟨⟨Z921,(R (R Z6280 u16 16) u80 80),Z921,Z921⟩,⟨Z1882,(R (R Z7736 u30 30) u92 92),Z1882,Z1882⟩,(R u124 Z2985 124),Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5167 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R Z6824 u88 88),Z1139,Z1139⟩,Z2155,Z3501⟩,⟨⟨(R Z295 u78 78),(R (R Z5511 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1416,(R (R (R Z7344 u16 16) u30 30) u80 80),Z1416,Z1416⟩,(R (R Z2483 u80 80) u110 110),Z4116⟩,⟨⟨(R u107 Z551 107),Z5782,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7512 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u56 Z2748 56),Z4746⟩,⟨⟨(R Z984 u87 87),Z6340,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1970,(R Z7783 u30 30),Z1970,Z1970⟩,(R u107 Z3045 107),Z5034⟩⟩,⟨⟨⟨Z158,(R (R Z5225 u23 23) u87 87),Z158,Z158⟩,⟨(R u56 Z1221 56),(R (R Z6924 u16 16) u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u107 Z2233 107),Z3618⟩,⟨⟨(R Z351 u87 87),(R (R Z5546 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1501,(R (R Z7371 u16 16) u80 80),Z1501,Z1501⟩,(R u113 Z2521 113),Z4246⟩,⟨⟨(R u109 Z659 109),(R Z5996 u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,(R (R Z7644 u88 88) u92 92),Z1771,Z1771⟩,(R u56 Z2795 56),Z4775⟩,⟨⟨Z1001,(R (R Z6454 u88 88) u92 92),Z1001,Z1001⟩,(R (R Z2020 u37 37) u47 47),Z3153,(R Z5075 u78 78)⟩⟩,⟨⟨⟨Z186,Z5306,Z186,Z186⟩,⟨Z1306,(R (R Z7062 u16 16) u80 80),Z1306,Z1306⟩,(R u107 Z2272 107),Z3794⟩,⟨⟨Z383,Z5603,Z383,Z383⟩,⟨Z1554,(R Z7413 u92 92),Z1554,Z1554⟩,(R u113 Z2558 113),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R Z774 u80 80),(R (R Z6238 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1849,(R Z7674 u88 88),Z1849,Z1849⟩,(R u56 Z2856 56),Z4897⟩,⟨⟨(R Z1039 u92 92),(R Z6574 u30 30),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u56 Z2052 56),(R u128 Z3241 128),(R (R (R Z5105 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1068 u23 23),(R Z6592 u30 30),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u56 Z2061 56),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z194,(R (R Z5333 u23 23) u87 87),Z194,Z194⟩,⟨Z1322,(R (R (R Z7295 u16 16) u80 80) u88 88),Z1322,Z1322⟩,(R u107 Z2277 107),Z3830⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5658,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1568 u78 78),(R (R Z7425 u30 30) u88 88),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u113 Z2603 113),Z4492⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z6248 u16 16) u80 80) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1860,(R Z7683 u88 88),Z1860,Z1860⟩,(R u113 Z2928 113),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5147 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z6773 u16 16) u80 80),Z1107,Z1107⟩,Z2090,Z3463⟩,⟨⟨Z268,(R (R Z5421 u23 23) u87 87),Z268,Z268⟩,⟨Z1400,(R (R (R Z7332 u16 16) u80 80) u88 88),Z1400,Z1400⟩,(R u46 (R u45 Z2334 45) 46),Z4008⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z5736,(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨Z1614,(R Z7457 u30 30),Z1614,Z1614⟩,(R u49 Z2694 49),Z4648⟩,⟨⟨Z932,(R Z6304 u88 88),Z932,Z932⟩,⟨Z1888,(R Z7745 u92 92),Z1888,Z1888⟩,Z2991,Z4961⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5182 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R Z6851 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2213 43),Z3546⟩,⟨⟨Z309,(R (R Z5526 u23 23) u87 87),Z309,Z309⟩,⟨Z1430,(R (R (R Z7357 u16 16) u80 80) u92 92),Z1430,Z1430⟩,(R u113 Z2509 113),(R Z4158 u78 78)⟩,⟨⟨Z559,Z5830,Z559,Z559⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7568 u88 88) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2770,(R Z4755 u78 78)⟩,⟨⟨Z990,(R Z6364 u92 92),Z990,Z990⟩,⟨Z1979,Z7797,Z1979,Z1979⟩,(R u128 (R u124 Z3095 124) 128),(R Z5057 u78 78)⟩⟩,⟨⟨⟨Z173,Z5247,Z173,Z173⟩,⟨Z1284,(R Z6962 u30 30),Z1284,Z1284⟩,(R u107 Z2238 107),Z3639⟩,⟨⟨Z357,(R (R Z5557 u23 23) u87 87),Z357,Z357⟩,⟨Z1507,(R (R Z7384 u16 16) u80 80),Z1507,Z1507⟩,(R u49 Z2531 49),Z4310⟩,⟨⟨(R (R (R (R Z692 u10 10) u13 13) u16 16) u30 30),Z6044,(R (R (R (R Z692 u10 10) u13 13) u16 16) u30 30),(R (R (R (R Z692 u10 10) u13 13) u16 16) u30 30)⟩,⟨Z1781,(R (R Z7650 u88 88) u92 92),Z1781,Z1781⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4816 u23 23) u87 87)⟩,⟨⟨Z1006,(R Z6476 u88 88),Z1006,Z1006⟩,Z2029,(R u128 Z3195 128),(R Z5082 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5117 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1089 u87 87),Z6676,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u56 Z2066 56),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u65 Z226 65),Z5347,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u74 Z1341 74),(R (R Z7301 u16 16) u80 80),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u109 Z2321 109),Z3866⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5667,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1575,(R Z7432 u88 88),Z1575,Z1575⟩,(R u113 Z2614 113),Z4512⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,(R Z7693 u92 92),Z1870,Z1870⟩,(R u124 Z2973 124),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5151 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R Z6783 u92 92),Z1126,Z1126⟩,(R Z2099 u120 120),Z3488⟩,⟨⟨Z277,(R (R Z5426 u23 23) u87 87),Z277,Z277⟩,⟨(R Z1408 u92 92),(R (R (R Z7336 u16 16) u80 80) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u46 (R u45 Z2338 45) 46),Z4048⟩,⟨⟨(R u43 Z519 43),Z5754,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1622 u87 87),Z7477,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2714 113),Z4702⟩,⟨⟨(R Z958 u23 23),(R Z6312 u92 92),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1925 109),(R Z7764 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u124 (R u107 Z3031 107) 124),(R (R Z4974 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1214 56),Z6895,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u43 Z2224 43),Z3591⟩,⟨⟨Z333,(R (R Z5532 u23 23) u87 87),Z333,Z333⟩,⟨Z1493,(R (R (R Z7362 u16 16) u30 30) u80 80),Z1493,Z1493⟩,(R u113 Z2513 113),(R Z4172 u78 78)⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5856,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1742,(R Z7593 u92 92),Z1742,Z1742⟩,Z2780,(R Z4759 u78 78)⟩,⟨⟨Z994,Z6380,Z994,Z994⟩,⟨Z1988,Z7833,Z1988,Z1988⟩,(R u109 Z3139 109),(R Z5065 u78 78)⟩⟩,⟨⟨⟨Z177,Z5258,Z177,Z177⟩,⟨Z1293,Z6990,Z1293,Z1293⟩,(R u43 Z2246 43),Z3680⟩,⟨⟨Z365,(R (R Z5570 u23 23) u87 87),Z365,Z365⟩,⟨Z1514,(R (R Z7392 u16 16) u80 80),Z1514,Z1514⟩,(R u113 Z2551 113),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6112,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u107 Z1818 107),(R (R Z7655 u30 30) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u56 Z2843 56),(R (R Z4824 u23 23) u87 87)⟩,⟨⟨Z1018,Z6528,Z1018,Z1018⟩,Z2038,(R Z3209 u110 110),(R Z5094 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5131 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1094 u87 87),(R (R Z6715 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2076,Z3357⟩,⟨⟨(R u65 Z233 65),Z5363,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1352 74),(R (R (R Z7310 u16 16) u80 80) u92 92),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u109 Z2325 109),Z3881⟩,⟨⟨(R u74 Z488 74),Z5682,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1582,(R Z7445 u92 92),Z1582,Z1582⟩,(R u56 Z2647 56),Z4556⟩,⟨⟨Z905,(R (R Z6272 u16 16) u80 80),Z905,Z905⟩,⟨Z1877,Z7728,Z1877,Z1877⟩,Z2979,(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5158 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,(R Z6796 u92 92),Z1130,Z1130⟩,(R u109 (R u107 Z2139 107) 109),Z3496⟩,⟨⟨Z289,Z5449,Z289,Z289⟩,⟨Z1412,(R (R (R Z7340 u16 16) u80 80) u88 88),Z1412,Z1412⟩,(R u109 (R u107 Z2420 107) 109),Z4092⟩,⟨⟨(R u107 Z545 107),Z5766,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7506 u88 88),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2725 113),Z4732⟩,⟨⟨Z972,Z6328,Z972,Z972⟩,⟨Z1939,(R Z7773 u30 30),Z1939,Z1939⟩,(R u107 Z3041 107),Z5000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1218,(R (R Z6921 u16 16) u80 80),Z1218,Z1218⟩,(R u107 Z2229 107),Z3615⟩,⟨⟨Z348,(R (R Z5542 u23 23) u87 87),Z348,Z348⟩,⟨Z1497,(R (R (R Z7366 u16 16) u30 30) u80 80),Z1497,Z1497⟩,(R u113 Z2517 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u74 Z606 74),(R Z5984 u88 88),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1768,(R (R Z7633 u88 88) u92 92),Z1768,Z1768⟩,(R Z2784 u120 120),(R Z4766 u78 78)⟩,⟨⟨Z998,Z6432,Z998,Z998⟩,(R Z1994 u110 110),(R u109 Z3147 109),(R Z5071 u78 78)⟩⟩,⟨⟨⟨Z181,Z5272,Z181,Z181⟩,⟨Z1302,(R Z7004 u30 30),Z1302,Z1302⟩,(R u107 Z2269 107),Z3760⟩,⟨⟨(R Z378 u16 16),(R (R Z5580 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1518,Z7405,Z1518,Z1518⟩,(R u113 Z2555 113),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z767,Z6156,Z767,Z767⟩,⟨(R u107 Z1830 107),(R Z7664 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2850 56),Z4863⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6562 u92 92),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2046,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z5102 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5140 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1099,(R (R (R Z6767 u16 16) u80 80) u88 88),Z1099,Z1099⟩,Z2082,Z3397⟩,⟨⟨Z247,Z5377,Z247,Z247⟩,⟨Z1362,(R (R (R Z7320 u16 16) u80 80) u88 88),Z1362,Z1362⟩,(R u46 (R u45 Z2330 45) 46),Z3886⟩,⟨⟨(R u74 Z501 74),Z5701,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1591,(R Z7450 u92 92),Z1591,Z1591⟩,(R u124 Z2668 124),Z4572⟩,⟨⟨Z922,(R (R Z6284 u16 16) u80 80),Z922,Z922⟩,⟨Z1884,(R (R Z7737 u30 30) u92 92),Z1884,Z1884⟩,(R u124 Z2986 124),Z4940⟩⟩,⟨⟨⟨Z88,(R Z5170 u78 78),Z88,Z88⟩,⟨Z1140,(R Z6826 u88 88),Z1140,Z1140⟩,(R u74 Z2196 74),Z3506⟩,⟨⟨(R Z297 u78 78),(R (R Z5516 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1418,(R (R Z7349 u16 16) u80 80),Z1418,Z1418⟩,(R u49 Z2496 49),Z4120⟩,⟨⟨(R u107 Z554 107),Z5791,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7525 u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u56 Z2749 56),(R Z4751 u78 78)⟩,⟨⟨(R Z985 u87 87),Z6342,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1972,(R Z7784 u30 30),Z1972,Z1972⟩,(R u128 (R u124 Z3079 124) 128),Z5040⟩⟩,⟨⟨⟨Z159,(R (R Z5230 u23 23) u87 87),Z159,Z159⟩,⟨(R Z1222 u23 23),(R (R Z6926 u16 16) u80 80),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u107 Z2234 107),Z3619⟩,⟨⟨(R Z352 u87 87),(R (R Z5549 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1503,(R (R Z7374 u16 16) u80 80),Z1503,Z1503⟩,(R u49 Z2525 49),Z4248⟩,⟨⟨(R u109 Z660 109),Z6008,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1774,(R (R Z7646 u88 88) u92 92),Z1774,Z1774⟩,Z2827,Z4789⟩,⟨⟨Z1002,(R (R Z6456 u88 88) u92 92),Z1002,Z1002⟩,(R Z2021 u47 47),Z3158,(R Z5076 u78 78)⟩⟩,⟨⟨⟨Z187,(R (R Z5313 u23 23) u87 87),Z187,Z187⟩,⟨Z1307,(R (R Z7065 u16 16) u80 80),Z1307,Z1307⟩,(R u107 Z2273 107),Z3799⟩,⟨⟨Z386,Z5638,Z386,Z386⟩,⟨Z1556,(R Z7414 u30 30),Z1556,Z1556⟩,Z2575,Z4472⟩,⟨⟨(R Z775 u80 80),(R (R Z6240 u16 16) u80 80),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1850,(R Z7675 u88 88),Z1850,Z1850⟩,(R u56 Z2859 56),Z4903⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z6576 u30 30),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u56 Z2055 56),(R u128 Z3242 128),(R (R (R Z5106 u23 23) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18501 ok18501)
