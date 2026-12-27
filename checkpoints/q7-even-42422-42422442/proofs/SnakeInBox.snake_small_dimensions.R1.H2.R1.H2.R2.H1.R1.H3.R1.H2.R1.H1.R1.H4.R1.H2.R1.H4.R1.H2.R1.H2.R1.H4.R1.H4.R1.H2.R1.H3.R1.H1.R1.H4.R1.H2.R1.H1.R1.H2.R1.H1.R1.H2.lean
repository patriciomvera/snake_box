import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s28559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 7084369466302363254814) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 1071972721602969648) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8781442902787499622436) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819193999) (lf 9372026945722454507560) (lf 12819193999) (lf 12819193999)) (node (lf 12249124504285802504260) (lf 1153018270757289992) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 130307833233580) (lf 1153025969620500522) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059465) (lf 17047249022) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852154901) (lf 131953878499386) (lf 7852154901) (lf 7852154901)) (node (lf 102762089264516544363790356) (lf 9002749779680795328532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 9003074061943710777406) (lf 16577880243) (lf 16577880243))) (node (node (lf 120958896783508) (lf 7084261376612771282968) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362575931) (lf 123159530176596) (lf 4362575931) (lf 4362575931)) (node (lf 2056403) (lf 17181311024) (lf 2056403) (lf 2056403)) (lf 1157564758318907584))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 1080950779504328734) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 6124958618387998687240) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 1153025969217847332) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171595) (lf 89620801880094) (lf 1171595) (lf 1171595)) (node (lf 62125695672361) (lf 109962706092076) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092016033906830) (lf 9003074032256896827400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 9002857881465015205936) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268876933) (lf 756683907336044560) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322675) (lf 113262583201856) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 9002857866071852417044) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 1153055660595642472) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 1004399483054063624) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 114361960628286) (lf 794719) (lf 794719)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350181) (lf 102265856147496) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614661) (lf 127552476479496) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 7231916401692590342182) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 17043571204103) (lf 13087719478) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174686377) (lf 139649520484396) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395921) (lf 6936714440123032567822) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695729) (lf 1153052358302613552) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282224791) (lf 7600878292670588829712) (lf 12282224791) (lf 12282224791)) (node (lf 3691323417) (lf 1008916274136842312) (lf 3691323417) (lf 3691323417)) (node (lf 2023575) (lf 134151425392676) (lf 2023575) (lf 2023575)) (lf 14020088513050675347548)) (node (node (lf 88859811120682653817520134) (lf 109961363914776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200686117047) (lf 14161576004) (lf 140200686117047) (lf 140200686117047)) (node (lf 9445746397716005191888) (lf 129757942218856) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 1008898681950797864) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769480) (lf 6494001586253917896712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1153051258119880742) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (node (lf 133602945163411) (lf 116560447045686) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069898670280) (lf 91269397528596) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 1153029269363392572) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959676955) (lf 9371846788543219826704) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 1080977167783411788) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007709) (lf 107763548586026) (lf 1007709) (lf 1007709)) (lf 141304358953199)) (node (node (lf 26940786663433) (lf 756691603917439006) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592317) (lf 1004406082002976804) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 8781397866791225835556) (lf 1990891) (lf 1990891)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 7084387480700872769566) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412161093) (lf 1071972722408276028) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8707664933691781955620) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 10939924496) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583335) (lf 6863008545114027376684) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 8560136001704948105224) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 9003074050948594499626) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027202705) (lf 6715299469142098378768) (lf 14027202705) (lf 14027202705)) (node (lf 303125) (lf 900825483691229248) (lf 303125) (lf 303125)) (node (lf 9003002018649834406084) (lf 1153014973027663892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566579) (lf 1153055658179723332) (lf 8389566579) (lf 8389566579))) (node (node (lf 10551960982613777399822) (lf 7084306412609045069848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107771) (lf 1144030862041382996) (lf 8389107771) (lf 8389107771)) (node (lf 2056347) (lf 129754318340146) (lf 2056347) (lf 2056347)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 116558836432926) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 81372987424776) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 8560226089090658467876) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 92369916493864) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 11543347244) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434573) (lf 91268994875406) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 7674728336952530599984) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827033) (lf 1153055654958497812) (lf 1827033) (lf 1827033)) (lf 1144050111280365750)) (node (node (lf 1351717) (lf 819738703387082776) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 1004392886789505044) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 134153170223166) (lf 1843423) (lf 1843423)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 11879686315) (lf 7600923341861002149928) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035269) (lf 17180983304) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1153018272770555942) (lf 1925227) (lf 1925227))) (node (node (lf 9961593089371192508422) (lf 12483584058) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 106114751766697) (lf 9371783759039157452854) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843385361) (lf 6936741461720796839950) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488242360368) (lf 9002857882564526833714) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1677893641) (lf 102264245534736) (lf 1677893641) (lf 1677893641)) (node (lf 4362412057) (lf 1144024264971223112) (lf 4362412057) (lf 4362412057)) (node (lf 5973385289) (lf 103365233573926) (lf 5973385289) (lf 5973385289)) (lf 114852565098911132447113276)) (node (node (lf 100616656707719) (lf 10201169944) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325111) (lf 15571083368) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564909264) (lf 130857722298476) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819243179) (lf 1144006672785178664) (lf 12819243179) (lf 12819243179)) (node (lf 7181279307) (lf 8707610875103090622472) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 8560081977201117233194) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 1597516) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 139650191573046) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906933904) (lf 103364025614356) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 1153035866433257532) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 9664299024) (lf 1269899) (lf 1269899)) (node (lf 138001394393259) (lf 15033172044) (lf 138001394393259) (lf 138001394393259)) (node (lf 679963) (lf 130853293113386) (lf 679963) (lf 679963)) (lf 9445881521099734106334)) (node (node (lf 57727112241161) (lf 92369580261406) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702576) (lf 140751649669156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 6936741473815424745508) (lf 1990819) (lf 1990819)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 864777994974527518) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 97926681115941660810297348) (lf 1044951124778221630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 7674692301558441803812) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 864780748853870616) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731369638) (lf 7379535393577343860780) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858300615) (lf 1153024867827154952) (lf 114912858300615) (lf 114912858300615)) (node (lf 13503584177088541573222) (lf 8707664940288851722288) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013707411) (lf 6346391609265000529936) (lf 12013707411) (lf 12013707411)) (node (lf 7852236837) (lf 927847081589702720) (lf 7852236837) (lf 7852236837)) (node (lf 729159) (lf 8781442893991406600212) (lf 729159) (lf 729159)) (node (lf 16443654372) (lf 8781713142954398154832) (lf 16443654372) (lf 16443654372))) (node (node (lf 999886538786652302) (lf 8855193843688383250456) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311917) (lf 139653010145376) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321741) (lf 107764756545596) (lf 6510321741) (lf 6510321741)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 10604216350) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 91268592222216) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040680) (lf 1153049058962374692) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11611021451) (lf 878304193461829676) (lf 11611021451) (lf 11611021451)) (node (lf 11216124835161333661736) (lf 927836089560449068) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 44535523123217) (lf 103363622961166) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974385) (lf 8781587024572645507120) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 774698305845559312) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 1008911877969543232) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 97867541135396) (lf 1728711) (lf 1728711)) (lf 8523833403)) (node (node (lf 774711505958748292) (lf 864774696439644184) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216705567) (lf 14966620196) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 129755526299716) (lf 1843297) (lf 1843297)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 12684992683) (lf 105564391079976) (lf 12684992683) (lf 12684992683)) (node (lf 128107668971721) (lf 6936714436824497684488) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 8707709970787567370278) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 105564055633984) (lf 9731956871) (lf 9731956871)) (node (lf 106114751733905) (lf 105565330604086) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858284177) (lf 7674692289463813898254) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 1153055656971763762) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972861642219094152) (lf 105562780467216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064487979) (lf 116561655005256) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 127554489745446) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118)) (node (node (lf 15503515783) (lf 123155503644696) (lf 15503515783) (lf 15503515783)) (node (lf 17114325179) (lf 2097375) (lf 17114325179) (lf 17114325179)) (node (lf 1925349) (lf 17181868148) (lf 1925349) (lf 1925349)) (lf 3326247))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879637135) (lf 113260972589096) (lf 11879637135) (lf 11879637135)) (node (lf 1053955576127045770) (lf 6936741458422261956616) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792233005) (lf 6936777505910978658346) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 116561319788628) (lf 44533509398537) (lf 44533509398537)) (node (lf 417829) (lf 9371810782835944980538) (lf 417829) (lf 417829)) (node (lf 679955) (lf 129752305074196) (lf 679955) (lf 679955)) (node (lf 9445818464107210014896) (lf 8781713131959281877052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12550660251) (lf 116557896908816) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 17046683724) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 103365904662576) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054)) (node (node (lf 2751766537) (lf 6862963501421172195358) (lf 2751766537) (lf 2751766537)) (node (lf 141300197728433) (lf 950362886608748582) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 9002776810074652622884) (lf 7852597349) (lf 7852597349)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 1044931881915941000) (lf 864777998195752990) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 954873085387358340) (lf 140753327775852) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 9002857874867945439268) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176328683662) (lf 102266124582956) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 1153035862943596552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 7674692308155511570480) (lf 16175194347) (lf 16175194347))) (node (node (lf 46730922074131) (lf 86871082516496) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228309031) (lf 105561438388288) (lf 4228309031) (lf 4228309031)) (node (lf 974931) (lf 8707664924895688933396) (lf 974931) (lf 974931)) (node (lf 16443539668) (lf 1153055658985029712) (lf 16443539668) (lf 16443539668))) (node (node (lf 8191210140077751713934) (lf 6715389545532692463640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 9127485448) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 130854501072956) (lf 8389369933) (lf 8389369933)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 100066832859176) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 103363220307976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 1153055656032239652) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1417349) (lf 11544059948) (lf 1417349) (lf 1417349)) (node (lf 11879686289) (lf 123156845821996) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 130851414065166) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1153049059767681072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 774698309066784784) (lf 12282175639) (lf 12282175639)) (node (lf 450601) (lf 12885917760) (lf 450601) (lf 450601)) (node (lf 2023647) (lf 114360215797796) (lf 2023647) (lf 2023647)) (lf 16846315707)) (node (node (lf 1026915284114751620) (lf 105563317338136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405471) (lf 14966718512) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348688) (lf 129756331606096) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 8265042157312772997160) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 8707601867903835865096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 8560226090190170095654) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 105564056027200) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 1008906378532192310) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1153035863346249742) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 7674728343549600366652) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118757524668552) (lf 7600959357463881646096) (lf 118757524668552) (lf 118757524668552)) (node (lf 94905178124558541550665770) (lf 13422788680) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 96768432144426) (lf 15101272265) (lf 15101272265)) (lf 115457101795695841518534718)) (node (node (lf 2751782949) (lf 139648178307096) (lf 2751782949) (lf 2751782949)) (node (lf 140200551833759) (lf 1004399484933111844) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 7010510435711887654948) (lf 1925351) (lf 1925351)) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040468623) (lf 123156577386536) (lf 16040468623) (lf 16040468623)) (node (lf 12249052440094493458500) (lf 6936768480020026228744) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957302051044) (lf 8560136020396645777450) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1225023082331250696) (lf 123156242071648) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 4094058517) (lf 102262903504954) (lf 4094058517) (lf 4094058517)) (node (lf 1728659) (lf 6493992585651732906004) (lf 1728659) (lf 1728659)) (node (lf 9445818463007429755056) (lf 8707746012778725933118) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1548443) (lf 9664692240) (lf 1548443) (lf 1548443)) (node (lf 9224227824150619963546) (lf 1008919574550937678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 127555160834096) (lf 1810587) (lf 1810587)) (lf 141303419248833)) (node (node (lf 7046832169) (lf 94568603549726) (lf 7046832169) (lf 7046832169)) (node (lf 140750441922736) (lf 1004406082405629994) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693637) (lf 7010555471708161441828) (lf 7315693637) (lf 7315693637)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 100066161770526) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 1098994319367241776) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 9002803831672416895012) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583339) (lf 11275305000) (lf 16040583339) (lf 16040583339)) (node (lf 1695823) (lf 8707664918298619166728) (lf 1695823) (lf 1695823)) (node (lf 131957302001836) (lf 1153035865225297962) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 114910844559503) (lf 139648916504700) (lf 114910844559503) (lf 114910844559503)) (node (lf 499749) (lf 1080966173472718906) (lf 499749) (lf 499749)) (node (lf 102762974726248130400632852) (lf 1153011674492731412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 1153051259730493502) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 103366038880306) (lf 1728667) (lf 1728667)) (lf 1157564758318907584))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 10603823134) (lf 12550774955) (lf 12550774955)) (node (lf 13893181639) (lf 6493893499862860808200) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 7674728330355460833316) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 837761900606865448) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 927836086473424940) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1153051256106614792) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1153024870511509552) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295441557) (lf 7600815242275805528080) (lf 14295441557) (lf 14295441557)) (node (lf 100617327796375) (lf 927847084676726848) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 1153024868632461332) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 1153052362329145452) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 819738700165857304) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 1044957718224109576) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 127556100358206) (lf 778319) (lf 778319)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 9371783751342576058408) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 129751499767816) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 7674638259462424887334) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789811215) (lf 100066497888310) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460881) (lf 1144008871808827436) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 8707601871202370748430) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 1153055656837546032) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 532521) (lf 1080973869248512072) (lf 532521) (lf 532521)) (node (lf 9076798002143725928598) (lf 17181212708) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020088513050675347516)) (node (node (lf 12282306727) (lf 927825091357147160) (lf 12282306727) (lf 12282306727)) (node (lf 12953575583) (lf 14161674320) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 130857453863016) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227941))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906349229) (lf 1080956277062467624) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443753096) (lf 6936723444023752441864) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 6567833617236861780010) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 113262784528460) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 123157516910646) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008921229322158224) (lf 93468420816916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419347153) (lf 8560226102284798001212) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3959644171) (lf 927820693310636048) (lf 3959644171) (lf 3959644171)) (node (lf 138001528627387) (lf 13825065036) (lf 138001528627387) (lf 138001528627387)) (node (lf 761883) (lf 114360618450986) (lf 761883) (lf 761883)) (lf 141304358953151)) (node (node (lf 57727649128487) (lf 7600815249972386922526) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356260913) (lf 1044957720103157796) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 1153012775078117412) (lf 1925315) (lf 1925315)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 837756397210255390) (lf 128104984289445) (lf 128104984289445)) (node (lf 55530505183301) (lf 1098994320172548156) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 9002812838871671652388) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 13087408144) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040386703) (lf 7600878308063751618604) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 8707709954294892953608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 1153051258388316202) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559497) (lf 6862873421732043227152) (lf 114910844559497) (lf 114910844559497)) (node (lf 958501) (lf 7600959383852160712768) (lf 958501) (lf 958501)) (node (lf 8117540287063797563540) (lf 6567833605142233874452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566565) (lf 8707908152260916215888) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777367054) (lf 756688305382555672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956932425629850) (lf 134152364916786) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 13893165191) (lf 6936642379230459625480) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1153035864822644772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 1144006675268616232) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 1144008871808434220) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523155985) (lf 93468018163726) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 8560172052492199690288) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080579607) (lf 9371702673355143708688) (lf 2080579607) (lf 2080579607)) (node (lf 855784546461073558) (lf 954868682440998976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777863) (lf 91270471270436) (lf 1777863) (lf 1777863)) (lf 2056315)) (node (node (lf 3020234789) (lf 102264782405656) (lf 3020234789) (lf 3020234789)) (node (lf 69823350956063) (lf 950356288330924052) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 17181425726) (lf 1827023) (lf 1827023)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059301) (lf 7822284270745919422504) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 6125057697579801018376) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 7231970444888118886438) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 13087752250) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030833321) (lf 864791189114060854) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192721) (lf 8707628892800135020558) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 1153024870645727282) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573011789929414664) (lf 837748703850086416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 8855365006862502707272) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 104464745218086) (lf 5973385241) (lf 5973385241)) (lf 14020088509751603462204)) (node (node (lf 127005875314855) (lf 83571205832728) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 15839420524) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 134156257230956) (lf 876647) (lf 876647)) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879669903) (lf 7822347321140702724136) (lf 11879669903) (lf 11879669903)) (node (lf 5167996939) (lf 8781397851398063046664) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930605) (lf 8707655929791062081578) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854089) (lf 13826023502) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 7822284280641524072506) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898621072) (lf 107762072190996) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419314353) (lf 8707908141265799938108) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1532059) (lf 8265069165716397735952) (lf 1532059) (lf 1532059)) (node (lf 105015911276715) (lf 123153624596556) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 134151828045866) (lf 1007691) (lf 1007691)) (lf 9445881521099733975230)) (node (node (lf 3288670245) (lf 756691607138664478) (lf 3288670245) (lf 3288670245)) (node (lf 106115691421873) (lf 140752454975524) (lf 106115691421873) (lf 106115691421873)) (node (lf 1597603) (lf 7674611236765148987428) (lf 1597603) (lf 1597603)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 1044931881915957412) (lf 7822284265248361283614) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125908377215173) (lf 1062965523287736382) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 8560136017098110894116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6198790635083801870468) (lf 10200834072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071953479747289230) (lf 837764093791649836) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967755) (lf 8560145008904202862600) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 1153019372953288752) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 7852236821) (lf 1008911876090331200) (lf 7852236821) (lf 7852236821)) (node (lf 974937) (lf 9002803822876323872788) (lf 974937) (lf 974937)) (node (lf 16443654356) (lf 9003074071839315427408) (lf 16443654356) (lf 16443654356))) (node (node (lf 999903581552459926) (lf 92369177608216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 16107143280) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 114361826410556) (lf 8389402717) (lf 8389402717)) (lf 3514795))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 139648580960286) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 93467615510536) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 9003074047650059616292) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1417355) (lf 107213927055404) (lf 1417355) (lf 1417355)) (node (lf 11216124835161333628944) (lf 9371873825534146887724) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62128917192783) (lf 104463134605326) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1153035865627951152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 7600833256674315042832) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220062870) (lf 131954281152576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 103365099356196) (lf 2023635) (lf 2023635)) (lf 17114816755)) (node (node (lf 1026915284316102818) (lf 7600923333064909127704) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672799) (lf 14161362986) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 134153572876356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 864783495753891880) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 7010501413119470108680) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 1153024869840420902) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671497359) (lf 927847081589604387) (lf 10671497359) (lf 10671497359)) (node (lf 132503030800529) (lf 864791192335286326) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353743) (lf 8707709957593427836942) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 8707718990081450033212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757524684948) (lf 864770301614358544) (lf 118757524684948) (lf 118757524684948)) (node (lf 67624059232299) (lf 8855446071655795523656) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272277) (lf 129753513033766) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014)) (node (node (lf 8486322021408760414342) (lf 131951596797976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866527) (lf 1004393987374891044) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 6272640672762163413028) (lf 1990885) (lf 1990885)) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468647) (lf 927833890537193512) (lf 16040468647) (lf 16040468647)) (node (lf 59928551710789) (lf 8560054936911655288840) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 8707664936990316838954) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225023080250851336) (lf 1144030864524427348) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 417813) (lf 109963645616186) (lf 417813) (lf 417813)) (node (lf 1745107) (lf 134150351650836) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 1153051259596275772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627475) (lf 8855446040869469945872) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 116562057658446) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 104465416306736) (lf 1810643) (lf 1810643)) (lf 141304358904033)) (node (node (lf 7046766629) (lf 774706002426953758) (lf 7046766629) (lf 7046766629)) (node (lf 106115624304816) (lf 1044957720237375526) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 1153014974101405732) (lf 7047258181) (lf 7047258181)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9371810767442782191646) (lf 1400875) (lf 1400875)) (node (lf 1026930679425286276) (lf 140753327874156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1153024869706203172) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399558) (lf 89620399226904) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 8707908112678497615880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 8560136023695180660784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704458261) (lf 711647914283483152) (lf 5704458261) (lf 5704458261)) (node (lf 34638307680295) (lf 1144019866924712000) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 9002812830075578630164) (lf 679959) (lf 679959)) (node (lf 2023543) (lf 8781713156148537688168) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 6862963498122637312024) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 1004392885984198664) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 134153036005436) (lf 15101305045) (lf 15101305045)) (lf 3293449))) (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 33538124898341) (lf 9371765736944066543656) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 104462731952136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 8560054953404329705510) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 94567664795780) (lf 13087637548) (lf 94567664795780) (lf 94567664795780)) (node (lf 16174686381) (lf 131952938975276) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 134149948997646) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 8781713125362212110384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 9371720687753653223440) (lf 10671546515) (lf 10671546515)) (node (lf 450585) (lf 139650862661696) (lf 450585) (lf 450585)) (node (lf 1826967) (lf 127554355527716) (lf 1826967) (lf 1826967)) (lf 16846250171)) (node (node (lf 10846928731713944436742) (lf 864774699660869656) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 140200686117051) (lf 12617146428) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457315920) (lf 130855843250256) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 12685025453) (lf 109962437656616) (lf 12685025453) (lf 12685025453)) (node (lf 7969930299079227113608) (lf 8781388844198808289288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 1153035864956862502) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 109964249628744) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959873587) (lf 12214435894) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 1153049057485979662) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 8560172059089269456956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 139651399532616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 97867943788586) (lf 15101272217) (lf 15101272217)) (lf 141304358985975)) (node (node (lf 22542605918217) (lf 6862945487022662680606) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325151) (lf 950357388916310052) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 7674593222366639472676) (lf 1990887) (lf 1990887)) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819194023) (lf 1008898683830009896) (lf 12819194023) (lf 12819194023)) (node (lf 12249124497688531386436) (lf 7231916385199915925512) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080994218402152620) (lf 8707709972986590625834) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956873) (lf 16107462768) (lf 9731956873) (lf 9731956873)) (node (lf 7852236851) (lf 113262180548666) (lf 7852236851) (lf 7852236851)) (node (lf 1744981) (lf 6567779561946705330196) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8707800055974254477374) (lf 16577896691) (lf 16577896691))) (node (node (lf 1548437) (lf 139647641436176) (lf 1548437) (lf 1548437)) (node (lf 9224218816401005428890) (lf 131955220676686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056415) (lf 129754184122416) (lf 2056415) (lf 2056415)) (lf 141304291786976)) (node (node (lf 57727649128457) (lf 774706005648179230) (lf 57727649128457) (lf 57727649128457)) (node (lf 140750441906352) (lf 950362887279837232) (lf 140750441906352) (lf 140750441906352)) (node (lf 7315693605) (lf 7674638258362913259556) (lf 7315693605) (lf 7315693605)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 819742001921966110) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 140752455073840) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1153018272636338212) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 1597475) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040419471) (lf 139649252048936) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806735) (lf 7231970428395444469768) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 8707908131370195288106) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 139651063988348) (lf 11879456905) (lf 11879456905)) (node (lf 499733) (lf 12483264570) (lf 499733) (lf 499733)) (node (lf 134704738771093) (lf 6494019607249497178132) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 8707800059272789360708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311931) (lf 14228095060) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 104465550524466) (lf 2056395) (lf 2056395)) (lf 141303352131776))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 86869740716062) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 6936615357632695353352) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 8560172045895129923620) (lf 16040911015) (lf 16040911015))) (node (node (lf 1400971) (lf 864783498371137576) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 1008900880974053420) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 1153055654153191432) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 8707718983484380266544) (lf 17114718443) (lf 17114718443))) (node (node (lf 14295408773) (lf 8264898028930557345808) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 9371873836529263165504) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038938879508502) (lf 1153025968144105492) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 1153055660864077932) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 7600878297068635340824) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 140752454746120) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 129755123646526) (lf 1040479) (lf 1040479)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 59927477755949) (lf 7379562412976084877352) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 130851011411976) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110232232) (lf 8560081975002093977638) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43432789794827) (lf 107214866579514) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174817457) (lf 7084387493895012302902) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 1153011674090078222) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 7010609522600271380530) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 819734305340571664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532505) (lf 13422395464) (lf 532505) (lf 532505)) (node (lf 1777753) (lf 96768163708966) (lf 1777753) (lf 1777753)) (lf 14020088513050675216444)) (node (node (lf 11342766215) (lf 1008889885857775640) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 14966980688) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 134155988795496) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309861))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709976289488486564) (lf 11274911784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 7010510420318724866056) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 6936768498711723900970) (lf 1941613) (lf 1941613))) (node (node (lf 13892837519) (lf 123156241842252) (lf 13892837519) (lf 13892837519)) (node (lf 837769598262853778) (lf 131953610063926) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080978823360086160) (lf 96766955749396) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347121) (lf 8707800054874742849596) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302683) (lf 1008885487811264528) (lf 1302683) (lf 1302683)) (node (lf 103916399648939) (lf 14227767372) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 127554758180906) (lf 680011) (lf 680011)) (lf 141304358887615)) (node (node (lf 2751782921) (lf 8264898036627138740254) (lf 2751782921) (lf 2751782921)) (node (lf 4362592305) (lf 1098994318561935396) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 6494019616045590200356) (lf 1925283) (lf 1925283)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 102265185058846) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336097181701) (lf 140751649865788) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 1153019372147982372) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 774708756306296856) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583311) (lf 8855256905078282829868) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 8781496930589865377800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324303) (lf 6936777509209513541680) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 936845489248256136) (lf 7084234350616960499728) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 958485) (lf 109964048269376) (lf 958485) (lf 958485)) (node (lf 9003002018649834406036) (lf 8560081965106489327636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 8781695128555888640080) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572064459407374) (lf 7600815246673852039192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 1080987064193646688) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 17181327410) (lf 1810525) (lf 1810525)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 15772115115) (lf 131951999451166) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 8707529810309797806088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 8707908128071660404772) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 819749701120606252) (lf 13624500363) (lf 13624500363)) (node (lf 62125695639569) (lf 8855364991469339918380) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 96766553096206) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 8560226095687728234544) (lf 17114718415) (lf 17114718415))) (node (node (lf 3691192343) (lf 6715389541134645952528) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161190) (lf 9371900858127027437632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023641) (lf 93469494558756) (lf 2023641) (lf 2023641)) (lf 8523849851)) (node (node (lf 88255274378863047984037892) (lf 837753101896597528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 1099000914557960212) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089183) (lf 114362363281476) (lf 2089183) (lf 2089183)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 8265006128515753967656) (lf 11611234469) (lf 11611234469)) (node (lf 119310502109321) (lf 6272631650169745866760) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 7674692302657953431590) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 102265521143866) (lf 9731956875) (lf 9731956875)) (node (lf 106114751766673) (lf 7600923349557583544374) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 1153014972625010702) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 8707718984583891894322) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122774184073) (lf 7379562399781945344016) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399027) (lf 113263120072776) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 107763280150566) (lf 6510288969) (lf 6510288969)) (lf 2089087)) (node (node (lf 12282290311) (lf 113259898847256) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866551) (lf 15839518828) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 17181802604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468651) (lf 8265069178910537269288) (lf 16040468651) (lf 16040468651)) (node (lf 15772278987) (lf 1153012773199069192) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 9002803834970951778346) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 14228414548) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 105565599039546) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 114359142055956) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 8781695117560772362300) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671579283) (lf 8855364976076177129488) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 16107044940) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 17181261866) (lf 614427) (lf 614427)) (lf 9445881521099197104318)) (node (node (lf 26940786647049) (lf 9371702681051725103134) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 950356289538883622) (lf 141300197744829) (lf 141300197744829)) (node (lf 8929278100447367282850) (lf 8560054952304818077732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 8855301933377975222302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111478853765) (lf 1071972722542493758) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 8707709969688055742500) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 10939990040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176731369614) (lf 7600896322462261133356) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858300559) (lf 1153025967338799112) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 7010609521500759752752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 6862900443329807499280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852040213) (lf 1080969471202000960) (lf 7852040213) (lf 7852040213)) (node (lf 729111) (lf 1153018271562596372) (lf 729111) (lf 729111)) (node (lf 134706416615636) (lf 1153051260938453072) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459918) (lf 756688308603781144) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187757) (lf 139654083887216) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820749) (lf 127555966140476) (lf 6241820749) (lf 6241820749)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 94569274638376) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 96766150443016) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 1153051257985663012) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187973) (lf 1080958479508570156) (lf 1187973) (lf 1187973)) (node (lf 11879686313) (lf 116559775957036) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412305) (lf 114358739402766) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946257) (lf 8707908134668730171440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 8855211853688846254096) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 1080969472007602240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 104464611000356) (lf 1728663) (lf 1728663)) (lf 17114816747)) (node (node (lf 8412490009117514285188) (lf 7822284261949826400280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405495) (lf 14966669354) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 17181474884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 9371810772940340330536) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 7231862342004387381256) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 8560145025396877279270) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607889) (lf 9371810780636921724982) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573265) (lf 1153024868229808142) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363561) (lf 9002866895261339729980) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972861642219094152) (lf 9371810759746200797200) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 134151559610406) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 1080947481775046680) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 1004396186398179364) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 6494001601647080685604) (lf 1876163) (lf 1876163)) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243151) (lf 8265096200508301541416) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162629) (lf 8707628889501600137224) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1153019372550635562) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023082331250702) (lf 15033720928) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 958515) (lf 1080966172667117626) (lf 958515) (lf 958515)) (node (lf 1728707) (lf 17181081620) (lf 1728707) (lf 1728707)) (node (lf 9445818464107209818288) (lf 1153052359107919932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269909) (lf 123154966773776) (lf 1269909) (lf 1269909)) (node (lf 9224227824150620029098) (lf 8855446074954330406990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 107763951239216) (lf 1810635) (lf 1810635)) (lf 141304358904001)) (node (node (lf 57727112224777) (lf 7600833264370896437278) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151792) (lf 140752454991910) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 6567833613938326896676) (lf 7047258149) (lf 7047258149)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 10994736881380184383522) (lf 109961766567966) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1026937276495052932) (lf 78074452492296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 8560145024297365651492) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793767399556) (lf 1144003925751349272) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 8781695088973470040072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 8707709976285125509168) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 7084306408210998558736) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 7822347334334842257472) (lf 105015642841255) (lf 105015642841255)) (node (lf 778263) (lf 1153019371074240532) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 1153051262549065832) (lf 8523800631) (lf 8523800631))) (node (node (lf 319523) (lf 7600833261072361553944) (lf 319523) (lf 319523)) (node (lf 105565801365676) (lf 1004393985495842824) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843421) (lf 17181409340) (lf 1843421) (lf 1843421)) (lf 3326217))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 59926403964965) (lf 7084387486198430908456) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 107761266884616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1153014974235623462) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 1080958476891324460) (lf 12953460905) (lf 12953460905)) (node (lf 44535388905489) (lf 17181032462) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856716849) (lf 9003074054247129382960) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 6863008529720864587792) (lf 12282159251) (lf 12282159251)) (node (lf 4362526761) (lf 1144019866925105216) (lf 4362526761) (lf 4362526761)) (node (lf 2023623) (lf 129753378816036) (lf 2023623) (lf 2023623)) (lf 1144052310303654074)) (node (node (lf 10847144912192706764834) (lf 9371810764144247308312) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575607) (lf 14161510460) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 134154378182736) (lf 141302345474257) (lf 141302345474257)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 9371846801737359360040) (lf 15906250925) (lf 15906250925)) (node (lf 8560226109437932765320) (lf 1153011673687425032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 8707908129171172032550) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 927851487487967304) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 100063880249398) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178546321) (lf 1153051256509267982) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 8707746011679214305340) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080595987) (lf 8855337954478412857360) (lf 2080595987) (lf 2080595987)) (node (lf 94905178124558541550600218) (lf 1144024264971616328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 103365502009386) (lf 14564270233) (lf 14564270233)) (lf 141304358985967)) (node (node (lf 57727112241189) (lf 7084306415907579953182) (lf 57727112241189) (lf 57727112241189)) (node (lf 9371810785588751548574) (lf 1004400584444756004) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892547) (lf 8560036937906308562980) (lf 1892547) (lf 1892547)) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (node (lf 11476983951) (lf 131952670539816) (lf 11476983951) (lf 11476983951)) (node (lf 12249124504285802504266) (lf 8560081958509419560968) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1080994218402152620) (lf 1153024870108856362) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879456911) (lf 16107724912) (lf 11879456911) (lf 11879456911)) (node (lf 3422855189) (lf 116560715481146) (lf 3422855189) (lf 3422855189)) (node (lf 64327135043605) (lf 6936714443421567451156) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1153035866567475262) (lf 16846332147) (lf 16846332147))) (node (node (lf 1810581) (lf 6198817661073102192664) (lf 1810581) (lf 1810581)) (node (lf 9224227823600260169882) (lf 13825441870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826971) (lf 130853695766576) (lf 1826971) (lf 1826971)) (lf 141304291786944)) (node (node (lf 7046766601) (lf 9371720695450234617886) (lf 7046766601) (lf 7046766601)) (node (lf 1597507) (lf 1004406082808283184) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 8560081973902582349860) (lf 6778560549) (lf 6778560549)) (lf 3375433))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 9371765731446508404766) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 1044951124644003900) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6936777502612443775012) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 107212048007184) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819161231) (lf 1144006672785571880) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465414) (lf 7674692286165279014920) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 1153049059365027882) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026940553) (lf 5829855753602429288464) (lf 14026940553) (lf 14026940553)) (node (lf 958525) (lf 139650460008506) (lf 958525) (lf 958525)) (node (lf 134704470204565) (lf 8707628896098669903892) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1153051260133146692) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 711652312329994264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094124077) (lf 139652204838996) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 114361155321906) (lf 1663131) (lf 1663131)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 113260301500446) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 8559928836122088685576) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1153029267752779812) (lf 16577781927) (lf 16577781927))) (node (node (lf 1663115) (lf 13087604776) (lf 1663115) (lf 1663115)) (node (lf 62125695672337) (lf 1080958476085723180) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 90169483231246) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 9002866888664269963312) (lf 16040943823) (lf 16040943823))) (node (node (lf 954846693886673028) (lf 8855193839290336739344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 8855392024062220468288) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777875) (lf 1153035863748902932) (lf 1777875) (lf 1777875)) (lf 16577781943)) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 950349691261059092) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 130854635290686) (lf 778271) (lf 778271)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 864783492532666408) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013061) (lf 134149546344456) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992018976014504) (lf 8707655927592038826022) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43432789794823) (lf 954870335869190202) (lf 43432789794823) (lf 43432789794823)) (node (lf 16174686353) (lf 102266795671606) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 6936723447322287325198) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510795824) (lf 8707709977384637136946) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 7084387473004291375120) (lf 1253401) (lf 1253401)) (node (lf 335897) (lf 109959484899400) (lf 335897) (lf 335897)) (node (lf 6510288981) (lf 97867675353126) (lf 6510288981) (lf 6510288981)) (lf 14020088513050138345532)) (node (node (lf 15503532199) (lf 1080947480969445400) (lf 15503532199) (lf 15503532199)) (node (lf 140200686117023) (lf 15570985064) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564942032) (lf 17181769832) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326245))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879669927) (lf 92367298854952) (lf 11879669927) (lf 11879669927)) (node (lf 5302231115) (lf 8560036922513145774088) (lf 5302231115) (lf 5302231115)) (node (lf 62129722662989) (lf 7674638261661448142890) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7600770206283894702214) (lf 131954482479180) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376620322978) (lf 12214829110) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898670224) (lf 97866467393556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 8781587031169715273788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269907) (lf 1080943082922934288) (lf 1269907) (lf 1269907)) (node (lf 138001394393267) (lf 1080987063388209228) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007699) (lf 129753781469226) (lf 1007699) (lf 1007699)) (lf 140204578889967)) (node (node (lf 7046766631) (lf 8855193846986918133790) (lf 7046766631) (lf 7046766631)) (node (lf 4362575921) (lf 1099000915631702052) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 6567806592340562624548) (lf 1990851) (lf 1990851)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 9371783745845017919518) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 140752455172156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7010609514903689986084) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 878296495538143256) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697633505422) (lf 100067101294636) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644899552838074382) (lf 9002857859474782650376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438291535) (lf 7010564485504485965872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 4093943829) (lf 900825486912454720) (lf 4093943829) (lf 4093943829)) (node (lf 9003002017000365523092) (lf 8707655917696434176020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 1153049061915164752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 105014032031887) (lf 8264898033328603856920) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140541) (lf 15033401440) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 104466221613116) (lf 6510321749) (lf 6510321749)) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 1080950780309930014) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 8781695104366632828964) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187979) (lf 837764099630121004) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 113261241024556) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 97866064740366) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 8707800048277673082928) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563219) (lf 6862963493724590800912) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220161174) (lf 123158187999296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777815) (lf 96768029491236) (lf 1777815) (lf 1777815)) (lf 8389615675)) (node (node (lf 125905692598437) (lf 7379562404179991855128) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705591) (lf 14161313828) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826975) (lf 127556503011396) (lf 1826975) (lf 1826975)) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 8855301938875533361192) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 6493992579054663139336) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 8560136018197622521894) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 107214866972730) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607917) (lf 8265006136212335362102) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 6936768483318561112078) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 1153025970157371442) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122707067016) (lf 8855301925681393827856) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638710399019) (lf 9371873840927309676616) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 114360350015526) (lf 6510288921) (lf 6510288921)) (lf 69826975227967)) (node (node (lf 15503646887) (lf 116558433779736) (lf 15503646887) (lf 15503646887)) (node (lf 12819325087) (lf 2097235) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 17181818990) (lf 1892581) (lf 1892581)) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243175) (lf 8855364989270316662824) (lf 12819243175) (lf 12819243175)) (node (lf 13893197963) (lf 6494019600652427411464) (lf 13893197963) (lf 13893197963)) (node (lf 68726792429645) (lf 1153018273038991402) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44533509398543) (lf 14228676692) (lf 44533509398543) (lf 44533509398543)) (node (lf 499763) (lf 864793391358541882) (lf 499763) (lf 499763)) (node (lf 942163) (lf 127553281785876) (lf 942163) (lf 942163)) (node (lf 141303419117745) (lf 1153049060572987452) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579275) (lf 113259361976336) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 1015884) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 97868346441776) (lf 1007643) (lf 1007643)) (lf 9445881518900173848766)) (node (node (lf 57727649128485) (lf 6715389548831227346974) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 1004399485067329574) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315726437) (lf 8707628904894762926116) (lf 7315726437) (lf 7315726437)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957384) (lf 105563719991326) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1026937276696404162) (lf 936856480203276356) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 8781496945983028166692) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 10201096216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176731336846) (lf 8855274919476792344620) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967695) (lf 7674728314962298044424) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 7231970450385677025328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 12885524544) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 6936777493816350752788) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 1153052360450097232) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552427150) (lf 9371702677753190219800) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559227) (lf 17046683772) (lf 12953559227) (lf 12953559227)) (node (lf 8389369941) (lf 129754989428796) (lf 8389369941) (lf 8389369941)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 7084369471799921393704) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874249) (lf 97865662087176) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 1153052357497307172) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1417361) (lf 1080971124496269356) (lf 1417361) (lf 1417361)) (node (lf 12953460909) (lf 8855446056262632734764) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434513) (lf 129751902421006) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946225) (lf 8781695110963702595632) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 94567664025616) (lf 10268893319) (lf 10268893319)) (node (lf 532535) (lf 9372026958916594040896) (lf 532535) (lf 532535)) (node (lf 1827015) (lf 107763145932836) (lf 1827015) (lf 1827015)) (lf 17114816699)) (node (node (lf 1026913085091496068) (lf 8265006119719660945432) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575611) (lf 14161412144) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348696) (lf 127557308317776) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 900812289551695912) (lf 11879686309) (lf 11879686309)) (node (lf 128107668906121) (lf 8560027915313891016712) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 1153025969352065062) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (node (lf 8855301943827363070096) (lf 109963377180726) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595473) (lf 1153025967741452302) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 1153025970828460092) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118757524684936) (lf 900799095412162576) (lf 118757524684936) (lf 118757524684936)) (node (lf 94902964506261946789871642) (lf 131954818023496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 17181229094) (lf 14564368537) (lf 14564368537)) (lf 14093884494345342271550)) (node (node (lf 26940786663461) (lf 10201563160) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325175) (lf 950356289404665892) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 6936723459416915230756) (lf 1876131) (lf 1876131)) (lf 3244331))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583345) (lf 116559507521576) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939109294114947140) (lf 1153014972222357512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 7674692304856976687146) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750792) (lf 15033983072) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094058533) (lf 12482871354) (lf 4094058533) (lf 4094058533)) (node (lf 1990867) (lf 6272631656766815633428) (lf 1990867) (lf 1990867)) (node (lf 9445818464106941382832) (lf 1153055657642852412) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684845205) (lf 131951059927056) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 114361021104176) (lf 2056413) (lf 2056413)) (lf 141304358772929)) (node (node (lf 3288670217) (lf 8855211861385427648542) (lf 3288670217) (lf 3288670217)) (node (lf 140750441922748) (lf 1004399485335765034) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 6936768495413189017636) (lf 7852630117) (lf 7852630117)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 10994736873683535806474) (lf 9371846796239801221150) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630279) (lf 6051171642093026263048) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8707718976887310499876) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (node (lf 26941055115281) (lf 8855337969871575646252) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125265038) (lf 1153049057083326472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 8781496952580097933360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408787) (lf 7379454313390888255504) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 8265069192104676802624) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 7010609506107596963860) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 1153052362060709992) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 950356287525617672) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 107764890763326) (lf 1810645) (lf 1810645)) (lf 3293455))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 59927477723179) (lf 8855274917277769089064) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 114358336749576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 6936768496512700645414) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 17043571204107) (lf 12215148598) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879653521) (lf 11543740460) (lf 11879653521) (lf 11879653521)) (node (lf 62128917192781) (lf 6272631653468280750094) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 1153051258790969392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 7084369458605781860368) (lf 10671546503) (lf 10671546503)) (node (lf 4362526745) (lf 927851479636213832) (lf 4362526745) (lf 4362526745)) (node (lf 1630359) (lf 130852890460196) (lf 1630359) (lf 1630359)) (lf 68727329366077)) (node (node (lf 10847144904496058220550) (lf 900803493458673688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691372703) (lf 14966816828) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441489) (lf 17181573200) (lf 141302345441489) (lf 141302345441489)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 927833887450169384) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 6272640657369000624136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 8781695105466144456742) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480967) (lf 13423108168) (lf 10671480967) (lf 10671480967)) (node (lf 133603213631667) (lf 113261912113206) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353681) (lf 90169885884436) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 8781532987974186729532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595979) (lf 109960827043856) (lf 2080595979) (lf 2080595979)) (node (lf 105016045559987) (lf 1008919572671742028) (lf 105016045559987) (lf 105016045559987)) (node (lf 761931) (lf 104465013653546) (lf 761931) (lf 761931)) (lf 141304358985919)) (node (node (lf 3288670247) (lf 7379454321087469649950) (lf 3288670247) (lf 3288670247)) (node (lf 1581121) (lf 950362886474530852) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8707610890496253411364) (lf 1892515) (lf 1892515)) (lf 3211569))) (node (node (node (lf 92919001325703) (lf 3473791) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040419495) (lf 1080956277868068904) (lf 16040419495) (lf 16040419495)) (node (lf 12249124504285601153092) (lf 8707655911099364409352) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957302050988) (lf 8707718980185845383210) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14026940559) (lf 1597564) (lf 14026940559) (lf 14026940559)) (node (lf 7852154917) (lf 123157785346106) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632900) (lf 8707601874500905631764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 8707908142365311565886) (lf 16443662515) (lf 16443662515))) (node (node (lf 1810621) (lf 6346391613663047041048) (lf 1810621) (lf 1810621)) (node (lf 1548349) (lf 139651802185806) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 134152230699056) (lf 1728715) (lf 1728715)) (lf 141304291655872)) (node (node (lf 97318121824421) (lf 6863008537417445982238) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 950367285326413872) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8707655926492527198244) (lf 15906709733) (lf 15906709733)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p28559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb21bac375030d420e09181390aae054a7ffc5af1ffd4206068810ca0ff0f347e8507d827241ca83dc5a90ef2418a83cc08500f20092065c5af02ca064406780cb02023fd40a84f9389e63e4a83bc3c507e541d609a90738aba054a3f1c86f0fc541c6276840909fd41be01980baa03716740b285af026a156c79d8f690b8a0fb480d8180a00f167c803482990f220a4292506d8e3e1c8c2f64f9189e63e42835c56f200541a62d484d90ab217023f8c7f30fe1419e43f881790be205a832c753201e16da831c4df0b8d3d0e2d783d31e8541862d4904ea0bf046c0a550019ec6400282ec30d0295416e1da839707e541660b283be8b67153426285b2a0af13dc2c5500187920ddc1bc82df20014156263905380d630fa828c0a30049413e0a083d51e7541360358c34a097036401250498e5a400a823c06b029520fe2048dac8f6716bc1dc8f428d531fac3f7887910821ecc41f86a9030d3ff67fe812b1086061c3dec7f30f7941166cd830b1a65410e1888e0ca08320ec3d6c8650f5940fe2ce850c90db21bc4368746a07b131c6df503b8b5e3f561e78fd4a07316b41e381930b121daa81bc5ad078e3cea80ac7350e6617b23ddc7bb202a0fa281ac5ad0e6e0f4c3b8450d89e61432819c1311fd940c62c985a10fd620dc43583e90b721b0c3a3502f8bfe19ea816c3e71ae540ae0a08f3a8a1313cc2845029908220fa813c11105c940960958fec813b16b41ed86a10edd026e04d80090139408e39b839ca0431a1436446a98a2a16da352c6a50d5217b280fc06b0875407639783850e893f9e1c78fe6a037055c050804f1fe93f7e2d28fde877f16bc1df8141032540661c487449fbf16dc41b88790f6621dc7ef40cf827e033a80bc59d0301405642087eea0270e3c7eb50118e5a3cf4801900f906e403643c8876a017169438e83a90ea5402641b8f3ca00f048c0c05005860a052a801c5a50e3a0ecc3a95001845a17b27ffc3cb02823d0a7fec54f0b6d3fee1d585a70b263f5c7f1886d0a2621bc41c85b69ff3058439785a702620b6c1d6835b0fc621bc3da81869fef1c741d48fe29feb048408e80249fe7108c2304ff19eaa1d127f7c86f10d93fb62d383a302c2061a7f5c825108221cc3a2481f903e3fa643787fe9fcf1d147aa8f3c904321944104fe589da151c2818f591e793f8e2d2872d1fae1d4c7f0c86d10de21ea3d5c81f10de1eaa7efc1870a461d4a7eec3d10ed53f6e09a81529eab3d544364fd990821eea7ebc72d0e893f5609a8f429f0716a47c141ad806206b27e9c5550b3e142a314c6290c4e150a7e8c7371f9f1c943b54fc39f861bfc01185ec9f6f068c3148fb69f9b17fc3204fcb834a029412882309f93195c0528253046106f618c861903793ee60d38701064a3ee40e94847834e211a7e3c09f043d06f60cd81d903793f163e987be9f87069c37f82e88ff320d43fc4fc18f921efa7dfc6070e213ef630e85ec9f77109c0124fb9802a0bb2795c64f1e553e8e3008fa29f6f01740e94f6180863d827dac6510cf53ece367867a9f631f5c3c58f808f0f1e1c0034faf8c2a3cb635d863085671f7415947b183423cb23cac7950f6106de0d08605036d21460d081b6883b100420e47df80ba150a339c67305621f7c42841b1834200f412f81b08fbf21a43ef4fad8c1e06ce0d081b29f0b06847c2484782223e3a3e4c8670f911f360d080450c2206da3c5c78b0f991e462e68791108d3eae326821c9f5319e47d3c6530caa162a7d2c2b10fbb1f2443387dc9f471bfc38847d58f9621a43ea4fa18dca19ea7cfc60f1f3b06847ce41b9834206e27cec03d03713e6e20080450c22106a7ccc19d03793e5e0d0860503651f4e43387d29f2b14bc1994f938aaa3e462cf850c9f1f1bfc1754f8d834206c27c5c1a1008a18440da47c390c61f0a7c4c661015a08c27c3c1110dfe0d941754f8585ca0b9c00685d303713e0e2cd85530b851a0e131867f8cfe17443414f81833e01340df4f7b8f422d2e43c87b2967f14943db88651055256637f8714895f25647bd84af097612944b64959967e12bc4ae84a912b12cfe59f8b4309562d2a59fc4c3096e2cfa7bfc1a702ce05ac1754f7d92e21c344bc4f7b899212f42588b60895f258c4b384af12ad3de60258617037d3dde5868f75868a27027b9c0ad0b153dc637f8f6f8c021c3a401c85f1005191e2d4855909b6170a067c0cf1ed1191632385cf0c893db62d484f30aa6150a7b5c1e303ae315a7b4c16503213d3e2d58f4e9ecf19643574f6586f63d8e39d87390bd9118e0b7802488bb118c295845c9ec31004283860d08393d7e0d086110371196632d86590b153d760b3816900493d6e2ae81569eb320e47abc86f103d3d5643788389ea7119c23c4f5188de128240cc5ad0a861d6c2c547938f26206228ec5230a3a1d4a7a7c423093d3d3621185a9099a126a7a5c7370ed93d2639b870305d50dd63a981598f762104440414f82b214bc0a7437386ea16241b94f478c2a193c3494f458c0218fa7a1c17103253d061d38f329e7f1ae435a8eea9e7b16842a3858f0b6d3cee0b281929e6f3cdc1a28f3986762b4279bc9b91e6b0cdc4d34f338262061a798c591098211e2797c5910b4213042a785b28147028c053858a9e5b01040dc4f2b833e0d3c10e4f2982220ba2793c19b0359) (ReplayFast.packedGroup 6 0x1c428b4c87921bb048c2ab90dca2cf1cdc3b851658272055a8b1c4230931458603f813702a1457e2b5847ca2bb21cc8add0290b714566296854102a1455e01f8418a2ab15040a95153818606228a8c4211f55453e0cc914d81b2037c012514b8116053a8a4c08b02ad451e38e90e6a04302f4075902109414516308841ca28704d47b451418272054a89fc54102ad44f640b883ca27714842445139875a44de0b090d0a18f04dc86351358ada0612899d00d10221cb434587510a3e1232065c135019544c6029821283270f640c9512f89e6142c896c03f220144ae40b887f0ead44a63428750a24f0ec484e5125807e106a891c7031e51448685387408f1f1694096871d0f1e22043a8511f8d46126288ec48720ce1d4288dc6a10ee1446609580c302961eb4431511781c23da288ac0a10175444e2a08192a22315642e1510f8842030c43188010879423e08d908f221b165c08d910c8397072c393862aa21b1c34281510b8e4a0f643b850d982c24362884c04f0129441e40b87b8a20b15b423c51038ad61d42880c0a3017541ae5a5900d20d63cca434c55310d143fe2f6846d0d2e126240fc43f103e13fa431c7b7102a218a82fc54b20bd43f61d990f3200543ee01980bb0026025287cc423093543de2108488a1eb00e420c46478b3a191a433c14310cd43ce4408fd9031543c6351849c9eb33d6427f50ef906e2d2c0c2500fa01e16da876c4090a0211dc875c80b1045428e2ca8409214614023c9c79310c13fa63008f450bb61c4221cc4391fd211da874c13b0049439e3968752a1cb19a436350e38a9e16ea870c52f1ed1437e2048db0a1bb167c285850d0e33183420d47138e32174c38950db8b3a170a86cc731075a0dd286bc56d091143562fa8f268f1b16d47ac85028b9b1e342e650bd8c06106a847c7ab02953f9e0e182969fcb070c1994fc78386085a7e1c65d04613eae23384869ef3010c20d4f6b83860caa7afc68b090d21e601a80390a1521be02a854290d3166c2e04867827a0092432c4a90cd211dc2438811100d218e2d190bc90bf164c7f346a98b421aa242bc58f1fc9214e0d38fc2909f00f47af4845853a423a0d6c5fd035921060ce8fc6906b07847b5483383d23de23f9c19f1f5506262d38188837706740dd45bb8b4216ea0dfc19d037d087e0cf821e843b067c10e4221833e0882207c3ff081d10461ff84108913168c244450389da140a27fc4ed09fd16e62d085b88ea716943a9418d8b4e06320c2c5a70309062e2d3818a8eab16943aa47518b4a1d423acc5a50eb1123e2d1848e891b168c24644878b46121a245c5a309151f9e3f987e68ae321042b8478f90821e3a402c84110091e2643187888f33218c3cc47f790d21fda3e0c8690f81202e42f880a8f4b217c3d2452590ca1492415c86f105520264378808905b21e441647e190f21f823f4c7e910ad20c63f4884e8ff71fa43fd479f906a1e7a3cdc8350f351e1e4338786905f219c42945cd908a17322b8c8330ae120b64178570905720c42b84525905614923c7c82d0a49001e3c780068f131e2400350878e62058484341c1833a07022d9c5a10b65434e3008710a1a304c40c3c5a7030d433e2a785b58b4216d2866c01b05d5432e0b2813503251d5e2d287569e83169c7a05027834e409a7e9c4f31fa53ee63138fb89ed316bc7b44f8f834e3e3a7a5c5ad1e953d462d58f509e93069c7a444178802105a382c4f70e09045627c8114836b06840da41d38346074a2e3c5a90b8d17162d485c48b8716a42e145c18b521702287c4f30a1d142e279850a88e3101423844198802106220dc4010835126e2d5849a8b9316a42e4442d880610b2118c1a5046112762d5849c893316ac24c449f8b56127a250c5ab09411dc62d687708ed316b43b4476d8b5a1db2175c1a705d50bb60d382ec85d3069c17442e5834e0b92173c1a705cd3ca60d38f28832f16bc0cb41918b5e06420c9c5af03251dae2d6876a8edf16b43b75085879642127e4c1a51f913e260d28f88a19302d405790c7804a3fd40998150a0c7167483150c58b3a16a42ac84d90b85430e0b2814107aa06662d78198a09f16bc8274f3b8b5e3cea860c4250a85033e2d780cf015e03ec012813b1ed142fe25f86691e2942f60c2856d091142ee06990b982e20f3c0cac5af032940ae2d683d9205542de0e7862aa16b00cc04950b38bb61902858c59f0302049408f90af815e0092856c5ab0846150a855c7e30f6942a6439880d90822032853c82510e542962108f5308763fa67f488089fbb16b439b8fdca147207c21c50a1826a3d0a2dbc5a10b6d427e29f8460a13b169c0958186a1371fac1f4480190ca200284cc0d3021921de43c85a510ee1d4a84bc7310b4a0ebc38e87529fbf3f7c28a851306e9425627c8542a0c716a48314fcf8b5e0f647e747fd90221ff2280c4ed0a01424e210843c8f4320443d0478d800e20d43c64ffd8b4e3ff2799c5a707663cca83fc5ad20fd42460fe8c5c98d714fc0a84825908220923d3c7f30f4d316e64e8c5b03ba31aa408c8791021423e15582a912693f562d48fd490bb217c42e508d9b560f8c6ce508b899e3d3a844cfef0fd9421e1d883758b4a0dd2842c5af028205c40cc4fd18e4a16b41e68fd10e6e1dc4832c6a10f090cb62d085930e5a4192195c32b0a82)) (q (ReplayFast.packedGroup 6 0xe8c50352d38b5a16bc1d083a7141d47562be857b0b5a16bc8ea83dca58716b42d792c30b5a16bc96989dd25ab0ec452a52d38b5a16bc1d192d1874a27b2504c3b3075e2822960c04b25814b3e1d68af08383012c0e052cb8b5616bc05092caa59b193c10f52cb81f64ac2964c6bb258f185431952c5809a4b02961ca3d13b6290e1d58a42a58318640df52bf8d624a7a95ec0a101cd4aee0268617037d46762a3919ca573293452484a7148d4ade0df92b58c664ace41887d0a563013c0734fc59f8a087a957c55b0b894ab618283091c314aae0148f26849f182c1278680a553112c7cd52a787864872952c421095a1222951c55b02a54a8616183f29beb0c241798df49c130c241798e08a53f194433c529d99ea0c246a15185895646128bac54922e94a6e2a684ad0b694a662a69262a52f15342dd512b8d163d7c38e912aa52b048c2cf85570a16143430680b5015e106c04690c702a14a4e01c8603089e106a948cdc91afa1b046e1528f93a20cec571528d8246142a940c85d1079318663081ef03c607ec6254c61a50207d40ee8c60a5034a046274e699cd239e470982351d3539a67348237048237b2734cdfd047639a2945cc411aa2076c69d528982220bb2943c6cd1f99387e94392891c3e091470752898482090c76952879bf23a941238e949d030d44740478d8a8e1e32749c7a71085380e01e8f8c9a2b3a4c17a82f305e23b0c68a91fd1c0937c66f88e330472380a942c2f11a854a0e043807f00494a060f48dd4a4ff0bc469a4e6384123e326f3cde71cc63a4411a8e089cc708e411e8df49bcf39cc73182431bcd49f693e8e0b061a33ea93ec30b0612346a93dc60b036549e62cd85530b8949de245855f0b6949d6296809ca4e716442da52718b2212fc2da526f81d632f2003c007082149b60d181a1042949ae02080450a1549a62cf8508a36346c42db51e3a3c620e2933c59f241d499631c869d0ded498e2c985b4a4c315ac243525f832e161c29f84a0a2e3119c345847d22e21d42925c6ff1f7d412e916924b1e7605940ca8125027e412a92ec7110c1a142a92dc5770af20de292cc7110a1d495e1118264a4ab11bc01252538caa11c2928c55508c1493e01d803f0a15448e1bc912306e549362ff8214a1633d748584463a45a065c0ca813f08c5033606680d10049492e2cf8f3b245a0594297813f032a142c050803f004947be01e91eea4931cbc3a251c189864702923c2a71af549164278214a487457c3a052418a9e16da067c0d5021a02d4067523f90621f1a91ecd6f1ae20d446ac523b82e2065291cc5f51e4e3f040df52378bc21c52901c08f2405483691b920d05fa0be4699523799ce360c1878d30865b1c741964ff987123fe2855d0ab06b548d63868856a15f02d4857523382361c346795231a302103a746c2351d1948be09d87b2a45b04ec79d522b82ca0602914c075244f1e6c4265225892e139a911c467091548861118372a43f05cc17451e5825a4792874c13f21d13d7e25d846708423d7a90ec0d30329486e3868ae6a0731ddc81c52198786034c0cb5039a4321714296852f207148662bc8577078e444c1e3876aa42f1a8437851d9872a476290ac6690e5e1d1a909c0e5032946ee8dd818ca423059c0c0520f82d60e5c0c051758b2a10248ba520d99d20bdc66f45718ae221ca905c0eb1975446621091189fd73fac281520984620a1439a8770a40f152c2cb870d221a20844389018a40b19c43a352038c7a137422e5201846a090c1208e7aa3ff08ec11e8e9ca3fb01048fdc60f037147e6005801b024d47de38e89a6a23301ac88c461d8c3e18742a151f58d5e0a4a8f9c58f0a0547c64e7854f1701478e404847ca08708ec1208e6e9da33b448f190431d95478e17d82ff1c353b4671c8ed11ded47868ee91e290ef21dc2da51dda3ba0bec8f051ef8c1609840dc51e39b36478c6c551ed881214028f5d0a71fad47a62048ef8a3cf165c2cc8b64a3cb04ac50151e385ee35028f0c3111a6147768ee8d82a3bf134c2e351dd85fe34ca768c2f71da1476e2ce85c4a3b30edc8ebc22306f14756111837aa3a700ec09351d1881236ca8e7c5590b89473626585b8a397024409c8f5aa31305ac8c451c9882a04947e951aba356116243bc877106d471e7f787b4a38b002c04a50ed8a9243b27e3c2bd1f8d001e3fd8006a38702a401251c18cd211f28dfc4d30d461bda8dec725234d46ee883848ca3731a843b651b78aea17028dad12702c20ec439887b78f6a1edc3f187ad200b052c80282f306b546ce79e91b1a0d620da8d7c053216946b600d800d017546ae01c841ca35310142c551a78d421dba8d2c6a11e95468e7ef8a88a3430e5c8cfc2c5076e0fd28cec58f0b69466e2958498a3331c3480c5197878a1ab43b75195839a00928c9cf3d21a30eb40b08837169643427efc16107621cc47ef51918c163e728c7c2bd231b070c109518b838a084280cc72f2031462639b8376a30f0af451a5135818644d4245422d845a0de28c2c0c301e5460e0618184a24f058489351818ff61f1a8bfc609083545f60b780db032110b62168542a2f7102478350d9826243628bcc86b0e8145de06190f6a2eb13fc8758480a2e716547a990eb09fd45c64068880a2df1cbc416513ba27606128b6c35b0fcf1f9c43a516b8dfa) (ReplayFast.packedGroup 6 0x133c98753598e5e4d629aec6750bd93e562968f94a26344c404a535b877a0fca8cac297232a0a529acc38b240946f61e0877523794d5e338847ca637133c98d53558e62130443b410f82ca3cec0ca80a1021d2b262cf855715913d6625c84091eb216d29a9c60f0e214d4635687710b0a4d3e24e84a1084613aa9a6c75d052d4d2e2c5865926953dce2d687371ee60de21fac2b707e94d2e3568470a4873fbc40485990ce2490a9a4cf9b0a1d257625c895ca68f1c1c988c55726214d161de92a0a687109c991534185a2416a564c12321ba21e40a84a0f8256421a503c3a707462b224ffc9ff140e283a99fd08907d13fce2ac84cd1fe54cf642282a314694cee23380c3030a441c244533985560a9451a515f8ac2457a99bc11f024a009299ac6690e854cce3368671160521864068860a66306940528024a3eb18e431d9014a3a71a841eb82969d8f134c35185c30a56127a73fd1d3030139ae6ff91af1cd5334e1e88737199705ac1cc91d69987334c661823b199539ee2ef81a50bca47d2739ce731cfe3b341a88ed29ce73b1c73d834d1ce53b1e1aa834f1d8d4cbe11885d103714cb620184f50a854cae33686c6a18f175c2ef863f24d93a26139826f0ee139b629790c69be337c47368243046a3a22736cebd047a39b2994c5d10bb2190a993c13302294c96293853502a54556296915498d714ac63552fb884e017a462c08d118a4bea503c3a3140d4c8e230845b0c061072990c59f0aae4c5298fc04f0066025a7eec3d11fba41948b3531d8aba4a34091844b02a125ae26184bf095225aa333c87b0fc60d6a205c4bb0cce102c23b531b8d46458a8b7c16122dd452609c9148a6330f5c39281391fc94c5e09b808102a14c5694693110c1a493c20d53138456088c05d531182463e4291bc5d1246d43e606b84d121f14c3e3518f4ea61b1c9438f82e8a5cb156426685c2a55b19a433889f6a3db13542e1852b0a5e126c2c3819097df16548f6410f827e043c0124a0787420e945034b9b97362fba90ac599242948260549208a11f152c84750fd826243f2851c5492145217e386885ea50f068c9724a09875228223c6c58f0f19093e32b824ea3ff0c3495651af846a47fa607c59d181d402e396900aa21b08148d7461b8c364a1a731c0371cc5064e0a08192835b152c886419b833606b27c3c1a71f0d4c2e09a87b297ef154c5fb530982724a8a930c68b24c21d5297cc35b0fca1f8c7ec887b25f14c1e3dd8188a4ab127c24e842b24a94c162d984c5107a21743655303895a108424353019696169c3978fed02c2146c416486588ce16644324f0d8802179c2ea859f1e19487623392a4a05b0e1490a4e3387c240b2473c1652439231e0b292a68e9702dc200928d0bce175438b88c722960b443a588cf872e0edc1f948c78baa00440dc85e30d02100494685e70e2e22ec47f88ef11d2229c0d5870d0ce238ca462c5dd0baa190c63086408e97239c08b8401251a1d2c47888cf070e4c0a3a5c11708024a341c99307118e4c04982870d0a062084438874b0ce22312983c11708024a344779303a60a4c0c39788fea60b165c47f5303a60223fc7f5c70d1fd54c062a3854911ee23848628c6691cf239c1cd88ba91cf239c00885d5016e06e297fc5e30baa19e2473c5e700460bac8f048b3916619a433888b69167239c33588b2a2e312a48b8528d8b3e4a326f0c5530b361422633c401080617742ea855909b6116422d808f0c81316e6338c5b03d207d46f052fd8802179c2ea85571e1b1c442844f0b8e7a162a72fc54911dd38be7858ead0d6e3c326fed27d05e2340264ec5890301319e64e8e5f03b638ba630c4dd25e920d66308dfd106a37740f68c66a5f71004201855d08bd4be60b0915387621d4c872c523030d0db61b6858a9d1b3a3470348e38e4a439246ec3b122a5236e46d84a70972237246dc8e3095a236a946c55725194bde2c884a708ce478c8ce52f58802100c046855d08b537f66308c7d1bfa076c722512184163e5a285c59f0a15439609c8542981f13542e34c058b2e44842814bfd898643925fcc6850c5a1bc25fbc59b0a150d660e183c906650d5e1ac856f06ad2fd61538bf48e871d0c2b0874a97eb19ac3634bf38b3a4aba5f0c5610ade3ff25ecc3b307622a225eacbd917c22fe41208bd497c308dc5f04bd997fa2f6411d8bf697d70edc7e44be38012004c05d4bd394aa27741d98a36974b00fc5d1c60908391a765f58c0f0482301234cc69d0d3217b25cec5ab0b52139a419c1a7034a0dea0cec19d10652e6e5cd86eb17ea2fac0ed8ba497372e745e98be303d22e6a5cecbf3173a07745d14bf383b607d45f951af820a46ba979c1a50462178c0124be1846a2f82978cbb1177208d45da52ef97622f341218bb8a5db058484e52eb8c0a0834970c0370369081e10392e094170eac1d28a0a8afb15f42bd91d6a5d31884973c6dd1f994b962ee81d100494b8e029804f052546561129194a5a716b42d792d325c62824967d2cf14354b8e96985ad0b5e280456a8ac587622b12970c62125bf014c0e952dd8c9a087a5f7d2dd17de2e840ed8bd8a5bb4b740eb81e117354b765ce81ed17a500d601a8096a5b7012403a50d98e3a436296cc42f09c14b5e13f8334a5a716bc96989ff87560ea41d289fea5a716b42d792d31592))) (q (q (ReplayFast.packedGroup 6 0x456e8ad8880a963030c87e54af90222d2c06190d78316062429090d6a95b04ac0c554ab8a9e510aa4cc3c929324002a54c2411c5550ae01e942aa94f14bc19a51a989ea46a2a52c5930e8d528e26585baa9433d742c54aef870e2bba38ac5d50bce1c52a4fc5931fad527616e9326a9371cbca27c59328864d967aa874687070e0ca2740dd81ba4d92a4cc1cf052d525e319840f292b1fdc4255135818644d2a49c2a7265544d689a8521091948269048290a923046c3c650578bda3d8c82b513b818644eaa47c185226a158c4088837219d49de3dc8b4b102e20dc93b548d8c6e1172840c2bf2101414629a813720a1495e15c9256a91705640c654898246053a89fc52d227d521e25d8f5f0d16119c2108815223a159c2924fe7817a3f9a419c16b1065521611e8d5ca907350c0eb8d56a7db070c9f641c98392017aa40c7831b3951fe15283e88d531aa41f4547d8a56126aa3dcd8107ce3672a3cc6e91b3951de3f487d094870e8c521547587ce35ba9b5c3c926d551ce0208f8ca2b345643b8528182620e9c0c54a078756281a364d2810d9151c60f092c087c30f841f28d70a8df4cdc7c94e339c66363aa36c1a7034a0dcaa35c0410c1d51a62ad84df21b5519e21084a5087551961e88f4aa8c7182430385088b9b206c3de8184881b10342e654618cf637c2a2fc5971fd51f9e3f38746a7ef165c9fb4ffd8b263ff2a2ec6eb0f09516e0278024a8b315d47a654578386474a7bdcf7b031151562ea8024a7df1c941eb93eea8a71cdca20540da81a20e299ec7f107d12116422933d2672249a546c6710cd22a3246ec16111b951461c8944f85460fa2a26c5691e81512e0518470a7ff11dc9fd87408f771eec0c34769a7fe1a7c26985750aee126429e8768a2a312948a854498d4a5022a23c1c30e4a0f5c1994745870a1cbc99f8744a88b136c7c154438b2616daa20c6a1281150fe3569408a87b19c48af9204a8770e9c1e88daaa87316643a3856b08ed50de26e86f8a86b16c47e8543399a60b5a562c3b3158950c61e88770a85f0e640c04f739ee6162aa16c3c903860b0414b50c18e4e4302a0dc0c308ce506aa15c24d26f550a639283cd22cd4a5694684012529509e1e48ccaa40b16641c89204a84b166480e541188ce030ca08542388ca20aaa10c1c30429203e261880f2801507e2ac84cd0b815076132866508f9506e0c591072821506639283d728093dce39b8f73282f0de4330c66108e1505606184670b32169c0b083a30e5e062428b87b50a3620aaa09c4d31f0550462558488a2ef12f42339176a81f1dcc8d2c3d1234940fe2a9903e88b7156421184cd08b53eee2018fbaa81b3fbc3a1480f81ea1e9c4075323a64600fc22d53b98aa6493c9dc540b8ee641fa8d5c4cd084615648d58ff2a8131c941eb8770a34f1c941eb91a69d8f035c76354078166219aa02c773234d500e35186f2a803130c336847c9ef73dec07a53ff8ee6477a9fec1c30582474a28bc5a708ce030c255933b030a145c856c82b0f6911be392859d0b5242b421184cd0286219c2e08f5d08de162c3ae8498a7f7101c3838de0a7f313547c153f782363faa9fac72507ae1dba9f9c2351c352bc6396872f15e14fc63b99062a6b316649ac486d8fda15bc43653ef8ed641943b853ed87920a5a9f5c1c3057e0a3a9f4c817104532762bb8c9ca7cf175c2f48710a7cb1c9435081c30ee21ccc09e53e3807a183a8b6d16d20314f862ea85e70e214f7e786924f1eb919062ea85dd0c814e8e2e793a2a7bb4e4471647298bba179c394932c9cf7068c73d4f0b8bce178c2028f0aa7b717542ee863ea7b310142378ff48c3b187431f45df8bae177c32053d78bae177c0d181a10c7e084a9eac4a10dae126a7f2c1391fca04740e193d386660cac39082ea9fcb04e48aa8fe4a7a3048c946814f012200e486e53cf85920fea8a2c04522894f361d98e1ea79701ac62453c9813631229e3c5d10bb219029e2c4550c894f0e0b382eca78317442e9873ca77f044417553bd8b3e143c7c9938522494eee8fe8f9b1bc14ee62a9903f0e322fda9dbc44b10f2106a9dac1750b15233e16188cea767090471a53b180f607241084481873619fa23dc47b0abe1202692cd25061e38829d7c1c505253d1610c82110c423d129d4d3a90c12162c39d8678a17b112485e53ad857a0fea9d5c16b0e6e0de224ac4950b154ea630486550cf14e9e15e83f2a74b0e6c33f8dcaa747176433c53a1989249be9378d80859f1de416783faa73f0e246cd535b856e4d6a9cec6fd0e794e6e2e885e10e214e660618488a72f4e0c7df5395809e024a9c9ccf10292310a9c8c1eb1d69096612c867e827b0cac199813d05d54e3e0e68332a71b0a9c75e538b84924dea8c1c60d007e107268cc12b23050c861788d18863f0c8418f8542a2f31cbc8b79178a713097433f53878a52162a39ac5ad1f1202942c5873504614e1630386090a1d4e0e2e985e10cf14e0616283faa2df169c8b7537f894e49ca9bec60b03714dee05280baa6f30b1482d53778ce20e4c3a1460f8c1e21429bac59f26933e4c9a453738c0e1c3a9b8ce7d1cde09046f9536f885612829b6c59f0b154dae1118294a6d3167c92ed25d1f214d9e351849ea6cb038c01253638aea161c0c0536184ca02ea898d13104314d7e7aa9018a61f) (ReplayFast.packedGroup 6 0x14d40998df50b5a0b947a48399220102062ad80352a56189c04480810886160c0b4816b02ce515447182e51be9238e2d688e28f3f0c046b74035806a189e31386838b3a156c8b4462797e61ddc0a6c7131afe55441a18a770e1a2a0a01ad52b17e61ddc2ad844308964a3438980351afe160c2d6955119ca05340bb879e806b156ca95844b251a1c4c2668443006a2fcc3b993c50b3a16b43138bab1a1a405c68986832a8e343c3598d110eba1964a25d44b0b15189e0a686268f3f0f843b185428c4f16b45db88190a8616143b187250ec2189a01ad52b020200d404484cd0f3d554e5db88188f3f013c05080e707b61e7a01ac04f006a3392313c771052e189c96f555196721c34594554f8b3a4142aa6c8ef0e1a23faaa5c1a3034a0a4aaa4c05302ad551e5c9870d170541460999050a69716b43ae934aa92b19642498470892b024403f93d727b213920c7c18f092946be2ad91489e7f46bc79f8ee30d663b928d7cee71dda1afc7784e65a92a48048d78e64a92b37dc70a82391bd1207e25e8409103d398e21084b1018646ea2f8c0270be210d427e8411292a18d20e0c02903823f04793425584aa398aaa2c36505d5550e34584b70e5a2ff442c9541902240347d5851f0ea1043e01d810eaa7f0ee41fb553d897e16e2a5fd4bf10e554ee1e183f2aa733d5493952f98e6205841d892f8aa6f1cc41d78666aa6b0adc1fd466785b6199c84b553383860a4aa98c3c91dad45b6397916caa5f1cbc16d838922d954b61ed90caaa57156c86d509da13a20daa94c3cb219554660a08f3aa67f0f54a8c4fb78786432a7d8c13701023d6a764cef31c3608f473e4e3387561d5c84d4e19a67e40b21f0c3e11c6538361db82309c173ec44204d1b9a3633a41868d9a9a370c141838cf29a2f11d4219840e8cfb08cc33e4cfb889e363c1a683551ab91f667068d42889f0d341a88d5e85ff3edc0e9805b0a850bf6227952485f30be417e82ff06220bdc68d42f98fb20be470c83011c0d0be617c83131c151f6667d8cfd05f6340217fc2fd1a2e0bfc69042fd862a0c3c17e8ec88f3f4e5402790cb01cd0326064879f0fb1087e3e887db000b06fc002821eaa4f36746d583eb1b0154963018642aa4715642e053c981d201ac9e455218ef2477a909c3c324254fa65f793e90911547e1d9912aaa3b045c984551b8d461bd2a80c8092a0105b60b68190aa3305040728196aa2f13ec20491571879035626a80d4a76f4c44946860d0246167c2ab814f276e3e0aa8ac3d52195499e0919266aa270abc494551183b607b47244e0d99ea0bf46c64d1daa22347468182f91c19347618782f71a39544670d8d2305fa3b2aa87cc91086a3b82a86c01f002202eaa85c01d001e02eaa84c60d2249541e35d86c11e45419e1db90668ae3119c2768570a4af27ac4f3866913c10e561ca9256a3c7119c253866923c616e2a76ce391d273a4c07a54d7a9ae53b2a82c87320524672a2ac1a128aa2142a81c6ff05cd54062048478a9ff058409883ad031953f62f9819d081e1fdc3e554eb8bfa1fdca7554fb9a6608d46ae4f738e6e16b47b954f980da12f461f54f78cbe08c2a50c14f02ae048429a853b026e5282a7acbc3178a162aa79c5af02ca46a284ec811201a122a0acc3ab0e5a1d540ac909ca9e31ddc93c54ef82ca44540c854ed9a5e07e469d419582ca0652a6bc1eb03e635e2917cd4119be13f469b442d8c5210b28f6c3df1e6d419e15b839507e538e62c884c10b712cfe69483091c711d4e0b283b9245e0e5c9078e7f024a043a2bcc7250ee1122e246848b0a3e440a06ac0d523da15d42bc849b0a7e06422e6c5ff0c85159e2b3875310fa22042928fd90ad206322b3c56f0ace2cfc0c6448f896a44d441b94d70b9906260c581890a42148c2b6856f091e419c3ac54eb82361042a74c00d00160d9412582310bc20baaa73c68b1b9153963868fe39fd6144c7f154e38eee0fdaa69c16107460622a57c3ab295d1e36386878ca8934054a2454afa01a2d2ca69513590222d2c89a52778f7249dc40b8511091917362dc85bb0abe1732a4ec5930b71441e25a8a07a95e20dc88349ff940e27fa8dcc3c5237147ce2a391f282e705cca4e4bef8a922fba98fc0fb263d4c5e2ae9316a04303b4810512f8b3e44ba858c0b52161207e2a4881ea14b1294852502d8b3240b2a70c2a715314d7e28f8758887b164c9af9442883f0ab431780f7087a02f420f5129a0ba3f5a20fc41f0a3e44a425054df8b26537641c94c79fde531aa6dc70d1fad454e0b0900d16961cc48a954d9a48220e47ab81aca9a31c3457e54b5826252d2883c0c3096a53442dd85630abe14440c491072731173628a85cca9af158c2dc45cd81861734245533da67a210aa66d06b2999535625a94aea9a706240c5856f0a39534625a85b9295e20daa67c33b15a543961e891668eaf2d2c80687550eae15bc87253058c5e4c12a59c3932965533641b85b8a997008c00881268f6318143d85041a082052aa64c35f0665531e3a083070e8d53163968746a9872e5ca5b8ae6a98324a40358a5aa8ff0e44a3f52618eae147c93054bfa052510aa5cc7a90f5a2d2c41d94b8a97b164c2c78b84a3731dd48dc54bba0523f64a5cd2410ac64272a5bc54f02560ecc38e91b117c2158c1ba54b58e3a0dd2a59c66b0e8d)) (q (ReplayFast.packedGroup 6 0x102425e91571b593a4e74985b89fd704d47b48275219539b62cb85491fd5196e303867888e3196c2384e0b881219c46d84da797e600d43be4d13a03221ac4398b4b20523fb428a94429a2305847fe4a8d8eee0fe253bce6d02ad253e0d381a3065521060b8873707a60de2002c6190c9e00122e5c7c90fa63e042e5884091f706fc9598630908b35646b8823b1a5d20662ff86788fdb0f6c07287710b0a1624250853f03311bf60488f5a892b4534140922c887304dc88b42a18386515c3509208806b10e43f68495006a2fcc3bb82a1276e1c4c1c78d9b073a096c6cd42a188721fb424a82a1006a2fcc3bb87730ab650cc39b85ad19a64c6433f86fd0e26372c19b8a8d15b51fb62ad8bf30ee6125415084390fda54b451847ed8fda2c141d1833715ce0f5c6d490830e251fb65b78b930b5a1cdc669867f0dfa2afc389866d1b9512561508439006a2fcc3bb87730e0e4c44aa38495214250cc31387ed170a334c5b7867f157e0f4498c866d24360e9c6d247ed806a2fcc3bb82a10ee650cc383931108720e3c3868b650cd21fb41cc867f07a24c646d283a715c11fb69c48d96892b1c1c988849508721c1c98887e707020a847be8bf30ee6551c01a829b2a5620641d18161099a0fa43dd87ed02623d5c7f7884516de2d645c28ae717de102498c83d7062a367c3e68d34908b1c348168b64903320641c087e690331f9c1d18161260e030c5be870d16e51f9ea688b048ec736943598da68ebb185c3268e0a8dfb048c897451189ee0baa24ad52d0c4d0a862ad8bf30ee60a84a9584a3006a10e4085864702ae04e424a833715b5125609c814f022e0cdc5728ad715c22b9c334859917de43b4410856b10e20e3c3a34439aa56128c5f987770ee6156c2ce84950c8e10e224ad52b09462fcc3bb87730b3a16b40c78495099a144437e8b1716662ce45908b2923ce19a423384ed0d062a747e98aed22f241d450b45118946048c08b818f12a22c5c59c8b211652479c2338683153a144480c8cd315d91446233886b10e6204441285030a224e64a968a168d074ddc8549356892b156c5f987772a56128c3b9859d0873063c58b8b3316722c343349175262a2ca2155c3ad2a5d06463178dc4831f1c1c9889550814704d40c8403597e61ddc051803511aa063a01ac2ab014600d4a958bf30eee1dcc266952d0871124608b945e8873254450b8b3316722c8415382ad01862a745288cd326322bb4568872f07120584a7f83ad05b642aa0c7c2ab014600d45f987770ee6156c2ce952b09ca063c4a88b17142e2ccc59c82a7055a19a42cc8a9d14a2334c98c8aed15a21cbc1c48161075a0b6c3f3835a831f16b40b290cb026a064406d87630ebe063c070932d09f23fd4012803302a10aae051803517e61ddc3b98b330c8e54ac26a84a3162e2ce45868b210cd21664233842105422ca42a4840908721aec43242a18c8e05360918683029d028e0a680a3054202dc45c42a1814600d415582af1111028e01a82a105562fcc3b980a3055e4c645d542ab829a2fcc3b9952d157600d45f987730146334c98c8b01145a2b947fc8b92854305345f98773054202dc55d42a18ab616745f98035029a54ac05b88bb2672022c8648009002a04dc06895490556017c298808109220a5a0a6c03505460a945f987770ee6156c2ce952b11f625dc26a82a104661d7405a810702f6055c2d6849502991d7605a85ad0302041c811814d02a10a8605a816702d605a415082ab82d2059c012813720f205d40a842a1846600642ea85e325fa1c54aa692f303725182051c0a32a2629f2051c2ab055225da02ec845153a017452782a71239017614f82a1129d00d6a9585ad0dfa29dcaa68d13006a01743ae80a3014e11c42f28ff48ebb028407f91608147017468981750b5a1bf453b8bf30b3a3444aa6875f0eba0a54aa580a51fe9017601a8d1302ea0474090855b0b5a1bf453b954d17e61674a9581370146431c5db88190b16124402e934ca18f0164aa940a3826e004c2d6857f292a1984248829500ae0a4201ac55b006a028c03fc13700fe055a051c5ad0ab61bf453b952b09aa1334689817b2a9a2fcc3bb95510ee600d42ce80a3218e4f64a5084958ebe0f82051c17b0b5a12549eb83e11fea1d943af80a1094214c40514d138ab6344c0a95161aa5a039a7e9c16b285d344e2d686fd14ee55342ce8fd30b12344c0c04fd3826604e42a08535006a16b437e8a772a9a2fcc3bb87730e261674a958fd3017245840c0808128620e728b0c03d02d605e417282f89fa704cc2ad91610b3a4cc482885d7034217949eb85350b3a028ca958647099a02ec33c814d02f2099237ec59d2a56156c9468f0d02464c4492793692a1217a437e954f2639344e01a8bf30eee1dcc2ad85ad02f6053c8b08153010e024409993d72a9e00940599022892316b43b287630ebe150c051858b092211c433085e5004a017402c82929a232edc2c54d0d8e1a2d92601c7fb0e1a0cdc5704bab866e250a53bc7131afd1fee19b8ae68c4f28c43868a28810316b43ae80a3292a162a01ac03517e61ddc040414d8a6a46a482880a30b1602262f284708103053c091814c80e71fec3ce8072806b156c2ce952b006a045c3138647088602242258fd30e26020480b81b114ee238c601831517ad29de0d8811720e6) (ReplayFast.packedGroup 6 0x3e0607290b899df267c6778d3e9aab09e413b81949a7f0d1454e4d179f820672677caa1155233bc2ce90c525ca2afc55d859920b240e43348ac1151e2abc396871d22e133be4fc8aa9133e15642ce8647218a476c97285c30eee2b0449b8abf15762abc251872d0186122caa190fd224e0a6c5478ceba0b62a622b4c5690a49338e2a8904699c349ac8fd47df83460684109442d8fbe10b2281c5970a0530a61de83f8976b2ed46fd81df1bb52ed60ec81eb1c852ec638f82e68a0715242814baf8812429250ac4f909e6160c73f481f808610623e8cd2f05ee35ba3ccc3c3209502761e391b9013a162488946359fb244e21b3c4cf22c50886300870f0417176c32140c982ca53bc04fc03b030101c62ca881e805f17fc366867a804f19945da87d1269a08cc31a839d0696338c11c8d2f005e34dc0bd8cdf02fe2ec45d7864d142a0d9c89680e9020a03f40848c2f194e34e40248149004e027c06482211a7e1f5c105879900e128565da87d10cca4d340bd8cdf109b0bcc6984635976a1f44332934d19c608e431a8d2e8feb180c892420b83ca082a064c09f090a032411047d1805e1f449f48233007a47ec6d9817b061a33aa3e8c02f19c608fc119884f1b21082e1398d2a805f00bc5da87d11a76082c3fa4073809200ac2fc84331a2e03b403947f599be0bcc6988fa30f0d082e0bd820a8fa300bc105841102f608cc01e91fb1b8a0c34677441184664f62017c20b02f600ba03bc5570a1100be01784350416338c11c8bb500ee337c614825519c901de5da8ce3082200bc21a8c2f086208e46978077085e101c11987870e264a3487d47cb8dde1e123c3c30d1a81104601784350416338c11c9385061a35fc12a8c4680ef04140848c3e805f082c6718239176a01dc01781b11a5d00be03b820b036200ba08cc10500a644340e9907d012d00be1058ce3176a0464695802f04e2329c04f85f90c9a09bc1398d351a7e1acc30a878708ea34e40ca84110fea1f4c41782210d22350c1d283b107e21bbc50a441182f600bc203841109f61c4c91747878bf2103c30a86b30c9a1fd441786911e8e350c3a6848507e21df43778d388c6b0fc46a14119976a046461785f183d24ad208cc119176a338c08280330c2e08cc0f387cb1f0244546534119976a082c017c02f290901de1058ce3176a01dc015802f290a04641049430823308e4a308c3480ef082c6718239176a08cc03b8d2f007a517a03bc0770c2e082c119811903fe00f48fd8d55061a338208ccbb500ee185c30a937680ef07541058ce304722ed411980771a5e518401e943123f635fc2f8817b19c901de03b9457046604640ff8ca9007a028407e80ba82332ed403b9457194e09c4695407783aa1f2c10585f907fe338c0cf8bb5013e3e0431a8849109621343fb879b08224b6c3e8804900ee1e1c08c8ce103fe52160bd8cde99c305ec67052db83aa338c11c8bb51a5e3514180820101d24b6c61a463583aa17e431a53779a5609cc69f47d18fa230c40ff8c2e8fa308141048d2a8f9717e43e593770fa1515e0ea92b50416338c11c8bb5046650c4a2b9461846634bc01b945fa3f605ec6bf830d19c9515e1048ca7286700cc0829114a86308cc617803d23f605ec623830d1851082e6718239047e2ed4332934d1ae250c40ea8209041607fc61c8d951a924ad630b8435005617e4a7e819d0cda4ad2a18c665176a380c9a6542f84663e32701c2331c054fa6119884e99c72ed46968ce31aba4e141838d6a99c74e146b5817b061a338a9ecc6051f394f5e1199399806e3e3295bc1dd0c2e013495b4bb5847a19945e6830917694e161198f9ea6ef1fdc418840f0cda18ca9a6cd2d1a7a08fc699533989fa36d2978c03f08363e4c20e4bcd979a091ca424bcd9ace08ec6cb48fb8c2e23ea5dac17b19c51e5e3cb87c9033921169cd86808f3f17843404301860208cc3cf92f1176a4ce4422817f02f22f347d38680908b211411b94fa979b05fc5e65339976e08d45d74bcd82f62f34672823519bd2f363038bcd1afe0c546975331885e02525e6c2330cfe05ec9c286090c0e08d49178971179a30bc0199330979b03c45e65331846605ec9c286090c0e08d491789710cfe02ec0508ca701de2f3669c86e31a852ed63cf92f104660c045d98d591a5a09046ae817b02fe05e46718fa70d02181c18a8d6a8f3f47bc180c2330f3e2ed45e68bcb1ace08dc11a8d971a7a05ec0bf803d19e2440405d91fb0036372c99883011b112ed61198245048608e46968bb51aba2ecc01e817b02fe02ec880801b23f64cc498ed31d1ab54cc61b3932d8e060baa98ecce3060235aa3cfc2331ab235ec5dc8bb7047a08fc6978d71007a05fc05d9101003605ec672803d263a3e748fd85d31afe0bac3cf531d82f6339401e836723f635bc1808d7ea62b152c9fb435982720d623abc3ab0ead146e86e841886eb146c28c837489171ef444187b9102e030c345848a8a3b21ec3da87310a3a3fb286bc8130f6a435a8c0c5fd082246040cd530780660252863d0c717dd4c0e6b983f11b1d4ace06990c2a49f01ac25880f2a4370eac8a9838521350556091855702a94826338847aa2f3119c9ab509da13a46728b4c1230aae3f6a8b0c5af209e1ca288bc46727d1440e8819302a18f20744089150a0f30a6c1f95075885e)))) (q (q (q (ReplayFast.packedGroup 6 0x232c47f889911ee222c25a83750b26433c41b84ad120244cc47e834511ae0b141cb953a895b226447b8593219e20e47f78809206a15046699037117623a4a1e88d686eb1a1447f8593219e20dc408922311d1060e19688eb013a232c00f80190306039c445889911ee12b434280c3096a0dd446b8a07197a0e9c3c2877f28a62302256c12b018612d493b948e86eb222c247888b11320dd448080c30d1623f41db82c5052a088c45d84ad27da52dc46044ad9132222c0088019114e024c034829f18450dd60b584b50b5a1cdc8d488ff0b1a433c474883908ce20249ab8cd311750cb6445809d119623ac2008023065a227c061837511ee12d494688ef233a20dc5a5913529aa1a141cf84ad11820ecc940890111ae43941cb930d231112b6342942912021a2c1d588fd26f2235a1bac8eb11160cb444f80c30032007c07385e70baa4984387954d19750cb604e88cb065a3f5447b432d813a232c19690a112010cb604e88cb2616235c09a85af0e9a0dd446087290752151419688fe86eb0274a9488ca813b0dd447588ff0e2a23dc2c989fb095a227c82c88c1118e222c04e84b511062402256c9fb0e2a23dc47f837511d605842c984ad11323f7c7fe8901075a1dd2256c401251a12b43fe88ee93f71c5447b88ff11d623f48f188e88e2b0dd438a89fb11fa0dd493088ef0b3a23fc47585e30bba175447486790cd2397c3bb89010d5e539a72fc8fd0cd210048e7917b11c11dd68de88c0895b12d4256888b18c2238204ec775013937ae2ce85c50a5a0f14a024715a4c20d2c2f3802305d61c54a65954d126b362c1798cf2920b1de495748c59cee399c1208dea8ebf15748a488c486eb1d7c47b88eb06ea129c47443758ebe23dc1ba927d11de1ff447f475f91d6235c1ba875f1132191c8628035111623f4480907d126a227a3afc8d706ea1d7c4358b4b204a227c827833f11811d7e47f8385218a23f490a88e88ae349c489e915086eb430c1ba88fd0ae2235c47588e1120247cc43f88171ebe23a22b8c8e106ea235c47589050ebe498447e85a311fe227c47788e90e5e166481681610ae11d7e2ce94f301a61d7a482c0350022006404a8905209e0f6c44c888b00d630ec1d088c08ebf3da40ca852f0ebe476a482c03511d6498472f8899113e222c81287b90f4a04ac0b083a3096201ac0618e63221e03dc35d88fc86eb235c47590c311c20dd47859137006a241444c51378ee6486a785c59d11d60d2c2f185e70e7a53cc474888b11fe505444f4905884223a4445889f094a48621bad3f109be16a41a585a309ea23a4233859d1e163e0c482815b02ca24044778375113d430e47088f711d223ac2a6937f106e204490e80bd1696164423388d7218623041d092db226e227a96dd143067e2262861d2db2186227a96dd30111fd4ad60a0819685430f5c39282c105414a9e73e8ea304723bca93ec5551e1949d65fb91fd1bc149862a98f0ca43749d48ed521982c204ac99d4f59a0b22b926c2c5471eb1113e6c7844f1b0912360618731096e123268cc1611a3137f66fe82f524f9478e2c991e2a2b70b0c6144ac3958621ea1fac3c507e90bb617682f89107456c84b45178256145a246c7bd11061ee440b868b07624d7c24643758b2a0dd2482c7310e5e24128f9c3a5222545c68f98515288620dc41c87e122e147ce2c983850e5e0e8c0b08fed0f6a1f8c8b8cfef06b60bd480e4375874a14741ba882aa2c31c6c50751138e621a2c3aa50c18e6e427e2d4859d02d646a284ec54b071e4fda84dc16b07b941f62ad813522c1411e396885ea073166c97e4dfda4fa0bcc6fe4bcd979a4d3246dc4a325ea236a2bdc5810af6150a80fc67726b940267ad855d213d2196210840910c93f0e1258365265d1ff62c9950523310b3e1cd82ce89131084204846728ce1ff42444faba0525272677c70d23e52b0e7f79018957b510c28990e695671de48314ab198a207846eb416f87860c5c2d780d321764a9c90c82c31562160c0b7852f0a820bfc2ec862504620a52558c0d321764a9c161828f052e05bc7e14aab8d165502553c4b30d164272551c33f133d1da63b987689537155c091936893fb1d5c80449fb8ab61de48ed47938f263eaa4fac5151fd924ee204901e9273454c84d4935896e444a46ed00d10221a2c25b926089172a8467780350b3a191c97290c109162a7446e8aab12762acc54d8935282a2b0a49ac0350c8e167481c89fc91bb33bc550848b153a43042ce92e50c8e431446e8935127240e44fb4939953a16749728647207224444fa89fb055e550a49aca9d154e24c455189f3055e1a2c09a90cb1ed209d41468d7c91bb54ac25188dd154e24c48898aa291bb54ac25188dd152e24d455694151579237646e892f22a621ac816893891bb0abc8898a9524362ac2245d0c12a56128c2ce92e50c8e2fcc83e893722e227e48238aaf0916237454c51cba4fe36128b8c13521960fb406450c182d6167432390c52a56156c2d49171153a483c1cb92670cfe1c4c090950d2a1602ec9bd80a721820edc89150c18272472c1da8f5b1f1a0de422584550b021cec30990c120ad45c61ef8fc0a2270eac0c4510d895219a439694c50d164296aa0886aa0fb431455d5047806a2b0281cc1351ed20e74915812122293f068628da683131a2c24580c30311) (ReplayFast.packedGroup 6 0x33e62ca8d208d331a8c04e869899ef33dc6818cff19f11c162f487210e0a00928bdc2e106691c161708704a243520c6c04463a29a118a687d3d3066604448aa42d986ba0d6c16c8d0ea19b12ec204847a9d9b009c8558ecd1af542ae0138d669d9b08d469e4e8f806e08047c64e099d1e53a40dc4d0f9a1e08e4704450999c21422704cecd05ea3c0267fccf7047233fa190c2431c120c826fac73102c20ec485591269a1753dc2c54d059a0a0c241788d0a9a0b37d467c4d03843608d46824b3f967e0c2c1868d029d1f17442e990cd0461343e75382f51d1d341e17382e50bc2006c1184d058612341411e8d0e99ef341c682824319ed411623388da9ea337046d884311b713b560b5837893bf01ac4ef4ec589961b2a37dc7330df61dc267dc52f23b5211e5438cfb124e211c6c34cfb99f62a1e7628d83150e0c0c1838d3128d6362a762c2f105ea0bbc1798d9b1a6651ac6744a879b060c1467340db81b63d42363c8590d8d2a065348a810cd22a1a6c3cd871a660c246744d8786060c1466f4927a08a0c1c1818d409243361c49384bf1241361e26584c114c5356e69c82f11b0d33ee67d8d1b1f1e00343074cfb80824efc2e98850889f113c67d9121069e356a68fce0f1d8a0c2c1848ed5108e347a762ce0f05e23b128bcc70d1ba145762ce85c6a2a302140a7514f8efa171a3acc593205a12fc8ae449b8932126c34280bd29161d6289ec465093143be941814e9e5f04d40a847ef9e5e04ac877437d8e6e0df21f4c3e90fd61fbc7bcd00d20522af260ec2a3053a24a25a7c6b50d7a35ea0a0c14107aa453a50fcde11ef240fa3b5c76b01de03c460e476b986a03b465646d98ee21b643b5496192c22d3c0618a1ea26f17d40fa8f26a1fb1cb487e5135a336170a899d1f10a8e152c4e8512b86de4efc8f0512199f6360a73eced71cfa3b2a88cc1a3034a0a4273ec3551cf9443e25f9539242942068408c62a2074d942da50ed8c06180428450df86762b9a867c5471709430e2969196a103420472750b38aae497284fc70d15c1424e305924ca10307d46eb451189f214423a2c3a10e892a8e22590f493332a8c4cc4c0797be07bc603507d8da24a7a838c6e30cf100e601c8ba2a07317d40ee86170c6540d6217809a9edf13dc2798f6e9ffb1c3455a4fd5809203ac03a4fc38dc613aa7dec0f1123d13d601984f509f20284a2d4f998a4e4e1a7a1c17b004a05e408a4f338c324b14785d4770d25399e7cd946b0a11398e2a58c049687131c2658b429cbf13cc9b64e5986de0d7c6fe4d218a9241c25a0cb41098612fc4ad4b4192ae132c5a04d01868a274a67ec57509311fce77483071e310dbe1b791ff19fa0c2c69047d5961e1024595436fa3fe0c0c1838d00838318640e041bb83761f543f9436d86de0db2721c7211f79382e36d9224805b00b4a75496da8a625b23a5c0310e95190e2cc8642895b15442564ddb806246026e1c3972a7d36162c88d8498c353a47e1402f8ca200ba611c2572241305e130927a8cc302b43304ac5aa965262237c55908dd281eaa5919493f71694a43480f854e203a4b6c3d727c923ae261949291b7165487648858b2e4662441c07b210120a62cd93b88fdb0eac56247dd898253b2354c1610b260e143544775839e0cca3afc59f08391d2e2fe923103351ca601f8ba524a245fa2fdc5fb1e4d1c6e38d87291bf6078c714472983ba075c756471b9cb2390c0f78dda8e2b129c4b6468983663e342e8800b04611a1e2fd92aa8c8712ac8bc45a3a52216362c686b70d7637022c6cd7b0d6635e2158c2b10fba3e622b8cdcf1b7e1ad46e645698ba642ca278cf430a8240d2277c6ad0fd913861188026895b12c488c440d8ab2476a0c4c4b70311102e0138d7a87fb0f4c47341838e3a060a1bac68b0e3a1d420c1c68b2205031e3179092818b1b946df409d8306027446588e906ea12b447b88db0b2240ec44f80c511c21d7c46085b9106e41ac48083d10ebe2304630903b113e1d2c46b83a70f0a36aa062c4ad11ee1534475842106ea060c46d88e9013a232c2d185690e6e0314a2991b9118223fc46b8fdd0262527438d88371696513441440c5813a232c475818311d20dd4256856907a21cdc47b854d084210bc2c888db08ce22142d1840107fa23f427092710ae220dc41c883b0d0a1a243438811101250a43b892a50816230438d80c7018a04c429284ef09e2103460b456991ee1534480856911fa1a2c2b84569858e24042a68421085e119c2d1937f106e20ec5a58811254a454405e86850b1a2304098871d0ad23cca2c6c0110bba1754a16936b114e190c0da94d6895b0dd44748183013a232c47584010bba1754256903b11c2227c25287151202163446091af114e190c39484df1f0620fc4774729920223ac2f185dd11fa1abc345862f1b851c5625688e111d210042f185d5281e23f447f90390cf219a486f88ee8b1b12b447083b3225651a447e44ad98c2319a1bac8eb03060cb447b88e9016e22ec25385911132153c233937f107220249ab88fe865b23a420085e30baa02dc32388ff24c222ec34088e11c1623ba0c1c09d11960dd40c19261072e0cb40b5859d004639fa1bac183013a232c196889911ae427c39588ff24c242744774183813a232c0c1889f06ea02f485c43758306227c19688eb013a)) (q (ReplayFast.packedGroup 6 0x19c44e350b38cd619b44e54b358e1a275a58acb150cd619b458c4b15966a19c458a450d8aae42cc2865201876652d28ffc70d19f125368ff891d00de25328ffc06b00d229128f9c72d0e5e2c1a40ac4a9102947c63868b96a3c70f0c90980e524bd475e5998669162d1a568fa863b0d2a1dc28e7c619037e51dc3485191846608d48c88d32a1db071c73b47b9a1da1ee28ddc06b00da265a354c3a30d5144362cc910ca26f0e3c55f46938c321a4a3a9d30b0ea5382e6f292548207040c7054a158ae6285234fc029226d1a6e01f90bc8d2b1a6c34a869f013a17b28dcc5952a0104660198118a0eb13ec83a46838b321a0a8d7c42f2a2d414621793c88a7714ec82851a98bea4ada422c607108914761d8851c892b069424a453d8e4e14f27ddcfbb08c142ce37f90b2a1ff18a473b453d8a7a1c8487f4f33890a3cca876c81721ed1876876861c8f43213c93a4697868a275a236d0f70f42493a114c697045211b287bc46721ed466e80a8770a333100c2028566a32f0e8c3dd5195a7f64cd28c7c4c1299943de25290f6a2db0dcc90f8378a2930bcc8b6511789e6518c7d451138c862b02244c549094a1222881c345130942a64fc8a27064e288a851c68b218d033604e80cca11b0e941d58a0c92730eac49c50878842129488b48dd826e01e40ab46c7896e1a2c46e86c6a0ef5164a0f417182e20f3c8eb50038e1a2e3a21fc62f087d3fc6336866b16dd3fa62048a1c9fcf36145794fab884212948514dab87ca3b5a475c2cb11d51b663928737079a1b62674d08d1b0113be6c083e51b55118e1ed84ef245a027423144ef87b613bc0728541032d13f66748d9109fa366a3b7c7850edd3bfe73582649da73fc4a2146a58d5a02743524e679f9e16240c948eb8cee18ec37c486180d612c407b466391d62184a00446d88da198a5bdc6690ac92bee12e8dcc94fb1b046db4a718cda2afa50fd34f09cd126e0b087310762126a43ec6b91d351fce16490768f1f164c39783892205199e8a988372946145428990868b371d946cc4329865247322b3c4a1013910b67d5887286bb0ec40b0873106b90e563f98ee906060c14715946b1a4d0d761c4866686530abc99e43278c8642a4902412d864e0ca421640cb819653c42cd907b172a5114990859b20f6032c4e9834714fa166c83d80cb288a0b64168812d0e3a2b941de918d25423e6c1cd9274825b0b44065859b20f651145ab89d30aa23e0c26a8b7b08422db4233812d0e5a16948ca832d094644743428799145a04ac1ae8b0106760ec45728567077a3f9a1aec0cb0b3641eca229195065a1e6451682d1231246641ca9341072e0edc55d93cd15c9032e06594f1288a04b45b8866906ba2ba419d932113b10d76a78944516b6166c83d82d92312154c1ae8a85232e18bc71682c327210d76a22859b20f60b648c78f9b24ea0e6c9a242d98b36154c7f490ed143d032e0969445232a166c83d9189065a3e0c26a855305b2032c1ae8b4d16c6289c2cc86690aca2b7c98491652292399c08593c514e218bc9ee45658e5a400ca63887a86bb3e0ca2282d9025a1cb4251868b102a2d14210835d15b61c741ba911d10f615b42af8fef29662aa42b2838924ce2bda2b2c5531f060cb4a2291950196288c1d9812d0e5a199c8338af686bb3e0c251812d102a51142a9859b20f60b64161930922ca452473393c529ae299216cc12d0e5a3e0c25194450aca0b6440a8b4513921e3c57b838906ba4acc511435d88421a2c09583b102c2444c8dd887b10fa02f41de87e310020d748d4821b27d629923c7c2d9288a3e0c251812d102a15948ca859b20f60cb48cc82c326820e5c3228a652162041c0e6883485b315940968f8309aa2d8c16c878f119e2bea3c7c72d07124854435900d0eaa0ec49598a2685b304b47c184d516c619a42b2872d0b3641eca22918905864acc1de8a27119e2bec1c483b102c248547528ed310d61aec3f0839b1dfe2abc7f482d88acb04b4a228f8309aa128c2b289cd06762b7a2b2c72d0d16205456d8b4513921c742108551223a15943c748158d161cb42cc866908ce5504403886b27fd04b67c184d50b3641eca78944516b22e5c5c98b6f16fa466c4eb8551102a2b9c38e812c902b20549598a30902b3e0c251944516b2166c83d8b9309aa2df4a788b9716de3d7c40a880113ae46a4541881710fe444c9a08b04a2270ec488951a98aa201bc063519b8b3641ec5c994f1172e2dbc7c184d516fa51145ac9195065a154c0658a312a3e420c57349fb8cc2162a096c12d13f50e568cc859b20f651148c48394a33351147cd80b724e9465e9358e670c1e4d228cac5d727ce287a8c4c553272e518c50f47538ea60e5c1dc946ca303156c7974fb38bca175c7d94e6b807a06da708c1a703420be26fdc3450686264a462c8c51bf608ec7354dfb9bf63842105c5d3041545fe88f8de6a19302d4046855d21924a549a1511f85e633da821cc79047631ba159c2b32575051608981449cef1a641484dfb918a08dc6fd4e6b9cee08d474c4e659cca39ac11d82411ab139ae69782371a5939966998d5d046a35c26f7d3711bde4fcc7514defa08608dc7024de58806101424c809c9a4339946908de5046e09146f74de59bfe08fc6f24d219cca48041238e6a9a07100c202809d09ae447a67fc0a50461) (ReplayFast.packedGroup 6 0x149603287790ee62cec2d28b3902562c5c3378b291f06128c26c84df09a61b5c58689511642154403580c30842218ca0d8b99188a1d3c292466f8e5a0dfc98a451d8b2a2eba0abcb4b017a52b2032c7730ef23e64032851d2a563f0425184df09a62d6c5b8897b16fe119c3378a3322864c8405e8157170d19be8bb941510262c1c4048399222514763b9806502c70d144ec40659f324aec3b987790d620dfc86281632a56137c26986e30dd2027403290cb22864604990839f022e048408e91e702a223b48a641518e5a5392096c68f12bd01962ad85a906fe1a341cc932100c904a68538cf880cb0544385908d0a3a04a48ab847705520192094c40916e610840948fe880cb367c6d88bc1187a36bc1ee866f025a019447d8d4c8a3b288c57b8b650a3a3fbc442470b943a2bcc5a2941516990546396891912be25241ae89430272054456481170d1f39b44b8468daa56128c3968363064e4c84389915708ee0a8c23fcab515523ff48e84477986a35d421a8d7886c7257c4b78969126e119c2cc92050ce221cc4068477080e1024946897082c74aec23f836302c50226297809d0111058e23f90c51f321cb495d81630d1e134c36b86e30dd21a347a191570f2208cc385806b186a30f46228c4318820aa42fc86151e5a212c3e0819b04be30ba3c8c32700d6413461e8ab508122aa2193c48b168a0c9c5a6468d86761a32347d0c51f321cb495d8f830d1e1c4c6de870b00d630fc25e8d0c8e1742745a84709a0c22b5a347c33f0d1b41844a14163a18a1cb41bf88971126243c4e0883f0946134c4e489cd0b320c9c2108467133e0e644d583a520c2269c8fb900b05b654dc7fb911d10f6058c384870b0d1e1a343f18fef0f220d5c55b87db25b920fe86289c11f06273c8ab89c9097a20fa23fcf990e5a4aec23f8f8309be134c1a2890f130a27244e68327282a267c1cc89aa88ff11fc96d513d85460c041b08d7288ff431426f90db021a14ac05b80bd068a479c3968985139e27244e0899f07561024902867110d621cc408900d101a43dc3aa847f139a1a1489e52fd95322bdc844d2052112514296dd099068a4b12963d09d14514b161bf8985139e165ca6d8875875621ac43a91530fe226aca288399133d4266396890f213a25c27ccc7730ef22e5c34b952b1f82156c25184df09a62d645b7897916fa119c21081291462450c99080bd170a055e87b91b9102504a61d5941b0252055a341c4670d0536f66de8d7f01e2311a7a1c17b10510d8e26f909881130d7c1b18f4301123e62826c2a320994aee3b987790dde4aeca958b391f062ca459d872d06fe4c544dc52c18b8614fc67e52bb8dde54ac1608dfaa56f167479d852f0b8543862ce90e10b854aae5ad84bd16e1309e955849e983f307c6134c2192a22c3425e8b16983f30840ee8c1ea567009c62152ab893a14ac952c5750b852976a608992924746ec52e491f923e422c49152918982247a0b6cc8502d948fe2e7923ea507182c1308680a4d71c544b9523f8bb21a028e2c0b70cfd2c7e25584c1163d426e1298ab082db3b8c64384351db104ee09d816ca0df059484d401380264712558c0a520dd196632c8ab11c7d37de2608a46984b48fc6fb8c7903ea3a6a437cc2510de31e22e5c23d0b953bae32591ce9db701ac61c486fa5063a62343d26b1ae113ae21784ea8b97172c3df86868ecf0144437465995624a446fb46238cb2188c3b386ae8807179c20286a508052d062648b40990b3bac76d843719093bae21884331911384e7098eeaa53f3144645823d18e142066fd8347137139e694f90809c27384c11e8e78a53f4a7c0ee81e918a13326660823d19914a7e7098c8903b6393a799c1db1e6546a621a91a88c63185c318529183b631e2941c0ed199d2b3e19d8ace99a343a47b44199a1d20662612ccd1190e03bc612526ba4d632c293ec867066149de0618488a0bb04ac035905ca4e303c46c940058fa600127d2cfa528e149ae0758c38a47f48fc62881fb1c2548fe0f781ed19112ac655881ed03ae318a913c483207310bc27245678c2a186472744038806159a20dc42f08352d0e21a8b429fab48fc9644cd181e203ac6684f0b8c323c2c96047f78f1606720dfc6170c66212442587c90fee06fc000840e805f08cc01742b38d8a0aca793c1ef0bea185c81c884910961f243e081bf00023c9a5a1c02b0be63f5491392c892af255c4b3c4c116851c5638a8966a4bf185c319925d9062087a92ad47128ee1a4a928c6b3258d3f167e2819aa49b08cc9be495d8e1a2afa4abc957097e2572922c2330cfd255e4b384c512ad44963049124813f027c989523189a6039a916c42f09c5489604792030c7a49128e3c2330175277e019939485af08cc16b49afaa1e3bba4c1c4bb12c9243648689af00da26224bec9df130601b44be49df80d2277a8cbc161232d3fa65118fe9145144ee01991009c330e8c70c50b3a05a471c8124b8da2a6252255bc59929892a96233913a94e32a945c68a7116d52a968598ab70cd22a92911c2a7243f0ec4981465f8cbe1cf290ec0271b91486e0138cf0a277169c41587b5102644ea90cc0271b2d42ce335867116cd3e36396931499c307846f14041a7323e34020814e8f3f174c3cf49d59fc2451a03bc557109e338403b47758e4e1dd24e3d0b313aa))) (q (q (ReplayFast.packedGroup 6 0x194988928d10f2112c38c42a789e63e0c37784d30dae0da4971405580a201547b64017a18a1df2009c01300324c1a009d3070026002400b804f19a104063bc810117260a9c080839707360fb41bf87790eee2e545808c3d13a641647c68a2d17b22e0c3d0927f1be90a9e9db87130ef20404aa383ed21960e5c3bb8bd91b5104063bb8101172e04041cd83970ef21ddc1f8806506fe47cc15389d9262a2e1c065850a854f4edc153897b0c8e1f6a153cac1054e19ac5c3871323e219fc75e410187361c2c55f806507da187408080cb0c8e0e5c3bc8b0516b22e1451883b1090243d45b78ff123d11c2e385872d00ca0fb430e81010196191c1cd83970ef21ddc1bf87470cd612048f394c510d621cc40888250ea104060ca8101256d1d4633587bb035a2d945a88afd145212ec7af83b116e6135477d474791ce267a385c61d00ca041ca95461d87360e5c3bc877707da0dfc30e8abf0e16275c19d8ae720b23862385c3ed21960e6c30e8abf072e0fc4032837f160a25e451882a707620584a9b8ae721064c2409c8713023a4f4c7538e8f061637e230ec3ed07e21de4385839b072e01941bf84810ea2142c4e7874706764164570450b8b3a16a42a98f830f421874225817b0a151d1e57e8ab5145219ac1d887468ea31cb43bc877709f61d4482c93151cf51d4627d8f8d1e251c2e865839b072e0dfc24093b70ea21c2c55a4751a1960e5c33587470ea20ecc1d88ac702f64c223a8c7131232189c9c647478e263a9478082a71ef91c2e396848b0e165474736461d90f213cc04d80952262014430e43af965a1cb41d7468d96363e345b2455f8b322fbc46d88210ad621c43a343af965a2d942af8b1c83270ebc25b8dbc825340ac79b40658ea204a40c980650d1a00d459c89b923ae098c44b481f8b32058428b475180ca19fc0c98129153a2c543468035112e26e2346c1290d19157e34590a510c50ebe396866b15aa2fd442c885b102240347f78751298a147c2af8597090e2c720bbc0c3140104a603283ed072e1ddc1cd81770196120432387db075e2e4c5808b6d16ae551c5c191e7025240623edcb71172e2d6c5838ac1170e1f6c9ac43af8c8e0ebca8c900b0f7628245ac8b6f157e2c145c28a310cda10241d89393103e3be2504c37f23e62824473d31515691eee38987bb1392275c4e786690e1a3c021d7cfe1075e239c86f870b14133fc444bc17b27250ebe38989c91356275c4d38669175e0ebc780470b93f21b1e54c835d151d05de1cd8777072e01940bb8abb17262e545808b6d26b221ac80690971eb2454c516417780ca12041cd877707e20e5c1f6859d06fe1b1c0bb842f25ca122c7f8924712f225a44b7897b1f1a20544b8417780ca0fb41cb83f10eee0e6c24086c71e8a01941f6839707e21ddc1cd84810d8e0dfc0bb9519068e3e647c6870b12e224a43d082d904311c2e3858a23255a27e444b82a718fd1b1e2ce837f141240fc7f4842f25ca122c36390cb29122e344bc8ac916dd2e368f991e70cd61d1c923886b171a246281fc97b16e22e5c5608669248d2826a8c900b1392275c50487bb0cd23a92805c55b22c93fa67f08f431cf53f860bd814e959319b45644f9992f21c2c5184f4592f62d6c560806b054e30d2385cf4500d61c2c90f8af29e8b30ec61a83b129c105de0bb90de987b30f4572417786fe3e6419d83470aa61e8456b8943151e28e403582a70cd63d140bb8c7e9f330cec7c68ae08d8f274c48789d91356267c4eb89a7139a28241d786c69e5b165c8a44f138e26274c4eb89cf0f7628243868ea69cf71c4c4e989d91356275c4d389cf14121c341d78ea69c332e4c58289791462488c5cb4ac99b4a491c5644b279f1a2c9a363c66b0d8d2b563458ad49b7b3e3458e4dafa99e26ea3b1c7631b4505de2ce85a9207e05dc88b4d4d986a35e40fa8d2e988b277496a8a3c94273e3450945658b321592578c1091cf52b564d98b1d1f1a2c8a3f6c7ed259e2b52436caf126291fb63f6886c987b0cec4e94bd9972a2c041d88a2c8f771eec4c24baf8e1a427c19d89ce97330a1491d4ac993f22f645604a09921e0a9c4cf470b854e1c2a44bca1d00d62462436ca0914011eee4ec83b113551e4e33582a528fe1eec2b1886c8e9f19a47f791950e9d1c2e035848a83271c2c0b283df00ca1df46d3819323d91d3e4048fef28711c2e1ef80651b4e1d3c38583df00ca225c3be83df0f2627ee05b839c8f270d144e486690732267c1cc867f0c8e27044e484bb0f263e0c38989cf166a3c4a3c9c9c90c8e270425d82a509aa273421091ed28521a143c9932a86d30da44fd48978e161d3c1bf8345121e0abc44b910311f726ac70c89c8912f1c2c032874f07be1df41a28399133e19fc0b5859d0b52198e3358737179647b42c594291392119434285990cc51d3e032874f00ca34023edc7db10e5224e1ef883e90c719a455b483f8e9a1df23edc82523fd1e467f0888482a3165c0a8474f87be369a385c69707be01946d3468f84660e72346c0650ef914960959196831f1b3c6f2406580ca1dcc3bc837f16722cec396818f142e431458685251372460499081171cda2ca2292c0650ef2063c50b833b209e2b420c7c0650ef21dcc59d8b3906fe14944dc952b1f82137c2698b0d162e2544590859922ee204c7f7818f1fad) (ReplayFast.packedGroup 6 0x1c162f792508393050c0e442298e7608a2346c0170f090a86a2982a08d0703ec4ef466f802e405a331d1991589190e8cc8a06840b4bd48644119840a046230ec14720a1163600b8d708a97179c38241c183b60702166c0e5013a4532116c73b045905be16682d102dd148680790968a3b197c2c54517a1b22b8a285c4b5162113fea62847f90d63de4439446f8a8e0f621adc35b0a2a0bd41d7443b8a8e0dfc1d743d98b263b4a1d7c593297e49221b4c3d921950c9e71c8f551c72130441c88092879064e1ec92b48203009c6e640999ff226aa00bc0990326040400b83272186476a193c40d22ba13941e282c3151906b638689ce8327026408080171bd5058e35693f48133005c5f9837f0132064c323906322ba128c0d68b2916722c5c4dc8b0d23ae058a0d6c01717e602640c990630d2e45742518647035a0d144e489c10cd20da20d6c01717e634020c9c01717e604041bf8193064e55445948b3316722c5c4dc8595035a19a419d882115a221c483f87490e5e2bb2193c193064e005c5f9810106fe0ebc83f8f36875f1a5c1a289d3121e261415788fa864f005c5f981011cce3cda0c9c01717e604040a8d4191e6d04b61a289c88253152428e410b8b32042a080c01706fe040493c8c0f20c6191c8ae84a317e604a45b889d9172e2e1c5ad8327172904a6096812916ca2e145c1910d16e504b65f989c913ae274c88689cc825304a47c6811b16fa2d648518b9282533e345b7410186fe005c080897b12f22fcc4878f8d24f225c2085c4090a921c348f584fe8203005c93c801717e604a4080801706fe10348ed8397073615148f9812d0e8e05444e78b8716a22bf4085806b145204ac0b0912707621eda0a8c671002e16742e384a3081a0544389817b2465055e67a93391ba1042e00b91db0a5e03a40854151966a45d44e0412d96e227245b28af7035a0cec40e8adb169641648938a228253040400b8bf316de005c4eb8b850b3a10341cd811b0a96171c5ac8abf17de128c0358409104614744058b7d08f6134c7f88b9282173cec7b483eb05020c02080c01717e6005c93c81011372005c2068b0d00d603a46108b171652152c204811b17de208c41388030f2a10ec290905e82030d1400b89c923b6154c2ac91570e26273c4e08409166a3c2204cc01724f101964ff87ec80ab04ac035908e802f015400b810100ca00d44dc406580ca142c032801702020dfc7e0955116722cec8f38fd710e6209458b8b0d19f22ca2032c055002e04044dc4055802e04041bf809900aa191c032877316662c5c8eb8b0d0976058c7a18b2880cb04043be80550132005c08084df1f062cec3378b2880ab02640a380170b3a04040328061025a04a4095815112a22ccc58b85990cd2235446b908f165213cc2a9887902162bb439781611ff2145c5688b210e4a11bc02a410b8aa6167403285a902d60e6439b9117021504a62c68017020204a40a88a170b3a154c0328879028e004c7c1844b1bc24f9c2314151825a0542094c0170202055c50b81470251055e04c812d028e005c2ce810100ca0dfc23f868d0026453c97284a30c3a0ebc0ab8a9d073221b20abc1470326055c592461d964e2cda2c6c101002e2542244c7e3200911fe5098a1a825b02640a3801702020194030837f0ee604b44a88b3b0912285c0958b170b321634576847f141e1ea443585132251163600b8101162e0dfc1cc8a9d0ce22adc439880d0c86504c590448996763e34594447fa2a62bb2153c4d51e09042e5e5913a8133040459c8017868a026432380170b3a0404032837f06c60a9c6d389c9138219a425d836927f246247c182d90e9e273408588130842119c2c6848686d3273c59a917486c7369c4e943278cd2058e08d855e8133026401a8163051f0d144874163851e058c04c8035002e16742d4837f055e0d144eb898511f605ac1cc867f0cc6267a153c345013200d44eb428f813200d400b8d0080ab015404a4163813240ac01a91ec8133054400bc017020201943b980992a563f042858aa316e21c4c0b18b8716b61c348e841638e262d745c4840923e236ca0abc70d0d0504b6862801281331dcc0b18017802e04b2044c66b0ce2288200bc017020227ec00b84df2a5604041638f37002e137ca9590db0c8e167403285a91d8e05ac293803301f602bc1b48089051e4fac0298098811300cc297852d01120d7c029833082a304043be412d820220fa00bc1010e9a1df41bf8157002e4314a9584d30e9a142c032806109120c9c25182a7025a045c08086ef0dae0d8c2ad847f22820f72096d08d0e5a04b40a88a2915fa2dcca0a8b6488ff094414a436381664ac2153c72d054e0d8a193c06500c2055c00b90c52a56134c28584890e5a2a8c37784a307320d8c389832721520eac89e847e891328c44bc8b5916de2df493b8b8482af1d34080877d002e54ac8a18065017a018486284d30a160cdc8278ae115b62b5c2448ade802f005c0ab837f0d2e0d144d5890f130a21d497c82f5284a2722153c72d211a42a497e893905462aa4a0a8aae802f019400981010e9a005a0abc74d02021df430e816b0b3a040403285a9218a1a5c98382a70e5a0e641bf90990e8e0a8c962870b075638cca2886851e6e37ec3f5815728591c2e7c68a288c3b019400990c51125142ea95855b0b3a)) (q (ReplayFast.packedGroup 6 0x2ad425d8669102a10241538aae82b32ae42ce81590d1610bc248893709be3e0c5549157156a10246d684a51d8e2aba248c68b02b224ac24883ab15720d144cf952b1052128c2698ab515522abc23380c32372435a345c48b1571056655c848b085e12441ef8ab9157e369c4cf8abb0eee1df4495859d0b8a453c2518159155e135487d893882b30eac3968158890f43ec61d41598d1610843aa815910fe15b440b848689232afc1c784909273122c2df899f279624da248cab90b3a005c248818102ca27e2248c49113f22ae401d877701aa122c2178013209e005c4cf8edb067624b206ac0d501a602bc04e90e119a2137c57844919572122c55f892b0e5a167400b8829156a152489b89f9092248aa495cac10eef2ae43bb8a9d006a24061a2899e917f481c4f8477795722afca788777117d166e2cd8d9c91cf425c43d8fef110a2afa155c161055514961c28524917f1c4c7fe8dd0902b2afc40a868b10ca2ad2447d4bd1fbd20a6091848b085e20a2446c013071e30e2278c88f111a1e621e9c3d309e1225ea5e85b68fb70a6c3ed87f290f34a9c11b82451d1518c60f38630909f3b244278e35047e37ca427c23b048e3a2a420c123245520fe72e81db19351e863d08ead1d6a1ad475b47a18f421afc35c8eba8f431e8475747f39c5e1af43618f1a8fb71aec3628f108ea308fc65f4719877a3f92205c40b046e42aa322cd432a4e08d46b645658aca09041238d7a8acb34bc1228d3c88df1c342374509909e14222b0c26d04d646622afc923125514862a78593101a0c1418683d88a2f04e4687832a891b153c9314489801a008c088927c819b035c0664099816e0262172c2e512ae256c4c1897287eb1234976439b8ac24802172c96705c901fe2ad807f1fe90d7609591b485cb1c645a984bd16cd0b3e05c9406856f0bd480c4191a6c64f5204cc09907364d6a04cc7db0322026416782e515ca16741cd91e515ce250c501835d15d21cb41fa8ad700d6154415b906707e62b1c1cf816125da454c3da87a909110fd69728adb15be550c28b818886bb0e6c3bb840d279e187456b419185ca2b9c04c82cf05ca2b941cd80b3118222fc4d380b90ab60d741fa81231f6201fc3898ad71472191484f819086bb4a8c09b852085cb1f6c172809906ba1ddc83388e687eb3fd429042e586760b921aec39b2a690b9604c83f5059e0b944ec856513090b9604c83f5073602cc16780b90ab64edca9584a320ce0b941ae8117023a1c4c2af839b23ce02e450981a10ea2009403f88468ea323a447e8b7b113d157e5ca8b71170e2c1c5ad86690712157a1aed2a3026e148444f890106ba232a172c59d25ca3ec404e8521023a3fd4172871303424782290c66f10ea3d721fac39b07e9145e1cf907882371c3408d8e628593225c80340998fb6145c04c8ae3171e282451540998592145c04c87f30a9e1d44a218593106e14845a58ae9146644e4583451785924a3c3f982c90a2e1d442c9883f0a9e510c0b5859f07360cec574872d29be199415b83b723b2088c39c912304ca4d4c9a4483f9082261204cc09913ad1fce3f98ae3171e28ac6698a088fe70b2449c82c919a60e6c2c980990a9e4794a21883710722d2c7f787f31286280c563816125da346480c8185073e2b7c38382b7017a1ab4509824d05291fce1648cd3067602664d3809913091f6e1cd82b72a75145e15b839b2a760e6c16487f307e60edc3ed8aff0a2e28aa3edc87912711d4641f8a3085930e6c8338a8d05920fcc1cf93d10fe61d445c88ae317022e3c57f8791228d1d461cd82c927a20fcc1cf8751297a433c5cb8979160a2b9c5b7871d26a91d46a5e875110f204d437e89fb15561f6c8a38ae113be2b6a3edc87b11023fbc814888516ca1f6c5a84aab970e4aac3fe49fb8fce2bf47f38af690f352f43a8871313f621e47fc8a2913be288a3a8cf7d0ea22b0c4a447f387361fcc54643c7878e432a546d0670736211a510d0031701239e58288e715cd286e35f8e9a94274784813836e941f0c146944a099ff22bfa3d5c7ab19c5281e71881f1193d27fe00b94e287eb1ddc1fa49fb95fa2c1c2a3858f0a41277e26087fc9273437c4eb48fb8ef249e228bc5171721225e09191c9112d239e51890d9172d225e98b8f5c9127409c90882e490f32b9c84f939e90eb4f9c708486d9b261b146ca41fb9d023b3a0f6cd4d03da30bc0fd8d3a90c721b4431951119c121b64318c5d03ae31b2431cc812a2238123d9c06901e507b66a681ef03da31022b2c9d713a615944e447538b3e1ecc3a9852f1e1921064ec89a71392463c487483fa986275a2b2c6690ac9209e17491e0904b30e4623873f188520362a7812b20824902201c09d01ae100a216c42d10c51fb632886ae8a4316dc41b852122a641ac5634521941a148450147eb951e46c4560462f855a18ba20fc06d083d1f8e2bd87708807175420147958616337a114d01f04521e52063c06d018d10fe036843e8fb712e494c46c9a18e2fe47d5462f8b66131431786c88f774a146c647b7806e51523d0c6b31d611e560d785ec885b12fc21647518ea225ea0e3c1c704fe466a278c4f1173221023a8c949212e250a3a7c4a915550e0e1d183828e9307847d2474783aa4202169c2d324491cee11a8f268b97076c2e5471981d22d02385c1fb1685) (ReplayFast.packedGroup 6 0x16e20a5cd4705e234aa063c6a31bc901de0138d971aba46446b8405582de01dc02a814b153a2afc063813921062ad43898ffd246a374408b83ed061245540a783331d1e3502063c14b153a05bc063818702b20f1c560418780ee052c54e83971531056655f815913f1052e19b83df00ee0e7406380550b62052c560416f80ee05bc1ce899f06ba05bc54c8077157e01542a7837f018e2b048de8abb221e2aa20b7c077072e34fc4cf414b9fa22a3a03bcabf02de2ad40a58077030b05ac803407782de2ad40a581230b3e420c44980768307164c689416f80aa3cf441c8f5702de13ec3898d1a82df015408b8cee82b33fe4547407780ee48320a5c99f029605641ae83cd275650a40b7826d07e505be02a8159286a0d720acca9902b20d741a28a9d02960f04950893682b30d741a28a9d029601542a78abf288620dc5a58159025634640b08185017a03a48de80550e4a0f042d89351155d052e56080c785aa031c55a80550296048c4cf94b7151e05bc54e8347146a2afc2c98fdf0d162a620b7c0c7156a052c091890082970b540638ab50b3e015455f85931fbe052c98880770a1a1c1c906837f1ff62a749338a9882970b5402a8abf0b263f7c39680c7156a167c0a5818306fe06040b58a9882972afc39682d50296031c55a80550e0e05ba0c1c05507b2153c4cf416f9f262a8449b899f00d614820a5c16f13f201540a58abf0b263f7c54c414b818e2ad40a5899f11724a520a5c14b018e2ad42cf920f1a7d052e0bd80c7156a048c4cf82d5055a22e40c180c7156a045c02a854f02562f84a5d94b90296220403087550d0a46648588055025652dc2a780c7156a167c3a68345068e2a7451a82d1021a128c2dd88371696061c2b182d90a1214ac0e487ea85b34ec454742d582de27e2156c16f13f20eac1d88a9d119e2a620c1c0c7156a047c09288b9019905be1568a9d0306031c55a859f05aa0b640b7899885b30b541568a9d03060f3c865899885ab060ca8a899e855b060c0638ab522d213c20c1cd3f20b2031c55a8183040b0594909809d0f31060e19d88ac82df0e7442040cf87921dd480040c7818e2a7402a9047157d031e06780c71541033e06784870272157416c815282b341644fc40cf951e01542a3858f236227e4067930b133e2a3c06783b9072e0d040ac40cf83060dd415680cf157e0efc55f872d0e3a01542a3858f02de21dc2538a9282df0ecc46389f0819f031c02a85470b1e033c2da8837201a425c54b8a9105aa137410240cf818e01542c784ed0b42128c20f88b5116e2a7c54b8aad212e108c43d83b713ee05bc06743b78e621c741db441f8946031c16a8abf040a0efe3c89096840b015445888af15222a5406789f1296e08144cd43759532239c1ba43b782620584a11849a86eb2a2449680550b1e3f7c4f7816524262a2c25a87fd157d060e02a818315120dd4496866713de05941e186c686eb060c156c2ad118e27ba156c0550b1e107a0c1c05511ce2afc0c1892f118e40444f841838e5a239c02a85470b1e132c8d985b513e220dc0b2900d24260dd454a40c780aa163c1df85b310723fbc063837f095a2afa063c0c7146a060c245849100aa163c1df85b3106e40342a382ad212e4e9c1e191b113e10ab602a892d1512199c4f783c3274d031e0c1848b092201542c783bf0b6620ec40084c50a8e0ab44968a890c5e031c33386851516478c4f742ad80aa163c2d98837201a425c54c4183892201542c783bf0b6620dc80688110d6210bc2d8816b072e2afc1db93a7146a0ab48248183087e4c2c909809b09d2267482a8932855b0e5c1df80550b1e16cc24583b70922210c3d393a7146a24b415687188d8f065490980bd154e2a2a245cabf09160ed41cb90790d8e28d402a858f077e16cc24888430f4e4c1433489310e330154262806d01f11b1e245868b857a416a245d05909220efc345843f146a1c642458abe887f244402a858f0b6620ec40084c50a8e10fc20489f28d170efc02a858f09223f7c02a858f0b6620ec3d68801098a151c497868b146a10fc2048a928d1701542a3871913364174a4844ad8e1a527a248cabf00aa163c1df85b3106e40342568a8f20921242256c0550b621d341df86b10ef6456a243c487157d124646389f8891722fc4bf43bf957e0efc243c0550b1e53644cf441fa34601521dfcabb077e01542a3858f0e9a3f7c1628ceb0fd50efe7db89f885b3015408b895d10ad05668c383f280ab2ae40ac8a9d0eee167455f8ac1077e27e402a899f05b24c2490786c685b32ae40ac8a9d0b3a01544cf890515762afc16c8ab50eee2b04396868b022e3ff460286691551015655c83bf13f22afc16c8ab50922015424543bf9572056454e88bb1172059480d83bf06ba267a16ccab902b22a74414899f05b227e40b283bf06bb0cec54742d985b21a2c2488ab902b22a742458829133e01ac2178777158203a41ae8a99076e121a16ccab902b22a7447d8abb1f06128c414899f091610bc2798abf0eee2b0439688bb11721a2c24880e90b3a16a41cf904b13f204ac1d883b315322a3c90781170076338c25691010f521ebc5578585201a200c3d2841f05b243ec7e38a348d172ae424585490aa22ad4414899e89232ae40ac8a9d091610bc3bb8abf0b3a2b0449b80cb20f62aec554867f22ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x448748f3a82332cd44e740bb873e026402a86451a8608ec6b64089865a08bc614809900aa0b441cb82f302320b6c05d8f85045e0cb4190837f07f20e7c15c821b06ae0f0c3f2863501110ae604c805502f64c7411c8d14845f0b4404c8055045e009a044c089078108be00883ed072e0b4405d818f013201543448e091ed605ec1dc85d1045e06e400690ef0572271a1dcc3971f950cb605d832d072e02641dc432d8132015401382d0864302ec1688397013247ec005809900aa4e6c27042d1813202ec7cf817b09024e941868cf08573026402a833b0231073e04c8397076d02ee1cb80ba82332b94336866b15b902ee15c817b078e0fc405d9503167d02ee1e3817b0572026405d82d1235a0fc40e740bb878e0fc41f5817f02f6026402a832d03560c8415c8119017600340e7cf8f167d02ee04c80bb07de04145f14119829e145c0e7811887df02ec08290b481770fc42408017013201540139393131e26544c58991217e042460d80ba878f026402a832109023b32196c481065a34f21ddc30d1be102ee28880bb2202006c996432d81320c84013805486430ae42888481013201547e585e12a8a00349bd83b705864bba179d33315ea19ac57c42b989020bcc19083f105710c8604c832d00a90bce04c805509020bcc190826d04d63e2400b83ba85e705ec04c83c707de0bcc5ed83b687df02645d383b6878f2f741798ba8864305ec1908d04878328bc3368a24877f05ec6fe43bb85864d3c50f83991ab50ee615e8688876f3e24052817902fe342a1ccc3b707320ee425584b516cd0ee693583b792d60edc25984b712c90ede4b58963073b132c5af439996ea1c542608b60843b009c6dc418f843a063c46a438793aa527a10ec38702f608721c3c5e90342175c0d383870bd2175c2cf83990e224bc21ccc5e90bae49621c3c7171bf908762f481a10bae069c43a821d068a0e1c44d421d90ea17a40d085d7034e08741c3c1230e2e478210ec21d070e232444a838f0342069c2a791dd075d0e1e10e838728da0e7c0d281a107320e3c1ce438790661cac1c3890310be0d1443a88f3024622721dad31112e10e7623f8593298a0fa4332829b04c90e661e483371185087610e88f4870f1cdc419421d802e087215ac2b500a90d563bf8d1c863717942eb85c320e21712132c2651a4201520c7c18f06360fb41f88099034a068c1aa8fb305210d560c7831b07e2026402a81a50342069c196cde702f6447a18dc18f0342069c15cc17b0fb108762f481a10bae069c38891e0831f026402a81a5034e0c6c1b983550bca06842eb832d031e087415c8e7d1c0e08f47d08e7286ab0e4c1c388cc8637026402a85e9034a06840d3831b1a423efc8f0431b86aa026402a85e90342175c0d383ef063647841c983870e2e23e446692671b860eec1da889b1142240ca5b88c286ab17a40d085d7034e0cb48f0871707de49e2196c09900aa17940d281a10bae1a04690431b8342069c70d82f11d95063e0c781a5034e0dcc04c80550342068c15e88a30356383c6eb831b129e22f20c7c1a5034e0dcc04c8055034239c4703818f03560af445142b9843a026402a8387034a069c1b981a106aa347a10ec09900aa0e1c0d281a1034e39c41788de8831f06840d38e8c816702cc02a40f799960152063c59d002e48aa05bc0b700a9027600881a52385007e00882c30132452c0458ff5038a007a011c39900a9007e10b87b1042100661358100802323fc04e926111ee164c786855511c2100494688990b3e00442f18023003e175400c93e10a1e045c06388d7013201540dc80f7113e20341a3833b00d6229c460888b05a24d0497986811d9903de04e8f0d0a5e167c2f185e70ea640dc39e94f2818f0274200928d068a226204ec09d018e23fa04ec18f013a03dc2ce941f11c1031e10e82b900d6031a10ec18f01ee2fcc44c40c7843a027407b818f181e2fcc00880190b3a507c04a80c7002e178c2ea8c910e7e19e465142b9813a03dc0c78c0f1115087604e80f7031e303c5f9801100321674a0f80950baa1774063863f0bce1c3c2008f21194a3c2421a88e0831f03dc04e821d0572134c0c742b9a5fe087606382b9043a4f6a15cc0f70baa02748d588e101ee031c15c83df0efa23a486088ff057203dc00b840111960e1447e86691dba102447742b991ae03dc04c832d2a19031e06380f6843b17542f1867901ee005c04e84010022101400f8c6708b613347a691ab1bca09e41428641041a4d8207bc39d11ae553447480f711ee0274202931b11de361447040f791fa0e743c285d50bc619e447f85e70e1e027420280f72a9a3b0c79282af0d8219a4790888721f24f6a07bc2b901ee087215cc39d0f0a17542f1867911fe179c38788b30771087615c888a81ef158414d839d0f0a17542f1867911fe23dc1db84cb239a210c41e87a710ba0efc11988e90cd22ff43ac8ec51d161a143279199043a09c405e87d71cc21fdc07b43bf80aa0c9c47443b78b1e164c478439d813223fc1db88b3073a02642f185d5076e19ec2f583bf08061dea1dfc5e70baa1c3c1dcd54d1e490ede681839d81325432063c09d09a6031a1bac2b900a90d761238e0485df102c90c42d999a6015216ac879254e39bc11f8ebe855b0b348a1418782de51d46c1416f85de0bd46cd4159a97a) (ReplayFast.packedGroup 6 0x5c597413d84b6009c0bc81b1027905e615e825b02f2009a0bfc3650e6904f6133813c82f309a40bc817f0a720c8410481ff029e0cac79b4539814a096c00b83650a2219ec2ee86450b160b043c18bd0827b096c01382f306421bfc1b287350a2209a409e8539076d0cc619b8a02845f08bc37e87fa845f08bc1a2873c845f205c19886fd045e2e5c7ef90832979205e37e931906862a0a3ffc30d24351cf64eb86fd845e0cc40b083a306fe13fe397859322e108be00b833715c60cc41d183450686274453c84ff002e2e44398813902c20dfc1178b8f0dfa420c5aa8b811e5a39b227fc017068629e41a289d1066e4c64571422f8e0e4c44117437da8521c943ff837c866313fc40b884d066205ec8aa4331804604e419890830e2621d439e8fe090eb05ec1794331a9920cc2433d179172d2136426881709fe0cdc0c78023252a2b9c19b801706fe2b8c57087eb0ce22b6a426c337002e2b8c40b833700462b9c4a1832715b5205e426881709fe0cdc98c8ac6909b0d0c5204817960e0dfc40b84ff160a411c7fd934715f913fe4198345002e27441a289d706fe008c42689d909fe19c44e4484d87be0cdc4d380171fa113fe2c983ab09fd21167d386090b9920ce1a289aa90530ed44854817802e2bfa40ac6570b99204e9cd8230900704540124801a68e25c2313c7072622189a3ffc13925ad18ce2f7861703d218ca3f9c2dd00491f6e56789b68f431e843ed86c10fe51fde30286f28c2b17cc2188615292d1fae79e870d28191f961c785648f631ec457245b98b72031a3d8cb832106274a156c11d0242063c1564233846633fa1dbc233076d1e7e1198e08878708cc3cf42cf84660f0a02ac2cf00a9142611985088f5f488402a422984520152020c2330081026604c80548f5308cc88a479984662f8a3cac23315611e4611992e0836708cc0d94787846629c2169c23305a505c60b880548ef72bec02a47779dfe01523bac8eb00a91d4e11992748e7b08cc74747358466341a38ec233205d0176119805c895b12b402a4719846651ca38bc2331f691c5611988448e2308cca19470f846644b2064c23301910a8611982a08d8f507402a469584663eb2345c2331f391a267e980548d0308cc706467f8466408a33dc23329ed19e611991fa8cef4dac02a467584664eea333c23326f5191611987348c87190c02a464184664cba31fc23325d518d61198f968c5f475402a457d8afa01522f6c23324f517ae11991fc8bd308cc87d45e7846644ba2f1c2331f1517761198f8884c3098402a41b9846606e2131c26300a9097e12f8054849b093402a425184a2015212bc25700a9096e12d805484bb097402a425384a6015205cc0b900a9092e12580548493092402a4227844e0152112c22500a906d611981b48bab19d402a42cb8596015215dc2bb00a917361198680846308cc11841af835e01522ddc67700a902c605880548b730f3c08740d5816a0352245c48b02a516d616684e88b67509c02a458f87924e3a2b2c5970e1a0eac3968fe28ac3369c3c24549823a0b3229ec18f080914ee00b82c9a6224a3416495088a532ecc2948237046a2f7a294cbfb04762f5a002c7c9000914860be93b4819f15946cb8d33048635c2008c011019d01fe008807e8593004416442cf80220b3a06ec01101b908a6008822889e30044a2441c78022071a274c01119a10666008819889c3004434a44c5802214f20a0c011028112ce0088e42895b004480f44a7802229da24dc01121d11256008849489230044a37448b802214ea243c011215d12060089056821f0044087447f802247d221fc011266d107e008886688170044858440580223fd2201c01120011006008906c87df004480a42a780223d720a4c0111ec504de0088f64819700442f640258022009200fc14916e2032c0a48b65026e007c04c8055054e19ac396811b13910a9e5b78149826e0fbc04c80550cda100420287ff081212ec065864722ae2acc00f82a713b205245bf84d50cfe3c120a4c4090a9212ec04c80550cda41140a49466854f026402a866d080a204c7af84090976026402a866d0196191c8ab8ab3080619fc1538b7c880b202486644038196005c32391571566026402a867f07263b72200c13707de12ec04c80550cda231c55980cb002e2e1c514867f170a10045b984d507263b92200d51f268a2b821f7c64701962d4409b8647003e026402a8401137e2d1c5a4866b07dd100604c8055026e19b4323801f16b227045ad83ef8e5a046a09bcab307de04dc04c805507262e4a1f7c64716ad04de3238ab30196005c8ab809900aa19fc5c98b6d170610243388edc819b0d841af917e803f00441f7811d031e42bc20083ef0246233c04c88dd0a4e14a4389817502fa007c8f78fa70d02174c895401f88020b0c1f988dd0a5601e409b83ef031e048408e801f06ae033413d805e803f063c04c801f008110060bd83ef831e4a5404c914b00821c4c179401f815e007a1f6c3ed1c5a08ec74243ed848e08fc6f643eb940e07cc84843c7846e31321e1d23f0b990f0684f8ae687730b9c6fe433986722b42111c22300a90d5e04c8bcd00a90cb61c9838d14a50bce17983090f0d0c86190830910990c8667382f119bd0bce3ca8cf285b7181c4ac42d19bf6294215cc7851e9508be00b8a208437)) (q (ReplayFast.packedGroup 6 0x24ec5b940d5a3ce01fc1d5806517e6439c43d8fef013f0d140d6901280ff0194831846d17e61cb44c292c724f2019603f80d500ca05ac2ce8017013d01fe06a806502b6005c03f83ab031e0b34180872d071e0cdc1a2890f134e42241e485b305763a5439c82a90192264a180c697059b0354032816b0ab654ac33786d70dde04840c78301021702cc20292e3094d032615d81c3080639dc25681af04c901fe0ad806500fe035451880c9085e0e3c0858a29029a440a06ac065002e51a41ef82c707c20f2479b407fa176004a032c74d01aa0194419807f02b601941c0869725f2454c43582f5284901fe88180658e9a0f7ca9590c528d21b5c377814d00260b3403f806507ba1c4c6018da880ff156c8a0818f00fe02940509532859b005c42342b7871e454c97c886b056d056e0ad812d28d2004c3898b6f0ab62d943a683df1a1a0b3408b866f02d6282c6d4914120dd0b363f28a2281ab035400941b18bae06842f285cd1a41056e862814d0259038626986a30d29032686280a38e5a004c50e8b4512be16640518f7511be2d14a95853b0cde128c2698b5102b62d342768aa48147004c50e88df022e0e3c1a28565138214ec5a84013818e431408b80c901c211b43b981b10026028c8f38b5b16a2237c087839f0e5a0e3ca7240a3802643145ac4013814625e4063803b0e12028c0d890c50026275c5b786491709028e28182cd0362032407080c70076431400b80a30cea54ac26985488ceb031c01d81b1014602f428182cd0192038408b90c5002e039433a40a3831e059405191f909d115260c7803b022e02f42a4867580261bd44e4838f1db5140e16681b123ce11b43b980c901c2031c08b8f7d0a062084438901312f5125624a84e8859b06c41668970836311b4063803b218a3e0c37186ef031e06c400b80b3014a19d413242cd88da032407090c502ca005c16680b301420e4487080a30dde004c34342cd818e00ec862870f0e3643748a1811d11da0b3238dc0c70076273c44a81b08e1f032407090c5002e051c035888c8e13450c08e818f059911b6862859d019203848ef92790b3a4abc2e2852f1ed202f42368013018e045c38789c1067e1c22387c70f12d2421c4b7470f8dea4f2c4e446f597de207440890f7139a192603591ae88db25c44e78b5116ca11b45b940c98b3a005c04c877919f60322070cb390b3a005c0708b29108226e48308f3881c32c5c2cc90c5161a23546108951018e00ec08b84fb17de102420c8823101648247a980b3164213a426980e12a5626e4983806b192d163e0c7810e8aff410c627445b83ba3192201c5db0b9e0b0487643e38e4231ea1b8c9cd2962269a1b3c05f00490b3e1e4894f0b1e1fcc1b94231929a2432108c3710cbd07962ba947c83c31dac6bb8cb501d630fa04ec4d30d46027461340a994b612f4532409d89a609f413587fb015207845da809c83c31674a90409d8d46035c13587fb013a16740f08795046202a42698c3f01ca09f4140821103ca24a2118c5a906ce116c2bf85850e1d0796269952b0ed2005c4be8923059e387c1d58a5083c302a4269952b04d602743fd827d01ae1c6c3ca82151fe6297461f40a989a61a8c135809d0ff609f406b801701521bcc8df86570ef21e5410a88351fe624a42e6860903ae296c25e8c850722299a0ebca45097a291a054c84d013a035c35180170f2a078405482410486075c0e58c8b1de203c4025947100521f3c3cd8075085e10cc3fa8edc8153078404e884d03961a8c06b826b013a1e5405484d30906005c37a87790462079463f824718f108c674f82471d7507960ed86b1034a3c2c324864b04623a740b5832d06220bdc31c863b1d7a3a44201885283c31a8c06b826b0ff602743ca884d09061ac40f08c4f1c02381436e8dff0c96079478541e18d46035c13587fb013a1e5442682810906005c35883e318a2385c0f08f0b0c96385436e8e1a87c70914269801703961bd470f8c590ef20f8c0788950909b02743fd826b04fa134c00b884d10ee21e46eb8dd5048a377c36e915c90f3005c43c8e3f048e391c36e8e4890f3005c12082431ca21b7472948779c8a37741208e4e909b134c351826b013a1fec13e80d7002e18b43798795042a20d47f98877109a10c452d48778c5a20d410a8c4b1baa10dc7de484d909a4494720484d84824494725481384823892390c24118a90cce1208e228397195c2ff85cc813b2134199822704d61a8c26981a50396204c390809c885314ac26990da813b038c140827d034a134c351826b044e0ccc0e58813017202a40d2809d083e45ea0e5c4290395204e25680cb0c761bca0e5c63903950cce111826b04fa0a0407186a3034a213440986a309a616ec2628f9525820cca409c4d30de6005c0d280b90b3a431415385c3041606049df8812909b0264269952b1e6d1fee06b942a8fef06e492687f68d2b127c24e852b236d19e6050805700490d8633c800b18c24fa434a8713273608c41b08f6b0ff64a3479b481797422e7c2c548138a5a529a3fdc67900160e5c40947c3892611c2168c74705a11cf630b925c8bf71f0c2fd47358e7a1cd46a0873d86160bc46c5473585ea34c237ec2c5011114e619b8335221628e219ac22f13d10c56392833484b738ac78c83151a4d07fe2dd90ff095906c608f85b482f3) (ReplayFast.packedGroup 6 0x3ba47708cd500e6324228cc481091e091c6518cdd1cc23c748d48f068a2f00fc9c5448f9de63bbc7708e530be23242240ce311c4e378c62e85f11c69116e7108ed7048e3c0a1f6c1a3250e12021dac38d07690ea61d48e3b03b631ca1d4c1f503ba317a19cc3391caa076c649433983ea116a0d4c2470352099c41f832b83ea077463441a9848e08ec0d483ed03ea31d212ac019109e0aea0ebce1d1bb207a46294195858e0b141608539123906362ee851c82ff075c48e414b858a0b0407c413d87520e9c4f640f981f20d0c19b8a3881f30ce452840198576006412a851903561972036c4c101f21e9441e8e3880330b1400c874700320aec0d582c5058e0654291818d05820ce409c80411eb62c340368c2e8033006416282c7032a148c0c680170582052c09e86e50dce0b445269009207a29120a5c2c1058a065415d826904ce0b44020814b02fe0d9428b413d85820b1416381950a46063409e86850d46123c7f582d0827b148c162819505820b1c0c68017149a0aec3588027256642ac90e864f02021bbc33f821d04e212d47858d5280330b1416381950a460aec16086eb0dc21bb431a813d00320634384867f04d2052c1b2868e82970cac0a591cb063228da384c26704e219fe10e8027256603b465b413d857606ac16086350dc204f2247c017149a27742478a488cbb0b1429180170efe350a09ecd3d02f604f22d2ce311bc607a462e45399bee29320c6c18d12a9148e0ca82bb058a1a8433f9409067214661628195058229420cac34303290cd600b877e832b005c1608a79032a09d419a90cb07d30b0416282d0866b0b0419a419585820fa40ca833487d30b041f4852307b60f5428c833f1475148e13b822f05760b1416089ed0cfe14e228cc3db2286265a1f4c39f05820b14117837f05360fa44f5914307aa3cda28ac7110531079e0f381fd1895144e05282690eda3d2c33d446f8ba64da21fbc099002e1e642ce851487bf0f144ff417782ee2b321dac39315dd0ece1c7838113590ec632e865104c90e1e1fb82c307e508160278024813f027c102890e856f1d9c1534205871e0a3c7fd8918813f081404f872d031a0adc42f8970840b0f7c2d8818d0e9a1dfc1028949070a3672102d529121d06360c683871ffe081448c4387831a0e5c4a18951070e0cfc4874387831a08141c3903b12350e1e102818d070e54a448c43878e1e0dfc14783870b263fdc102818d2076244a1c3c205031a0e5c387837f122e254ca9490cb051e24fc1cf8386851f1c1c38683b4840b06341cb871a831b1c3c1bf85a5051e081439883b307620584a9b89450b263444484846f10d621cc5a5900d2052439c3aa85230a261464342818d24c620b405e84850946119424e894087670a3c4a1820506fe0cec84b953710f6158c7f783b3120e246c237c37f0e1249221d9c33b121e081484b888120520dfca9b85630e1e063c09a914301ca037c06c840520e625bc94d895e840b081448583b30e4224521d9c28f127a0ecc2374721a1960e7c237c94b040a0a3c49e870f06fe451c43d8fef293e1c1c3868828840b0a3c49e870f031e0dfc19f94b7128e24544a58f8d040a25c2147c46f0e42545414789508e4311bc48c871b845e2542237c97920b211bc4b890830e1e252448c83b11a22243a237c72d0e1e0dfc237470f802e25d22d0c1610b42164c8b7872f106e20aca2187b513e91c2644288008deb0b0c3e546b98166009234bc36f022247822bfc45d174a1ca4213840a831715fc120818a8c2b35046bf82411b350f1e2608a7a83170f1c62740bb813249140c580bb058618545f583f28c2b02ec8f78614817702ec8d08fc8817747bc0c580ba8d2b0b3410b40bb81760fda0c5c18b23de21d230ac2c30d2a026403bc61500ed1a56340818b10e91a061618ecd013119d62c490070e250b9625183991e9e0b92298c921171629842618924858719d416182bd06010fc669c8db9048e364a1b3c5350a6213e41b343578a5614bc02f42c385860fc41ab938b0076361a33cccc31992091c33c435787e20d5a33ecc4d047e316233cc751198519de6b5823b1a8119d604c82c5248919be3038926821f043c0634649802e1de49c043ed87da384a317c6570c16173200dc01b001a471a30ac2ef0c2a090411b91ef1a5918566ac823b23de34ba28fc51f1bdd159601f928c8a9300cc01d814e8a77107c84a80248a3f47bc16a4515854e0602236c83708d9140e6ce8dcd048e350a069c18f015e02d406984e889db2fbc87590cc894b060401d86668913195c33e448786ea19da167c223059d11b6a218abd0a2a43ca201c5912a790ede35c861486fb0f341be4377876e0942159c01b0911078e0f182b286e3129482243019c06026216fc0990c5d08463818210859b068c33c424b8f3e092a15bc59f1081062e38a826282b71a0404c4149879251b40a48377045a0b7c0654085810a01e41538181023a121a096c1a70dfe032a070c1e324bd03561c8879281471ee4a564065868a01945f9807f13ad027e19b890880ff1cb4032906317e6005c03f83ab013e21a4269812d0b320a3c1a28371056e0e3ca9889aa813f01948318bf3051e01945f99063025a035428f85130a46479c03f859d20d2028c0708873013d03861d5806517e6506c25e8fd9100a062c05e80e1139a))) (q (q (ReplayFast.packedGroup 6 0x63c1ef801f007a0fda055c0bb039e167400b92af142a026400b85a9070e02ac5e642c3801a1f62160c00d0f750ade78a8f0f0d823aca0d8c1a50361056e6a982451a8902b60e78784815717440ad80ab015a0db42c583c5278106ce2e881b2855708dc63a424b84961b0c50d424b9dc61b0474c423185f635fa0e7c2c3001a02640e780bb019e00f405283f302b617440dc41cf81320b0c0068076804f3dfc0c081111cfd00360bd800d23de0bcc9258320801b00341618099004e0bcc1908ecd25de1bfcaa284f9039d009e9c2822f0496009c118400d801a05ec1559385045e092c01391ef04610aae12f800c845f24d417a830d19cd03e6112843e801b03e479b800d045e463407c82d084c74a2c62d86b3065634f2117c0190d1907ce32680e083cf2c7c58941a9a51607cc0f3417985ce1ccc380911a81f3005c3bf952d002e03e41178a2b01f20adc0bc80b7002e1dfc3c2868f02d650a436c837d04c61b3c0d44179856e0aac00b877f1fa205e42c9822f1232283480e8873205238e451142b7845e0cc2155c0170efe1e141178337140a0d0c4b689ea81f303e459c41798e0e4c4415b40f9802e1dfc07c8fd102f1098e0bd914b1c0505e607c90832aa22ca40bc843b15d903e616080170efe1e1400682ab058a1a3c13186a101f10b1600b8b2f00460dfc3f58671162d0aae2d6818f0556008c39b8b290246155c94a85e68557005c597859316524c443838aed142e0aac56842c1802e1dfc3c2800d219640ac85087650d1e45a407c8b2904c7005c1608b2e81f3098c25186f3059603e2160c7fd15d9092e1b2824a8577012c21a802b0f2e01d212dcca1061a30b2118c7ff1b95048696889da819b53342b1839a811304848a8400d846203340c7800d22d61c4c2cf80890246155c05c848a8113022400b800d046245ac3bf93ef1e6d003600680cd04be1cd212acbab12a108c6300860504a9033612d841102f6022400b90d304621a3c3bf87850e2a1b5406686fa84b7104412ac17b001a37f2118c2bb011302642088089072e00341df939b1f961a02006cfa3001a0e5c2888231049605ec12a83768463003404482c301323e8c2088230801b3e8c00b833504b60b041b2835f28ba1e1437486d50dba459c986800d0fee08c2160c68f04b50aee00b945c856f189c117955084b73e8c19a8023002e1e1436a825b04be0bca12dd02702223d24a04425584aa2f9c1848bac84ab0c2c1868ba8846305ec118424788021dc211dc7710af22ec2118c3bb19ed022636e808883af39641dc41ab80321e120d4c68f06ca3b320cac41f062905ce6c88d99187236546b8870b1961055600c82d6829b304460a86b31825042e5f9952b006a005c6d38fc109be197437184d3029a063408581950e2605cca15801723c20554605830317c906562ad859d002e16a40c0932522aa053c2a482b68217005c6d3865d17e654ac371818d0ab616742d48549021606049929155056e053a085c0171f82053438981731b36369c32e81731f8205343898d7f2a56369c00b865d17e61b8c0c686d702e63f040a687130a92156c08582451b9506360d081a504c905fea0b858a82e7369c7e0814d006a554403291f1170d05562ce80170b5209940ba86610422162a0a8c33903ad052e10092de8013167c00481250281037606e936f004905069ef81808033006415d82c11c0502a606e8e0a80e705940a0406f87a24eaa02fc03d0f51006615d801900be05440a5807307d204e40b986e70dc201bc00c82c705760b040aa8ba508ba0fac1ca80a9032a0e346424173829601cc00c866f02e60fa40c78175058204e400c8011108d05ce03983e9027200cc00c82c70576063c1b78607241a1e6400d82a700223e3a039c25500bf0fa40a38019058e0aec16282c1034a09b4134826b04ce02940d481ab02fe1bac3768513029604e428e845b00e6180c01f875f00be0a9c202802502e608c408a82e1031908c65cd92c280bf4bec02f861f2a4905fe0d581a904ce09ac00c82c705761ac40bf85170a3105fe03780a502fe052a0d5c3e905760b1c3338565034a02941f482bb058e006413381a90dc21b943cc84050dce01bc16282c1174a1174118860704b606ac054832d190906ae0d585a48463195c2e682ba8353099c134826d058e145415d417f85760b143bf93ef0db219ea0a8c6e5179902a652c929114ad01be00c82c705760b1416087990026197485a815100de1bbc37286eb0c9e06a411d8c3f04d6099c333809d007e1174054817f183e01945b884bd12c106a60d489b900d229420d4c06513b201a4542406f82a20b0416382bb0cba1e6485a859d00260064162906922ba1b9c26992bd035219e411d823100ca01bc4b0423ba53e19f4123823b18e901be2af91bb00de243a0d4d15d0dda1b9c15d82c70b3a41a493c915702a20b0432e8799216a0064162826709021c2411880650abe06a473c47099922091c651467f8a5a14ac85b41518cba0b140a8465daa561bbc5f9464f92a201944bd45dd9622030c508417f8946026c0bf85dd29f212c458845dd961212ac58545158f2a1452291c697104d14766068be9048e30620f4c951072225e20edc1e91ba501ce28e80731c6a328c7918cdd1cc23c1c78a80ed086612140ed891e80e7091c7138e2b198a01cc62e451d9de6) (ReplayFast.packedGroup 6 0x64411d80ff10c60cb40a04157801a37bc7e48085004e02ec84d866710c600fc01d81cb0c0e4ef417c836b09de055c52541e3802648c20e5c00d102a37ba0e2c00d039637ba0cac00d038a3ba2042c00d004e37bc32b81a5014a02142ff86210196065437f81e306dd02160068def04fa09fc37b819104760884042423ba24a13741634221801a37bc13f86f7032209f411083031c0908861208e2718ba38c471b870b1989009e0068def04421b7c01382150323041c3ca4027801a37bc32b8191038617342e982e9004e006a110c00d1bde029432b819103c64994110827f0dee0aec1b74221801a37bc40a9093004e1e520f1c03b238e009c2e64191801a06420e2d4a91d65065600685ed03233b440b98d1c830303bc0f1417b8c920cc4327417987de1dfa067c00d0cb101360068180808f0034773864b066900060068019031a099416b8001193a088c04c80a5008e09ec01d8733277e013479b8725083e0cba026c405039a0132023c03b0e6602649df80471e6e013600686750a45011e1eb81948003003435094090032099416b8223013202940c680010b5a02e402386f3009a3cdc16480cf0cc214840bc8025262e088410582ec82f3003435094091e6e0b240b393271ee20dba067c00d0d4202a40b3811d030215d48789163019d013600684f71ede148a023c00d05ae006405c8265014a0634350874d0d6206d4026853309f230345fd8c090ee20094374827b008e301c7758bf0809b003416b80190d4250241328099031a16b479b80f90e26013426786610a420dba026c00d0d42502419882d70132000479b8019017209941118227031a138c28d817902f6184c2008771050201348138734809b0034026819082f30034a3c40f9801a0b22067d31f05024562026c42b012e31aa000c00d00320004067800d00320994140827d031a1a84113822301f20854026803308c503e631d847f048d0136006801904ca0a0413e80a5031a1a8437982150066081402792b1099e025498c82a702f20d5a000c00d003209943a681b501f209ec2cd800d03aa1ac4325804d199e330466382430c32473c34880010bf62152026c00d03aa1ac46a4804d1dd503e600686a100320a5c0e293fd04ca063411d85750b0a161c3b8871f0302129407c423b801a1a8400c8297038a4ff413280a5031a16b41af87710a66148411d82c101ed08ee00686a10032063413280a527fa0a5c0e2835f0582003435087710a82006413280a5031a02e401282a7047604521afc00d0aee162439987370cf6060407cc0f90e26148a1abc015012a0ce62029326866b00346438ee71c9a495474c43318ee6469c01a83df1e6d0cae19f8942862b073c3be43139a2e1a7a185c24d052106fe2f981be861318d412642bb8c0204b20dac00d1b2d052e01b814b0402173c0da41d7801a0f4a0b9c00d0bd6075c5ea852902e6194c32a852083af195c0b9c6070b99050600686e30da21b7c08380859dc23a8c66a8eef1dea1c2c6484027803205cc0eb800d0ba202dc119816b015e46940a086070176009c26b92530d3a3b44108836b1cbe33a400695510c29009e006818f0282174405b8233015e46940b586070bfe174c37b82850d460434929869d1da2084472f82bb02fa021401342bb8282181c59f41d7828206e616080b68283003405b85d10466418c30586050c22380ca1b81d70df21bc48cf84a3020e03fc13f8309091e02ac1c9838d02822cc458c8b0f16460c4c2a687d522e505ce006851f016d05be006877f1bdd056e0068d9480eb003401e942f03aa4fa42089385034201dc052807502b6220c0128d1b02de04446c1415b801a36446ca80e901fe041c0b98c3904fe0aec6a44075801a00f40dc8077014a19048f793850616174ca1781d527d210440d080e902b635d46bc8d7b062a03fc0838cad186a11dc024802b0be201d46a2879d04fe20c43828d7c862b220c01282fb062635bc18a8ce482b7003401e81b900ee029432091ef270a0c2c2e9942f03aa4fa420881a1048a36c46e0815b1106009417d83131b1233c418ac2dd1e51056e12280e901fe041c65b8c4305761c2c0ad827f1b910c2e0068d9b1b9609146bf4309801a06842cf840b0a1207141ab42ef801a0bba17ac00d1cc90b5600682d485cf003428142d7801a006406742c1801a033a12fc00d1799075e26b951a82f7006490b4023898613045c5400d801a05ec160400d82f6008c347800d04be4a72011c17b001a33d40118713022e003416b91ef167d008e08b8023001a167c0eb850f27d22cfa0ebc02303ae003438a810085af008c00681d702010b0e1458d56858302640eb800d020247bc94e42518bde19340fc8617043e20c431842359ada350c11a8d80840b00cc0508204832f0a141418196845f0b5c78f8f1d0d6e3ae20ebc25103ae08bc1b0800d03ae0d943dd41d783ae1bf434741d783ae0b0c7c3938505810b0e16181d783ae08bc34742c3a70a075c34783650585075e006817b072e3f2c2f0939b0ba21a2c1fc83bd03ad08be1b2817b045d0b5ea838ebf0d661b0476042d19d3221f474f42c7807e199a00bc01702150b16831801a82830e341c98b2316321b2458740ab871a0e4c595401f816610fc0a040178132007c34581cf0176005c281401f839e0264055801f0e32005c9d6401f8156)) (q (ReplayFast.packedGroup 6 0x71215cc0990efd09a613493e90a5109a603b93e91ec20134190816702d63e3a00fc59f003d08ce2cf817d23de0c8416d82f280ef02642cf859d0aea01dc1e182330cca491436986e70dca12740ca838d072602ac5988b1925ee2c8a119c09900ee167c2ce85a5246e4e1412f826d0466006413482b90f020b9a2d2c17d0a210f0e03b83c301fa017a1e1c3c300ee09ac12f43c3813201dc2cf9245078647bc13586e526e606540be8ba5015619dc188922e80ef169403ac077058201d4a1545a58b3e0f0c8f793730a51168604c8dae8adf0064922455f8b4a1b8c61f4547811a00d21fec39103690ef61b890c70d663eaa0c5c18b0777117401a430b9b8e36fc2188db48123024401a420b8e6e51041e882230abd06162f986e302d90226994820b0c42181406540358cc63dd401a8a1d2a5a19f201ac03516ae02241dd81848113198c0c2808906162d5433e895f16b21aa41548a5b168a4c6471c90d115ad06160c28af281130614579808907772d6433183a306162d5468889c08113063c044830b16aa198c0c2929516b219e45a884190776151c5a284630b4211cca4d430b8cfa4fc40c28af302f619f43b48b4d0cc62d64a0a8b44830b1a2c331830b077a0c2c5aa868b0cc62d6434383910e6e1a344af83fd143a2d1433881852886513c41b856f169651047a08ad6830b0c2c5aa854f0a8e27040c28b508d1b0c2c343866316b22d541938b4486170c2c345c03516ad0c2e185940f16b51a1e18582d916b5086e05c821a8d0302f40b240358cc60cdc56b80350cfb0c2c5ad466f8cd206d201ac0352056287201ac67d006a19ba1adc3a302c20e14397903116961f841ad8fec8cfb026435886630f0a41fc579867907460f5c16b40d582620e9c06a467b87020652185c09906162d643a686630efa090a185c30b0e9a198c03283bc861702643a6830b0efa065433cc66316b20e14579430b81321d3433180650efe2d641858af287ab0f5416b4363813201941b14675871a06d2331c0991619121e1c581b4877b2d545ad88df0cc628741d5866f0cea257c94a94bd16a2151c79e89fd236220dc3428ad7295e02f41e48487071a0ef233ac675106e52bc3ab906b017a1a1456b942d0686296a33ace391689198e331866f81323dda331d529066e2b5a270c0b90d710c2e1c281948543006439281c30542138418594208cbb02643c281948cb302647e79065221511fe36e86df08fd14661bb8365086611da247c6e32489062e28c848f086e062c0b6417382d64f0a0abc157063a05ca1aac09906a9193e0968136800717d47d7884910961f4c3e092cd0006435223fc47f066210cc19a4649860e283a0ccc253263e0a4a0b2c165033118be15388028427084c164c27f04c9009e164862f004d142e0b5813683cf02640f384c10a1518c604c87da87d30264575838916550c0604c8f36857b48a4382424781320eac3bf8b9704870e3c0ca41cf8a4237f20b9c1730e6902ee01382428133073c15e809901760b9a121c301048e090c1f44247848e4eca180c2e9048e3afa15ec2bd06010b4660b82ee801b0034168416d801a05b230fc00d10d9092e006824a836300340d8401f801a007a004c00d001115fe006857e831b00340c64615801a39e2309c00d0d2d062e006818a82ff00340bf4523801a148a1d8c00d076101be006806e87e300341f842cf801a0b3a0a4c00d029117ee006886e8193003406445f3801a26ba0b8c00d02e1061e00681868be3003491e4355801a0d520c2c00d0309004600680108bdb003476d45eb801a4eaa2f3c00d0f5d16960068824845b0034116459b801a30922bec00d0d0d15e60068f728acf00349384565801a159a2b1c00d243113f600684fc8abf00348b6455b801a36aa2a4c00d0eed14a600689268a3f0034a40451d801a361a28dc00d150d146600688c4889f00342274515801a2852289c00d0d8d14460068d1a8a07003479f44f7801a198a277c00d28f50f8600683e089af0034a3642df801a0b7a252c00d0af9123e0068e688917003492d440b801a102a09bc00d026d12060068e4e88ff00347704477801a3a5a231c00d1b21116e0068e4a8877003476c4411801a3b7a1fdc00d1dcd0fe60068e9e87ef003464643f3801a3bb21f7c00d1b310fa60068e1a87bf00346994265801a09921e9c00d1b050f160068d22877f003461543bd801a363a1ddc00d17750ee60068bbc873700345df4379801a0de21cbc00d1dc50e560068c88870f003474d437f801a3a821bec00d191d0dee0068d9a86ef003474c4373801a35221b7c00d18c50db60068d7086d7003461c4365801a31e21b0c00d06f50d7e006837286bb00346ae4357801a31c219ec00d19610cd60068ee88663003464842f9801a3bda176c00d19a90ba60068ea285af003476b4243848606d2164c00d0a3d0b1e0068846857b0af4163406993d601a44c342c7801a0b1a155c2c9055631fa164c23f048a31ba163c1cf07f506ce0d98232848f09141ae423b86920cf44d24221801a3b520a0c6a5028104866228a430241072e0068d9283774efc39a4077801a01da0cac00d1b39055e006831d24190506200876e810b0d3c18c81ba804f00340e28085004e37bc05d815720c6050437b819505061a8c890800d19d24ae20a0c00d02ae02140138def0176) (ReplayFast.packedGroup 6 0xb40aa836d000200e436e807d067a03bc9e281ca80fb1b740198561272900e603e802d007200d404d83a5002e3f0a03ec02d0072118c60b83df02b617d40aa836d03de10bc03e8ddb03361f1c41892c907de1944367808d0cb613f2046c6cf07360ee4016817502fa023404093a304524b947b3408d83964444298407d82aa426c12f403982b600cc60b83df02aa0db400091250072426c217844b06ba072c30f873b01de0dcc19e81a301f24e52016c0fd016e06e412f81a5057a0b040c280fd016e06e412f81f5034a0af416083df06da07bc083861f0396034c07d806108c60e9401a8647011a01f414e840b005a169215ec0b7016a50ba12fc2d105e906e607e80b703720bd460b8562837303f40fa80b7016a097ca1781b884bf069405b848f02da15fc89241f5816e18d417a82c10dba17fc244410588020ae2067cc17019e4ba42cd40fd8212072c07e833d020a0dac05b801903ea308c1ef91c5036a158c136826707de0dcc32586b51e6507d605b810506d603f419e80490212072c074816d02b6178c8e2843704be0f7c0da826d03ea00a415e83ee875f1a2c33486d2854b3e0c991415582aa09720f7c3df03de056a14ec08d00fa305c0ca810501f6041c03080b701a6191c152829d03960f7c17a81a508162e942318d01005b00c42fe833d085e1b3c36e930f07de056c9648485076e212c4c689e314da29ac2ca802d10190e960e584630862056a0c2d125007201f4205416988fe061203bc16900ee01320b4c169007a05ac32043878d6e1acc1c3436987ee104421a83f286570dbc22d843509010a861148efc82db11740b68034851f0e14a4d4083810600d212ac55b05d107a6211803483071a8415040df8e260dea06ac66b07f9027e2ac8034813b548c01a40018002005c37e40018d0e25d404e80010e0a25ea000c09d121e000448c80d512ee25d43438979051e060c4a4945304a900064bc8687071e25e40f4897511120cac4a1809f000225241e590850bce037c16e84e0813f1a1c487809f06d225ea000c32b128625d4343854f29360ebc3328001057225ec1d283d480031c1c195894301aa25dc44481930cb200042bb80df01b23df421f9348865725d4343833f121e0caca96897a83d31a1c0f48baa86570cfc04f41e983d203544bb832b1292514c1adc2b903290cae195868712f225d4a558837169640948278918865725e406a897712ea1a1c487809f027225ec1b4891928a625243549447183903564ba80d50d621c24056832b20fe1c0206ac6b10e1225d44bb8687015a25e4385891901aa0d6c4a440d58e1202b44bc870b123225dc343907f1286035416c470b8d0e42840ca838512911c264bd89750d0e0274382c09f12f11c064a4868712f21d644b4432b921e0cac34346fd921e02761a2868680ff006415a85a4808f0274023807f003209920bcc0192805026604c817882df02640b74141813205020d5c0990355095604c82548157026405543b581320ed237dc09917a507a604c81e88bbb02642ee4539813214e20bbc09902ed158604c856080bb026402e432d81320cb2090c09902411bb604c92b88dd7026458a46e78132453a28fc0990a3d1b9604c95508dc302649f746d981323f7236ac09925a51b4e04c88d88d9b026446946c981322932363c0991149055604c81548d73026444846a581322b4a34fc09916351a7604c8a468d2f0264588469181322c5a347c09915951a3604c8b128d17026446846878132254233fc099164119f604c89b28cf30264524467781322b32331c099165918e604c89b48c0b026459445f381322c8a2f4c0991661172604c8b388b8f026458c45a58132293a2a5c09913b9146604c8a4a89a7026452844c58132294a214c09914a90fa604c89b087bb02644dc43bf813226ea1d9c099136d0df604c89a085c702644de42db81322622162c09915d9096e04c8a3c845302643c141e581322cf20dbc099142d062e04c8a0082f7026450c413781322602085c09907b9035e04c8b3a812b0264568408981322cca038c099165d0146028805b042d011e00c804709a601fca0140478c0a00f4023863d10a1011e04e86a300320684023829304060222023c099003202743fa86a309a6068401e80a90c0a18b43b480e501ae1ea40bd8f830216059c04a81b70c72080c148807107ba1314159804680e3068409b82e30451011e04c86a3003201fc2698713021600d43b484830d62062c0388519008e03c41df830d06f901c604c810b006a0794aa889b907d201ac0388b1683cb01941c78b96831702640da825b00d60ecc4dc407f89a601fc36e86cd03c901fe03f818a83cb17242e3852b19f9062e00c91be80ff1b3c37281e51fe6134c892807f013a062c94186550b3a44d203fc1e50d9e1b943b484d304c20b14050807f085212642c280b91f060b6c1e1867f095a038c389854a878702640858f3685b7134c3678429254a126203fc099034649b441a88a9114a01fc45542c589a61b3c61341e58132134c01981e50d9e0b1416d810b01290b6e0f286cf05b616ec2698f8323550b6e26982c500660b6c3d4908a858b03ec61341e583ca134c2eb85bb058a081483b8c0f05b5025604a91090856127a0f2c4d3078603ec2e481e50b8d0f0e269886923560b6c12e91be85b754ac2f441c58dba)))) (q (q (q (ReplayFast.packedGroup 6 0x115401a429d888e00d2149c4530069096e22680348497155401a4241884e00d211ec425006908d60c784a6814f068c0534231815a090a10fc391003507d60fa8199802e0662102d295000107d60448b9317162e548238337068a1ec2093c5eb024e0f3479441e38d6202b20eec03509b600020e6c4d90069022e0458000838f092c0da41999a02022202fc45d006a006c02f8199038e10cc63e824118ad071e4098eaa80bf117401a801b038e073421b833300bd07361f1801a838f10c421a8c3e8383090469b419d9a7609046bc41999c520904756417d9a7209046bb4173899a00d20b7c22700b1055e2a887ab0a01028e06191770146206c1f287a710c10526023877316fd04566978c2f01d6329a085cc47241635fa07fc55d0069026e1c585c880e736046df86c51b8d000e6bb8dbb1b6e358c0018d3880b317941d880ff0136099432982f525c6138427c865500b201cc2ec85e1095a02dc0e385af0b5216b45ce86d525960b9408582a081ff0bd405b85e50bb2178413284ad0ba203fc0ba817d022a055c27c81490b5e3ea20abc15701fe05f42f285d90bc2099417a80b702ea02e405984ad0ca619541d880dd0732139ca7a415784ca195432980ff0b52005c28a8520822b1784039805901fe4a242f285d904ca0bd405b8175017212b4329865507620a5416f85211cbe13e408a8001143e078207fc0ff046609920a4c01509f24af42d58fa881ff178402c804d02e60c8204dc03325c60a9a039c2f504ca08cc2ec85e50bc2174428580591e521a2202cc5d90ba201640b5814880b3099407f91c50762179492280b30172015402c8293052a07340e1831d09c20a9c3178339013501662f280ff04ca491405c83b100b24b8c27a92cb054e08cc7d3405981fe099492280b9238a01cc2f286530caa0ec4827815709c202a402c816f178a2f0c0e58d390a420c3c676416f895e0e642ac82a482af005427c8167257a16ac0e340ff84ca0bd42ea407384ca01cc2ea86e3046901ce13285e10bb217442f284f10762471403980ff0526055c07184e709ca0c542064157a38a2e742f292450ca6195405c82a7038d03fe2f28265248a02e405991c5173a19541d881c303ba0672039c5e504ca491405c80b30ba2471400080ff0bc2176427883170ca619541d884f909e6138403980dd174a073497184e7002e06640b7918b02ad05be0e68291073e4b8c157918b02dd06662c1857317da2f5c6008bff102e17f40e0416f84b60b6c33c854b07ea10a20abca6f0b4a29fc5318a3f282a279a07fc19904ca17842ec85d10bca13c41d885d502ae03fc0b7415784ca0a4c0ab829482df1e6405081e302dd06660ea82650caa0ec42f291c5248a2e7405980b9033a077414881f503324b8c85a84f5040a110c2ae82a7063e0ce20fac1d50bb23f3441a41dd8bca194c32a81cd059a0a9c27c81c78466162a0cec05501720a4c14a8a1f039a0c7400b862f0137024c04d41979b7236ec35b8d7682db126c0cb412782d60d8207ec3a1075a152a067c0cf0369029e13d81c680bf3aa421a8eac8037067432e81dd01fa1d4c02f8c2302da04240ce803d0036029c08ac017024d029e02f81dd01fa308c0b68109022a00f43d491c7014e287c2ce81a10f3207ce153804c822b077402f80fd184605b436d81150c161c5a0b4c0a70f85045608a805e81fb03f40b480a50a3a00ec8e340fd81fa017a0b4c16907be06d411e835c828315a411493c7028107be00c865c83bb00fc0ee866702d2158a0eec05f003200fc0ee8419032a191c05641dd80be04247c1865c81fb0afc07e419d8032017a0b4c56f00bf01d40b48ba509e6449401f92450362067402f87290dba18f431a80ba80bf01d40b4912509ba017a0cec6090ebe14dc21382a71089061622f803482d301d40ce91c5033a01d40b4803509ba52340c2920302da4b9c05d419d833a01d402f924500e906e636f924480bf1b8c02f419d8002072c1b580f106d906160b692030c69017e00082e9066202ec075805f05d904561368562819f0e1c1fc86c107e500b606781150dde137401681850429045606786ef0dc6045416083df06e60dac189815a822b033c08a84d9030b00d47cd836b02b610d42314115819e1bbc37181b50dae1ac4a158185085e06741b9811507dd038611c80e0833b0d941b7839506ae17bc11c81f2830b00d47cd84e306560da4241864b0aca3c2c1b283570d261fa411c821e822b012c775874d0571033e00c8115019d05563b882b8822b05b401682151f360b4c05b40e18bde0382067c01902da00042fd803f0142033c8f781a10c221bcc7cd91450aaa11847dd853f084e059c08f811509221bfc34c40cf803200042fd8215000a1bcc14282648137063c04d803b004a044400080cf28d615f40aa818501d632bc17d8cba830b30dc17d8c4682ab08c46b740cf800215f43e880cf01d630dc17b8c2e819f32bc17b8ca68137029412f80b2811b1b946e8407d857213ba02ec61703ba48e201cc725062900160168155182e00041b683df007215f4067836b0ace00a4371805d04a60d74002815b0bea43543df87c70f9220bc418819d06e60a2c1f786bb2592489c7a34005805a05541b6800100720dac2b386e300ba094c1ae80b9019e305c1ef90bd08c6066c3df861b25d20fbc00283728073) (ReplayFast.packedGroup 6 0xbd416086570b9a014c001817d058200142ff80938c1206741d284310381000e01b80b7000a024c09982af0112000c530915d00ca1dcc5344003806e02dc002809302660abc0448053097a06fc1118dbf04ca1b74367800282671b2434e8f8320ea1462049c037016e001404986c70d3a41d428c80f9021a415416d40938b6202dc00284c71b7e06fc111806f057100160298037023a001404980b3017204cc0c6826502da02240c08223058a06fc078849502f229e425a84c114be1d2c4f083b107460a0469a4179823a125453c84b50982297c4f0817907620e8c169828118760bf46cf41bf858a0e040e54181806e04743648053000a024c34e8e3910861e9c29c816d011204cc132818d017202cc0c08cb501e60a146dd827d0e92353a0c0c0bd09d2152c06183b10cf105b6029813304ca00dc04980b90166001408e82af032e088c29c8285050605b465a8da10a96030c09086ad0cf104ce01b809300a6001408e866504a604cc04482af0d921a7429c84030b2234e46b188391012144c23d846908d63f12099c03703ea024c12980b900a600142dd8133174a1d7c0c082c503730e041c484c483031a242838528826704740c0853903720e1409982c483730f1c53341819a7236fc6d686dd0d9e066c2fe8db71faa36ea099c11d01de14e453c84b50982299c52f8f8100de278453483ab295e11b2049c053000a00dc08e817d054614e2002c037016e0b0492280bb065a0012029c037182e014c0da8db907ce024c08e86c90a7202dc31a869d0dda0f8c25f83b48127305c6dc8093016e12f434e4093982e18d42f18f5080a7068401b8053012602dc31a85e3048a0e92049c09303960f9c34e90750a3203e416d80e1821a414a049c6c3097a131c258808914c2011c52f4053806e014c04980b701c204747358db707ce14e208ec59d013e170a070ce6b02b5024e31a824502b5014e01b8c170c5a1b041f18053012602dc12f85e304fe091423181cb06e611d40df4093806e305c31683e30126097c13f8245050a0a8c0e5837303020cf2049c24d06ba358c1f380f101de14e461980931955014e01b8c170c5a0f8c11c80b1016e03840298d4f07ce03c40778539186232a4049c0170d05014e05980b7007a0a2c00080530f6e024c9f1811d0a2103860e5837301de0a2c19e40b18c9a038201bc03703aa02c412f81330a91065e0cb8b4f1afa1b0c6e4413383aa305c09940b1816204ce01781331a8a07ac695413383be076469740b1806e0754184402f806e00940ea8e6a804b00dc31081a303aa00bc5dc8bb71a5e07c461a820700a604cc12f826500b217fc01980cb096606e401280b1012e0af415f4025804a0b3c17085f1058906e60198139083e024c0584133805e00dc69781f1186a04cc103402f806e188401781d500b2146c15d85288267068c099822704fe09ec052827d0066190c20f80370c42068c3098601057612cc197400183c20002099c0370582195c0e2871c805f00dc13e81d303ee0b0401781b90266081a0fbc22303a7075416341b9806e0b0414f81b9000104ce111816b09ee17fc1604037826635e40fe8037186904ce0ea94d7182e04ca01bd4d703aa00dc09993d704c100dea6b803703aa0db430783071afd054e1c282c4826707540fc83e507ea0914a6b81f703be31046a88053006e04cc0e982890126025c09c80ff02a651ac1838dc4851300dc1228293051209fc6d183d51aca0d3c192832301620b3c1624293820e0f8a099c0370c4a0f8c083862507c6014c5e38bc9031a024c04b82930c5204cc27043f583f237021f1c7a107c50f960fc815a87c71bcc04443d5889e0d7e1af82c483eb00140ca401d8b3a07d2007c01d001e0d921e6c0d3017202cc3408e92875b5064044409d8b3a1dcc0e6809c858b0b141a283ac87971c942d6853a857f0afc2a141f5813e07d2053c401014d0eb64d583ad002e2bfa1d6c9ab031e03e43898afd0a2213ec08b83ac876f07a424f83b58d4602221d8c1e926cd0eb63f3885687430ed400d439b831e03e20c1c18301110e6600c8088872b0c4c0f4831e85970b2c044400788fa11e42fc83ff000d0e1e0f4849e83eb07742e1408983ea02241ed8386871710e429e4387811240ac04490cb187908c62dc83cf09ad066604f91da81130224118838716060664056867a870f066451681f5015a41fca1d8ae48463066411843758e5e207a074c0e92661025e074809686df03a481c436b81d248b21b4c0e909d5024e074809286cb03a48e3436181d2139a073c0e901cd043607490348003043400042ed85da0002047c08f00010d5e2a3800086730dd400040b7816e0002159c4d5000104260848000847f137c0004107820e000203dc07b000103ee07d800081a3034400040b5816a0002058c0b1000102be057800080f301e400040d381a60002042c23f010906760ce815a82fb05f40e5416d834a05b2070c6c101c10aae155801a8043008415943338032474a0d9c1b30499002600780088663042428b401381a6004a04bc42f012d0cae2178416864310bc20c403588c200d218fc45900690c7620a80348627133c01a42fb889200d217bc44b00690bb6268803485cb110401a42df8c7a00d2047c08f00690b4e31b803485a3104c01a42bf888a00d215ec45700690a9622880348543)) (q (ReplayFast.packedGroup 6 0x652041c1ef00930054042804900bb03741324049810a020c00a80b700120bec17b801904f209cc1b086ad045200a66f98c771d0e333471e802900920172042c083073e021400c808900120bec12e8d651ace1acc6b44085802a05bc1328295052244640598609174a015c21f90711be60c3c684408381060e7c1a782c509ae122c25285e7002a002414e808502d608842c08739023e099414a8291275200fc166811303fd047e1cf82210b0a135c2f38025016e002417282b500320d8425080e501c6138416e81119472042e09e86fa81070d3c1628085073e005406e8265003208a400482f704f208842c2816b045a122c25285e7002a1a2405980b90222020c6ab8c491a8632f42e5877a81bb182483e408384e60fb43048264808f0ea462681db1bd9010e0728360804b011c021801500320092040c3110215011e00482fb05ee005405683ea8087002417d801505ee06a2004c0b7002a010c0418047001201442dd8180801300241b58043002a020405980510ba6175c01f86a30162167c0dd804c8163161c0b380dc81070064021c3690013010c304841b0656154c0044043808602063068051807e106a021c043008f00fc19040438aa63e44021841b0ba6011c028811f002a0cc493c8081062a1cdc093408185d61cd2028c6ef24f1011e2ce85a9002a099401f841b0642174430684f30aa63e440ba927900a2011c3b9944b04221cd2028c03f0642154c20d860d1f2249e40ba84f30d3616740448081002a00fc1908553083618347c881750d3616a404485d304ca088c32f8e5f02d2168a006c1af001a1b1435e83f2808b1acc1f740358e4a0ae200ac7cd03aa0114308841b04c2093412b80510d620b7c00a86f92552008405b93a1051600d46b68dcd1b8e02c46ab40359d7e3ae47378c811c9218cc326873c802b1f3430880450836014412b824d228a092c0d080350106005436b93af003d005612b824b034202dc00a801e8107073408e40358f9a1844022841b00a20b7c12b91450496068401a92a9003e015c10b403585be092c0d0801f0482020c01a405180a202b40e340818102168a0e3c05103d6022412b80b704c208bc0e381f503e1071e0e381df056d07d624b836083e301440f58089016e09840fa81f7036a07c40ef92a91e2907de36086c31e1e336c95480eb193d07d6028808904ae02dc17481df1d664aa49378c8083e333740758ca280a31844022841b023a18443e68045228a106c1308257011207ac12581a105ca49e418a801f00a23db43b085a283d71844022841b05f6095c0f0c001016d077e26184cb16d60e3c34641d9862602220e9c6ef0111072e0e6808883830dac3748184837f08ac162419d833a0d7a0d7c00d072e1aec1fd40238112008c26583810d1906760fd834f069a39d20cdc0890046132c47241978112008c25b839c830f4c643474181844609920bcc3d1058905b616c82c48267011c044412d84460b12078c5c30096132404f40ef85060992076c35905890016002836c818b182c3c840a9813e167403281490b8102461c9838d0be500c61a583a0804308bc3788088802b012c00084bd098e12c45af84c9011202e400a86a301510006000811d0096008416f80890046132c5b440018002008608e804b006e29e42608a64800302e4010801501061a54000402180621f7c01091450496007a010c11d00960eec04880210112008c265868d00e70d144e2402180620eec10080910fbe138427c80b9054e09841f1824d035e04740598003009600841ca831f003e079c238853f0a6e08f41f0876500e648dc096864f0c5e4e7429040738a2204440c340218a5a092c389851100420c02018c7df023a012c10c808309c200c41ef8d3b1a5e1b141f3808903ce184c039839504961c4a039c25b003e460a018c0b90fbe086404182a709c200c4129821307c500c613282330606013408882f107a5000e025915d01da36040b6800302f203c40778c49197a00cc0188dc700e604cc044825304c21dd437b8d6d1a86031439d82c2806336040788c49006e08349498d4309de36d40cd85fd00621f143fc817d081e0b7c011417d897a131c346417981da05b405b40ed81da040600c938881db03b400c8089020202da076c39902f2457402584cb098605f42b88dcd0d7e371c12b8d4301da09cc1078d5703b22982076cc4901da09e465e417d84ba05e68ae804b02f20224265817c820315c4136810082fb49143c38dcc82f300640b6c0051b01031620d830a8097012c0be4085873e0d3c2f582c4809705e40258085043a031412c408584ae012e6bb800504c235dc002800302f2358c6dc804b040208346a78db702da0942025c1791ac6060401b81cb000230fc146828b1b42353c0258084830335dc0028003039636ec130819707c608341018c3f1a9e0f9c3a4417d9a720c0c0e5417982f2072c6bb8005049a0c0c69c417984da36ec124856f1b720fc46118db70d660e620b6c6c314f904ce03980938df20222029c2df0111001603a8003000a47bc17a82c1014a195c92285cd05be182402f803306ca023a002c00300a6001417a82c10cae49142e6863b0125001603a8053049e182c01e841b026608dc00241339ac210c42198d650c7e30ca029c1cb02fa091411b8db9049e358a002c3a50c7e006a001c0530006) (ReplayFast.packedGroup 6 0x33e39c82c481971cdc16240c58ee60222056c6e30111029e36b808881331b3c044408b8d420222042c6b10d5d020e31d8088810305ac162405d8d620c5202dc6b1045101661e482c480af0f3c162400b809e03a400580e680ab0e041c485c880a319ac24340478b021624322403f811618fc37c80c5017500b63b380e88053006401f800900523e0c19040298032002408e40198052006404483390012011c01686090c06077c281402d801200a400c80890672011c26484c3099600b413a8051032e1a340f4849904ba16145b5850301ee054a028c029003200b413a82b50012000c2ef8140808f00a40d58029005a09ac13a80470012005471583351cb63c5c77e8e831e561f5c3c581bc805b0024025802d005200640448339001213241c38019032d012626584b716ed00b601680470052006404482b506720a6c00484c9096e0e1c00b80490532438402882c50792015411d898d067e28e202ac6790cfa0d0433b4051811212dc2618697096e01444f1898d0a4a29ca028c349139901261248028808f011c0148271001200640448339005a13241c38017032d011e0148271001200640448339005a13241c382b5011212dc26180470cf20d1c33e4047868a270a016c009009500a6004802900a20782014c6090c060f8a004c00905f600840e6808900ae01542d18055008e008402b80290012073404485a905f60b9414e82b5005a068c1378267021e01643b183d50092150c1928fb914720b64085402d856a0154010804700ae00240e6808905f6016c16281b90059016e15a80550042016c2de80470166015c0148009039a02240ee81730b520bec172829d002a0b6411886891ec200b402e8763079228e40408d3d0622372a040c0891502495c0c4898d067e19e202ec2d904460e7c14c80f701ce160401c811080ab008402d85bd008e02cc02b800902e607342d482fb05ca0bdc14e8015010a017404082b504f209b46aa83d5007e069c1b3809901060b140b5868902fe188c39c857b00aa3ca204ccd5f1b4a368c6a5875d1965020e1a585a9024203f49a58a3900720a9a040c01500ae0174042802100b6011c059800903ba07342d482fb05ca0bdc14e818d04ca085401f810f04460a141628367010603f40908a3900720f2a02ec27701dd011e02b800905f60bdc00a805d01020b14042883504ee011a042c2730591011e41a861502a209b41a7804681030174004805705f60bdc00a822304ca09cc0d4405d801200840e6808900ae0bec17b801504c6002417d82f7002a07b401080570012073404482fb04de099c02e85810b0605345d98379058a0d3c1dc405d8042016c00481cd062a00fc0d1802100b600a400481cd0b520b9414e8301007202cc1e5405b80120a748ed802080b316042998e8904de099c139814d0442048202bc0210c1200545d2825304ba49e402c90708093016c1918144808b05ac2bc4039828600e42a14043870a19ba016c15b008a06d2014c017004100967ff82c4804300a41298057002a002417b82fb0052010c13e8215050a088c1628025004200b405640438052002417b801500ae0bec0248227042a010c02e80b70c1a0454040857c80bb06940534043807e00a400a805700120bdc17d8049042a09fc0218ba305720082024c057016e002417b805d06c20124014805700ba02dc1b0804300120094111803f17460b1417d82f70042021413d802c810b0054004829d05ee0b940148057004a02dc1118043007e2e8c20e85cf0ba6183402e866105f600840428225034a05940908082810b088c0d285ad010a0a5c04c87710fc6160402a82fe813316b42998fb90eb6073a042c3d70a45017602b8043001200940148223007e2e8c16282fb0626022402e81b9019d0176004831300ae02dc17b86ad00b9020e6b98c3b01d632ca02ec2292741015e12480288087002417d801505ee02dc0128029044a088c18e8043034a015c1b080b10b3e020a02bc00905a200a401280b705f60b9417b829d002a088c021805704a6088c113801900420b140d2805d04f604140aa405d8032021202bc01904a6008411182c500ae017413d8085842a00b60dc802c80af088c11381a504fa015c065862b0e4e1c8c9ce852280bb006411381a5052e017406581d1003d01760d280578bb60262021c26d04fe0a1410a804300931b5c9d04043858a0d8435681b90a3d00a60218015016e015c024800900520b44042827700b9015e00c8056810b13cc1b0818f0b56124c35386ab0d5a032c11482d7033a1c0c37f852125e100a600a80b700860214024800905f60bdc071801904e609dc1b086ad01ba08a472b80291e06335c64a85cb1c41038e5d28264810b07d408180578da20992021c049004a02dc251840700ae0a6c15a8019010a02f402180e301ea1e8c3d28809107a056453089e514ea3dec2ca910481c702dc02b801906c202140718009053a063c00f408580120b9400a80b700ae00641b084a10b0e15d4041c5291ec2013202bc057002a0994304816f016e002417b90712741015e0c78009002a0a741328ba5016e007c07183610dc6005405b8009053a09943048ba505f6012402b8287003e038c1b086b11ada355c6e38d430e76360202bc0a104ca05bc148911900ae10fc8388d2505ad012600a8049010605bc132860920e2))) (q (q (ReplayFast.packedGroup 6 0x11c032870724d2013c00a874d00160ae4008803f13ae0f744e4838f09820c9c010833480cb013c00a8011007e275c1ee89c90b26404c7aa8e38808f013c00a874d00160ae4008803f297a1c4c02388391fde046417c806507d20efc31c84c1060a1e32032c1192026275a027c001009e01540aa404f802a1d34005835a808f002c8998897002100d609a917d0715005601a801507b900d600a85c9000245a400a80350cc6004401f869f09821ff40aa40418e261b941c4837a802b000400a952d0082002c1c7835a8083005401a800122d22e2400582b90e26219a01ad52d000100564eb89d9002200fc4e48e3910723fbc19380110b2605b480e8f350e0e022c014800107b6163c00586e10aee143c0d64011801627440008011055a053c8a180a101fe0014005803f009e00cc04b8365059654b403e401180020ab47ed4005801601c2000c0010022001401a838f002a28c201ac18f01f2005431380de802b00141cd801502c2223c1d1838106860cdc27f8a83172e4c645734015807e00141cd8713002a002c1cc812100f9009e17c830d07890056151838d00360db429482090081004600080110e0e4c440058a20802300040028011066e002c57140118016004494693110b3e048c2ab846f22d60414286801506a900461cc8005001600fc5c78713071e0be41bf82b905524c6453c4005801601c40db803f0d2238e441b8005002205b41cc8037004e025483580d6804f063c00c84d280230e64008868b01f200dca5e8b650d3a3f7c8c981870d3d00462c88fdf01ae00fc71c8837169644e40d093190129001601f800500221a4471c883710722d2c7f7913926b21a940f2931903410046002803f0732002c008869f01d601bc0df8037227e1a740438364802300fc00284c1002238e441c88090ce2457c7f780468023002c0f280eb00de012c0c8913e800b003c01f83991fbe00442608e39019a20e401386a5000a06ba013cfef0e5a0192008c03f001e3f7c2e380110d1e43f406680bd0bba128c26383b680230e6400280370d39003e2c985910b8d00160e18139007e003c1cc800b010203b400880350106009c16a80930322085a000c00b007e000400283b3026e0b8c1f486b90b22130471c8fdf019a20e41cc837d1fde00dc16d83bf0e5a0064032c671008f0e4ca52401980b204b40a280cf0191004e00583b5003100161cc8001001601f2000c001073205e41f083dc800300fc1cc80130946011c26084c707d2272c0028000808f002c4e840138096002c4e883dd130a0e6401f80370746441c4e681d90a9a4a5c41b884316961fc481994d3070602f400480130b260e14147930108c611cc4e44013932a042c4d4400b807e005c023807500160f741b189d9013a0314258833501ee0e144eb400b808e00fc03a807900162dc40328690801701d401f807b0186011c00b80130266027406284b100d632640058cd880f7004c511804700ea00fc03cc4ab009501d60238133007e19fc5b18065015205245bf84bd066a044c1c28b7c808f005c099804700ea2732023c047002e004c4c28075868a01d2023c1cb084201d4032803f0186011ca0880a310361ef4a699281002e276408189a6808f01d403281cb002e00fc5b88079008e0eb44d1407980ea01945b8833f075a2b6a03ac691026619fc009803f039601d48bb81b680eb072c00b881b0f4e01d41ee803f00d6461203ac013036d017e84b8142808f10841d381312836272201fc03f0732011c0bf915d00ca03145cb8005016d011e05b8047007e087c1cc81070009011e1cc8b8f16de00dc5418047011e041c0b4404782ca00fa002c391000900fe02383010732068c10280b7015e02d403a805f00c20d5c03c810701f600fc20281f3000a02642ba849d01220e4c05581290b8d017e1cc81a3040a2e948f780bb02ce02b402f403f873202ec083803e80eb02dc1cc8074808f0e6405b80e3016e01ec15c8115020a15dc02381a8835f00dc26241958572038e05d80d1832a360411b82451ada093c6e6407b8732068c0bf859d0b8614ac05b80b501a2013404082a700f6038a068c17f016e04747c18133022e1a442e4867f0c0a19c41b8407b81a201ec0e441ab8726006a0d4c39905de0e648f782f4834706c405b41698972012a0b2c38d0035005628480148243022c0b4871f0241038e12f80e302ca0b020d0c399006e134a044c6b10fd9011e1a58046807f00fc0444045808a0b1201cc6b100710676358836883371ac496c41978d620dba0c6c1c1011102a60548088813b027404441898d620d82011c6b100450606358819a82ff08fc0444149829202220bac231058905c62af8088817702ec044416b8d621972013c027011105a6162820b0111059e0e2808882cb0d2c0d9415ba8ca0b120acc1d7058901be03782c480cb0194044401380260222064c0c90111055681d82c482a705c416241518d6249120a6c689058905162d982c482873e04162401180220b120a0c6b10dd504f63589116824f1ac43734121a1ca0b1208fc6b11031045616294530111044e16291a50111044626b82c4821f469c044410ba7fa0222082d4410111040e044940b058903f635893a281ef0224a0782c481eb1ac49c140ef86660222075c6d9058903a685c82c481cf03dc16240e386963f2206ed07f0589) (ReplayFast.packedGroup 6 0x15c074808f0222036478a807d0435000e028874d057200b406980190bd2153c9398059106e000c352900d00be023a02cd04f005b1d34016804d0b3a027c00885c4809701443968599003a119c03c8807013100b6028802d003e0164049804a80b300b43a680510b3a019c048801f0b92004433f8023009e49e4233811711b61812016c1b7005a0194026c051001e1722016c02d00a2007c3a682b9006600fe01f804a8067014400f8097009500b62d5874d0b3a019c159802d00b21812016c05100d61674095814709f6165420491af02ae2a8c08b8bc11b6a01342df808100664584016406582e60472028cb6f00a20d14348405180a2272202cc01124f10146028801716d101462d8801304861a42027c59d016e013403e8051010100fe05b810900fa0344173400f801e004c121400f80e2003c03f88391fde00fa007c04f0026003c04a80dd01ae1cb42cc802329ba01fa007c04f001e006c0098023019a035c0b6817900de056c03e827f1e060c64730404f804601fc41c8fef00b20e3c19b8301036a1d0c1e0804f15350166003800f002603741238065067201641c7825480cb16641c78072801f003c06981b7004f001c05b400f801e06dc003806502da28cc1c7807a801f004c00d8599031e003c0038065005e015c1e6400f80361664011800f013a20e47f7803f02a6015c395858f0e821c1c013409d891a46741ee91690c0900fe02a803e813700cc016400f80fa003a014c609008200a202ec16f00b9009e32480268113023c025400181120002028c051000100e601c80008087010c0004099a382000204bc19d0001024e0cd80008123065c000400d801a0002047c18900010236078800081170ebc0004087877a0002042c16b0001020e276800080ff100c000407d82a2000203dc42d000101e63a7800080ef42cc0004075827a0002039c3290001019e093800080cb1d64000406390ca000202ec11f0001016e07e800080a7203c000404f81ea0002024cbfd0001011e816800080834afc000403fa42a000201ed1cd000100de8108000805f0abc00040258cda0002011c669000100862548000803f12ec000401b897e000200cc4c30001005604280008027078c000401180ba0002005c6cb000100160258001098600140a8800b0282171c007c3930369002e00080050996130c0038b6b00021324251811c800f00040a880d4800b000425184cb0992130c08e800501fe001c4e240058002130c26584c909460474346800516ca000c0058023077201cc00084c309961a3415784c9009207a4000868d00b62dac47185970e1a1d1456c400b80021324251811d000605b402d40078002130c26584c9094604741a2868c800b000425184cb09863e0c0c0868d01f201ca000c001001e1c1c002854f003210f400a859f000a00042a7803f0032510c42187a7001e0044040804d031e14147b083470016001c25a924f01e601840d5801f0482061402984d2800f002c00a8001007e13ec002854f0032510c42187a7107220242c980110036130402580f3002601ac03380630fde07642b6815d02be1b34003401b80221a42005c0110d2202f400280010a9e00fc00c944310761eb400a859f001602040268117068e003c7b08505031e20e42c9870700221304921804b003e004c095880d19c601840ec824100fe06349d040138026011a00cc0110b91004e0088005007e006c0088691000a164400090e310723fbc00787070022172480c802500250056389800f801e00160088004801f003c009c001028e0c02007c015038607540078399062e002c01f8011002605f4025836b076a0ae40088d811aae373c30c80e3056100560078001007e004c035800b002205f40a38015021a0dac99f801902e21872007c399000200fc009806b001600440be854f001e16dc42187a7028e043c01080ef021600bc262810d02e1008601f80bd01e5004e008803f0026006e26086908027004400d80950732004c045802107b64464000854f007e004400785b710861e9c00581930dc202f439987b301e601840c184d28043006c00980010a9e00fc008800f0b6e20dc5a5804b03b2008408781130316346433b4021807e012c0ec801b0026004401080bd02ee042c0d04021807e012c05681d3014e00dc01082c1007a02841b240218002012c0ec80130a9e004400785b7106e2d2c090804f024200440108040809f0044000803f02f634642f94037806e004465b8cbb067a32b465c85f70e7e192c12286728037004c02783db0b1e006c09082f3062e00042a78011028e4dd42d086e50879006e025804f00260f6c0458399062e019403a801b0522052c0184075817602b4160401b8022064404d801a80cb0564009404f8732004c2d680010a9e004400785b7106e2d2c005804b03b2011c89c80cb022601bc075816d015a198429982c10a4201da023c011036d004e01f80110016011c125926904d2004c0f38020808f002c00882b90119006600886d303ca0e64000854f001e16dc41b8b4b001606bc0bd9127032a0062010c24b24d2012c1348008802b00040a380e1007d00461a28001802200fc010801501fe131c00091430016012c072836a802b00543a6800b057200842a28011000200fc4eb83dd13921cb41c784c1066e0cd41ec89a7035a4cfc1b5824a8043)) (q (ReplayFast.packedGroup 5 0x2dc03e80250ce9001e0288003033e00942d3816106a6001c41580c1017e1ed496e8fed0fae04bc3c440078006169c0b094d306a642b2000c051001e000400c801f0039000602880030002008c1c781b48003000c1c78001002a000c00391ef0202017400640158006014400080270876001c34280290812005405b402980060004007810106ee00bc00e40278006001c01440018002003c0ee803f00060404017836c8003000c0038001012202da000c00300a200040038009001e0acc017802700761024018838504ba11da018c00300a2000400782b3000e0024013803b004600c4001800f0b3a001c0a6403b801e005c4e78003071e000c0078017005e001c2c682b5021a17b2013c003000e02cc007859d0b52154c5fb8125031e02c403a401580a2000c007859d005e16a4024885b1fde011c04080150aa601d200ac0510006001c017804910b63fbc023816d0075000600180070012016c0078685008219443038de1002a010c0138001056600ee0288003005e012442c803b170e1d5c51440278d5a02440138002802b01440018685001e001c0ee8173005e012400a816d10b63fbc023404380a2000c342805b001e008c204806300860004159802f0092216c404847a80870144001800f0076001c3568a2702da005c03b89cc807f0e3c001403b80a2000c01d804302ea003a01dc003001e034c017810106da0e140ba400f801e0142018c051022e020c0324003809a014400b83dd007600c402281730006035c01f816300d616ac392943f0b0216fc04d91af0c0a16242ce85c9004601d4621404580761674046403b806200741598f830b92181401d804e807f013400b83dd0676025201dc051002e0f7400f8023022e236c2b5811a8063012c01d8003007e035c2ce8017036e172433f83dd00b2014c02b85c30c0a041c2798045006202da029c05108ce16641ba80c300a6032c073405980a200ec00b83dd0cfe172401f81b70096000c06b859d0a4e154c022860506ea015e028804f003a045c043404b8076000c06b801707ae0c0201fc03b018e163c1ed80d30b3a019c0088091033100ee0288071003600b60448013007d000e2e4800300a2003c00b83dc800700b40018175000600b4069814700960194072806b1ed214bc0728f69027e150429f853502760194063803b0b3a034c2d7809b00ae16d427080db014a01f46aa82aa80af069c0d2831b0116320c0da835118e9012e01680d30e9a000c2ce80670122413c0a380570096168202bc33b0ced000e016904f00a2000c011874d057200b40a380570c620144011802d01a600642a7878e80af014406980190286) (q (ReplayFast.packedGroup 4 0x1ac001859d0b5202cc04680910012063c002801309e6154c93c8bf7087e10ac01c83c300050016001859d016e0234004801f002e00040108023001a35d2001c003000e02da001c0330003001400382b50002000c00740018002005c0054005800a004400a4005800e000400e801f000a05b200ac1990001001602a858c80030014000802c800f006c03e80070369000600a80190001000e1a48002804746bc02840218812014200fc02f0005006e012805080330084028401580360142000c00116f1004e0008b84801f0004541400b8002275a003c38d0005001600282ed02e6001c0098003005e3602003c00502e6040400380130015001e0288003000200140b982ed04ae0ad4017800700da2e3a003c001000a05cc003806100260fac541400b80a200946e64007800e001415082a500164cfc180400b806a3cba003c003000a0a840b2800f056a00040028173171e014400181e9000a0bb415082a50c5a00bc0b987dd00da164401e883d10ba00dc00a883910121194798802b07fe1614251800b001e092412b86f5010a350c5e78d6d0b96001c6ab826f01cd00560018051000200bc03680b3017208d4034400f801e001417682a102e6004c9d0400f80060144000800505da00bc0b980bd0fba2e3a006c2b5021900160018051000a) (ReplayFast.packedGroup 0 0x70006005c0058001016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28559 : (runProg 6 (evenMask 217) (s28559,get4 s28559 0) p28559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5248,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6482,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),Z7431,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,Z3885,Z176,Z176⟩,⟨(R u87 Z1188 87),Z5414,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1969 u6 6),(R Z6828 u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7611 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z386,(R (R Z4728 u60 60) u124 124),Z386,Z386⟩,⟨(R u26 Z1317 26),(R (R Z5747 u60 60) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2177,Z7200,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7813,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4927,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1520 26),(R (R Z5854 u60 60) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2323 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1068 u23 23),(R Z5288 u102 102),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1789 43),Z6734,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z7467 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4246 u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1214,(R (R Z5478 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2048,Z6879,Z2048,Z2048⟩,⟨(R u87 Z2822 87),Z7658,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4791 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1399,(R (R Z5771 u60 60) u124 124),Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z7263,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R Z7848 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,Z5984,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7371 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1106,(R (R Z5370 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1864,(R (R Z6774 u16 16) u80 80),Z1864,Z1864⟩,⟨(R Z2676 u124 124),Z7505,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z305,(R (R Z4504 u60 60) u124 124),Z305,Z305⟩,⟨(R u87 Z1234 87),(R (R Z5507 u60 60) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2064,Z7073,Z2064,Z2064⟩,⟨Z2853,(R Z7686 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z557 107),Z4842,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1421 28),(R Z5791 u102 102),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2240 107),(R (R Z7305 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z960,(R (R Z5026 u60 60) u124 124),Z960,Z960⟩,⟨Z1605,(R (R Z6266 u16 16) u80 80),Z1605,Z1605⟩,⟨Z2482,(R (R Z7388 u16 16) u80 80),Z2482,Z2482⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R u70 Z1140 70),(R Z5392 u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1888,Z6794,Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z7563 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,(R (R Z4612 u60 60) u124 124),Z344,Z344⟩,⟨Z1296,(R (R Z5695 u60 60) u124 124),Z1296,Z1296⟩,⟨(R Z2096 u102 102),(R (R Z7174 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2879,(R Z7781 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u45 Z634 45),Z4875,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,(R Z5819 u102 102),Z1494,Z1494⟩,⟨(R u45 Z2300 45),(R (R Z7325 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3242⟩,⟨⟨Z995,(R Z5200 u102 102),Z995,Z995⟩,⟨(R u28 Z1626 28),Z6316,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2515 113),Z7408,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5258,Z1027,Z1027⟩,⟨Z1742,Z6590,Z1742,Z1742⟩,⟨(R u113 Z2554 113),Z7440,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,(R (R Z4038 u60 60) u124 124),Z182,Z182⟩,⟨(R u87 Z1192 87),Z5443,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,Z6851,Z2018,Z2018⟩,⟨Z2793,Z7628,Z2793,Z2793⟩⟩,⟨⟨(R u70 Z395 70),Z4739,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5753 u102 102),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2202,(R Z7226 u64 64),Z2202,Z2202⟩,⟨(R u26 Z2953 26),(R Z7832 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4942,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1526 26),(R Z5862 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2327 109),(R (R Z7349 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5300 u60 60) u124 124),Z1077,Z1077⟩,⟨(R u107 Z1827 107),(R (R Z6748 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7474,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4306 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,(R (R (R Z5485 u60 60) u102 102) u124 124),Z1218,Z1218⟩,⟨Z2052,(R (R Z7054 u16 16) u80 80),Z2052,Z2052⟩,⟨(R u87 Z2831 87),Z7667,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z512,(R (R Z4796 u60 60) u124 124),Z512,Z512⟩,⟨Z1404,(R (R Z5776 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u107 Z2227 107),(R Z7292 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3047 u124 124)⟩,⟨⟨Z883,(R Z5000 u126 126),Z883,Z883⟩,⟨Z1579,Z6176,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7375 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1124 70),Z5375,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1875,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1875,Z1875⟩,⟨Z2681,(R Z7511 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4542 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1238,Z5662,Z1238,Z1238⟩,⟨Z2068,Z7098,Z2068,Z2068⟩,⟨(R Z2865 u64 64),Z7703,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4856 u60 60) u124 124),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1430 28),(R Z5795 u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2244 43),(R (R Z7311 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3183⟩,⟨⟨Z970,(R (R (R Z5033 u60 60) u102 102) u124 124),Z970,Z970⟩,⟨(R u87 Z1609 87),(R (R Z6276 u16 16) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2486 u80 80),(R (R Z7392 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3498⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R u87 Z1176 87),(R Z5396 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1898 45),Z6802,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2748,Z7573,Z2748,Z2748⟩⟩,⟨⟨Z353,(R (R (R Z4640 u60 60) u102 102) u124 124),Z353,Z353⟩,⟨(R Z1304 u90 90),(R (R Z5706 u60 60) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2100,(R (R Z7179 u16 16) u80 80),Z2100,Z2100⟩,⟨Z2883,(R Z7786 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4880 u60 60) u102 102) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1501,(R (R (R Z5829 u60 60) u102 102) u124 124),Z1501,Z1501⟩,⟨(R u45 Z2308 45),(R (R Z7329 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3258⟩,⟨⟨Z999,(R (R Z5205 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6346 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7414,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u92 92),(R Z5269 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1755,Z6610,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7455,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z4082,Z187,Z187⟩,⟨(R u87 Z1196 87),Z5455,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2023,(R Z6855 u64 64),Z2023,Z2023⟩,⟨(R Z2809 u23 23),Z7639,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1325 26),(R Z5761 u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2212 43),Z7235,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7837,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4948,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1534,(R (R Z5867 u60 60) u124 124),Z1534,Z1534⟩,⟨(R u45 Z2331 45),(R (R Z7363 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1093,Z1093⟩,⟨Z1849,(R (R Z6765 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2650 u60 60),(R Z7482 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u70 Z276 70),Z4328,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1223 u23 23),(R Z5492 u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2056,(R (R Z7059 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2840,Z7675,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z531 43),(R Z4805 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1410 u92 92),(R Z5781 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z7296 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z930 u90 90),(R Z5013 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1588,(R (R Z6236 u16 16) u80 80),Z1588,Z1588⟩,⟨Z2435,(R (R Z7379 u16 16) u80 80),Z2435,Z2435⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1129 70),(R (R Z5379 u60 60) u124 124),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1880,Z6784,Z1880,Z1880⟩,⟨(R u113 Z2708 113),Z7535,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4558 u102 102),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1244,(R (R Z5669 u60 60) u124 124),Z1244,Z1244⟩,⟨Z2082,Z7139,Z2082,Z2082⟩,⟨Z2869,(R Z7732 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4865 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1471,(R (R Z5804 u60 60) u124 124),Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R (R Z7315 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z981 87),(R (R Z5048 u60 60) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1613 87),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2507 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,⟨(R u87 Z1180 87),(R (R Z5400 u60 60) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1939 u102 102),Z6809,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2754,Z7579,Z2754,Z2754⟩⟩,⟨⟨Z372,(R Z4688 u126 126),Z372,Z372⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5716,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7184 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2888,Z7791,Z2888,Z2888⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4891 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R (R (R Z5836 u60 60) u102 102) u124 124),Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R (R Z7334 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263⟩,⟨⟨(R u28 Z1003 28),Z5211,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1666,Z6366,Z1666,Z1666⟩,⟨(R u49 Z2524 49),Z7421,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u92 92),(R Z5275 u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1779 u102 102),(R Z6698 u64 64),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2588 49),Z7459,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,(R (R Z4112 u60 60) u124 124),Z191,Z191⟩,⟨(R u87 Z1200 87),(R (R Z5461 u60 60) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,(R Z6873 u64 64),Z2043,Z2043⟩,⟨(R u87 Z2817 87),Z7654,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z463,(R (R Z4781 u60 60) u124 124),Z463,Z463⟩,⟨(R u28 Z1365 28),(R (R Z5766 u102 102) u126 126),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2217 43),Z7244,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7842 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z776,Z4954,Z776,Z776⟩,⟨(R u78 Z1553 78),(R (R Z5965 u16 16) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2337 45),(R (R Z7367 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,(R (R Z5360 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1858,(R (R Z6770 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2661,(R Z7488 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4358 u60 60) u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1230 87),(R (R Z5500 u60 60) u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2060,(R (R Z7065 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2846,(R Z7681 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),(R Z4811 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2236 107),(R (R Z7301 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z934 u90 90),(R (R Z5018 u60 60) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1601,(R (R Z6248 u16 16) u80 80),Z1601,Z1601⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7384 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,Z5385,Z1134,Z1134⟩,⟨Z1884,Z6789,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z7552,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4582 u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R Z5682 u102 102),Z1254,Z1254⟩,⟨Z2092,(R Z7162 u64 64),Z2092,Z2092⟩,⟨Z2875,Z7776,Z2875,Z2875⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4869,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1488,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1488,Z1488⟩,⟨(R u107 Z2273 107),(R (R Z7320 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3237⟩,⟨⟨(R u28 Z991 28),(R (R Z5055 u60 60) u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1617,Z6304,Z1617,Z1617⟩,⟨(R u113 Z2511 113),Z7403,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u87 Z1184 87),(R (R Z5409 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1965 u6 6),Z6820,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7600,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4702 u126 126),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u26 Z1313 26),(R (R Z5730 u102 102) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7190,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2892,Z7799,Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (R Z4901 u60 60) u124 124) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1516,(R Z5845 u126 126),Z1516,Z1516⟩,⟨(R u109 Z2317 109),(R (R Z7338 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3310⟩,⟨⟨(R u28 Z1007 28),(R (R Z5219 u60 60) u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R (R Z1676 u80 80) u92 92),Z6416,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),Z7426,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R (R Z5255 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6486,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),Z7432,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,Z3886,Z177,Z177⟩,⟨(R u87 Z1189 87),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,Z6835,Z1996,Z1996⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7622 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z389,(R Z4730 u126 126),Z389,Z389⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5748 u126 126),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2178,(R Z7201 u64 64),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7814 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨Z1521,(R (R Z5857 u60 60) u124 124),Z1521,Z1521⟩,⟨(R u109 Z2324 109),(R (R Z7344 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z5289 u60 60) u102 102) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1815 107),Z6736,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z7468,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4270,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1215,(R Z5481 u102 102),Z1215,Z1215⟩,⟨Z2049,(R Z6880 u64 64),Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R Z7659 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z498 78),Z4792,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1400,(R Z5772 u126 126),Z1400,Z1400⟩,⟨(R u43 Z2224 43),(R Z7264 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),(R Z7850 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4994 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,Z6012,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7372 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5372,Z1108,Z1108⟩,⟨Z1870,(R (R Z6775 u16 16) u80 80),Z1870,Z1870⟩,⟨(R Z2678 u124 124),Z7506,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z309,(R Z4506 u126 126),Z309,Z309⟩,⟨(R u87 Z1235 87),(R Z5508 u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2065,Z7078,Z2065,Z2065⟩,⟨Z2856,(R Z7687 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4846 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5792 u102 102),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2241 107),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u87 Z967 87),(R Z5029 u102 102),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1606 87),(R (R Z6270 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2483 u80 80),(R (R Z7389 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3491⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,⟨(R u70 Z1141 70),(R Z5393 u102 102),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1889,Z6797,Z1889,Z1889⟩,⟨Z2731,Z7567,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z345 87),(R Z4624 u102 102),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1299,(R (R Z5699 u60 60) u124 124),Z1299,Z1299⟩,⟨(R Z2097 u102 102),(R (R Z7175 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2880,Z7782,Z2880,Z2880⟩⟩,⟨⟨(R u45 Z638 45),(R Z4876 u102 102),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1496,(R (R (R Z5820 u60 60) u102 102) u124 124),Z1496,Z1496⟩,⟨(R u45 Z2301 45),(R (R Z7326 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3244⟩,⟨⟨Z996,Z5201,Z996,Z996⟩,⟨Z1627,Z6332,Z1627,Z1627⟩,⟨(R u113 Z2516 113),(R Z7410 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,(R Z5260 u102 102),Z1028,Z1028⟩,⟨Z1743,Z6594,Z1743,Z1743⟩,⟨(R u113 Z2555 113),Z7442,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,(R (R Z4040 u60 60) u124 124),Z184,Z184⟩,⟨(R u87 Z1193 87),Z5447,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,Z6852,Z2020,Z2020⟩,⟨Z2795,(R Z7629 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z398,Z4740,Z398,Z398⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5754,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2203,Z7227,Z2203,Z2203⟩,⟨(R u26 Z2964 26),Z7833,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4944 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1528,(R (R Z5863 u60 60) u124 124),Z1528,Z1528⟩,⟨(R u109 Z2328 109),(R (R Z7351 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),(R (R Z5304 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1828 107),Z6755,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7478 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z4310,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,(R Z5487 u102 102),Z1219,Z1219⟩,⟨Z2053,(R (R Z7055 u16 16) u80 80),Z2053,Z2053⟩,⟨(R u87 Z2832 87),Z7668,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4798,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1407 u92 92),(R Z5777 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z7293 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3105⟩,⟨⟨(R u26 Z894 26),(R (R Z5009 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1582,Z6186,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1126,Z5376,Z1126,Z1126⟩,⟨Z1876,Z6779,Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z7532,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R (R Z4544 u60 60) u124 124),Z328,Z328⟩,⟨Z1240,(R Z5664 u102 102),Z1240,Z1240⟩,⟨Z2069,Z7103,Z2069,Z2069⟩,⟨(R Z2866 u64 64),(R Z7704 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4857 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z5798,Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R (R Z7312 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3184 u64 64)⟩,⟨⟨Z971,(R (R Z5034 u102 102) u126 126),Z971,Z971⟩,⟨Z1610,(R (R Z6278 u16 16) u80 80),Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R (R Z7393 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3500⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,⟨(R u87 Z1177 87),Z5397,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z1899 45),Z6803,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2749,Z7574,Z2749,Z2749⟩⟩,⟨⟨Z359,(R (R Z4664 u60 60) u124 124),Z359,Z359⟩,⟨(R Z1305 u90 90),Z5711,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2101 u102 102),(R (R Z7181 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2884,Z7787,Z2884,Z2884⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4884,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(R (R Z5830 u102 102) u126 126),Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R (R Z7330 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3260⟩,⟨⟨(R u28 Z1000 28),(R Z5206 u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1653,(R Z6348 u64 64),Z1653,Z1653⟩,⟨(R u113 Z2520 113),Z7417,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u92 92),Z5271,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1771,Z6614,Z1771,Z1771⟩,⟨Z2574,Z7456,Z2574,Z2574⟩⟩,⟨⟨Z188,(R (R Z4109 u60 60) u124 124),Z188,Z188⟩,⟨(R u87 Z1197 87),(R Z5456 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2025,Z6858,Z2025,Z2025⟩,⟨(R Z2810 u23 23),(R Z7642 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1326 26),(R Z5763 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2213 43),Z7236,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7838,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4949 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u26 Z1537 26),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2332 45),(R (R Z7364 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3739,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1095,(R (R Z5311 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1850,(R (R Z6766 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2651,Z7484,Z2651,Z2651⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4340 u102 102),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1226 u23 23),Z5493,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2057,(R (R Z7060 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2841,(R Z7677 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z542 107),Z4806,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1411 u92 92),(R (R Z5783 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),(R (R Z7298 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z931 u90 90),Z5014,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,(R (R Z6242 u16 16) u80 80),Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R (R Z7381 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1131 70),(R Z5380 u126 126),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1881,Z6785,Z1881,Z1881⟩,⟨(R u113 Z2712 113),(R Z7538 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4561,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1246,(R Z5670 u126 126),Z1246,Z1246⟩,⟨Z2083,Z7141,Z2083,Z2083⟩,⟨Z2870,Z7772,Z2870,Z2870⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4866 u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1475,Z5807,Z1475,Z1475⟩,⟨(R u107 Z2269 107),(R (R Z7316 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z986,(R (R Z5051 u60 60) u124 124),Z986,Z986⟩,⟨Z1614,Z6296,Z1614,Z1614⟩,⟨(R u113 Z2508 113),Z7398,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,⟨(R u87 Z1181 87),(R Z5401 u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1949,Z6813,Z1949,Z1949⟩,⟨Z2756,Z7584,Z2756,Z2756⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4690,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R Z5722 u60 60) u124 124),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7186 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R Z7793 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u109 Z663 109),Z4894,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,(R (R Z5840 u60 60) u124 124),Z1513,Z1513⟩,⟨(R u109 Z2314 109),(R (R Z7335 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3298⟩,⟨⟨(R u28 Z1004 28),(R Z5214 u102 102),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R (R Z1672 u80 80) u92 92),Z6384,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R Z7422 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5276,Z1042,Z1042⟩,⟨(R Z1780 u102 102),(R Z6700 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2602 113),(R Z7460 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z192,(R Z4114 u126 126),Z192,Z192⟩,⟨Z1201,Z5463,Z1201,Z1201⟩,⟨Z2044,Z6874,Z2044,Z2044⟩,⟨Z2818,Z7655,Z2818,Z2818⟩⟩,⟨⟨(R u26 Z475 26),(R Z4782 u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1371,(R Z5767 u102 102),Z1371,Z1371⟩,⟨(R u43 Z2218 43),Z7246,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2999,Z7843,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4955,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1559 78),Z5972,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2356 109),(R (R Z7368 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3760,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1100,Z5362,Z1100,Z1100⟩,⟨Z1859,(R (R Z6771 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2667,Z7496,Z2667,Z2667⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4360 u60 60) u124 124),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1231 87),(R (R Z5503 u60 60) u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2061,(R (R Z7066 u16 16) u80 80),Z2061,Z2061⟩,⟨Z2847,Z7682,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),Z4812,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R Z5787 u60 60) u124 124),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2237 107),(R (R Z7302 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z957 u23 23),(R Z5019 u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1602,(R (R Z6257 u16 16) u80 80),Z1602,Z1602⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7385 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1135 70),(R (R Z5387 u60 60) u124 124),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1885,Z6790,Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R Z7556 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,(R Z4592 u102 102),Z341,Z341⟩,⟨(R u26 Z1255 26),(R (R (R Z5684 u60 60) u102 102) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2093,(R Z7166 u64 64),Z2093,Z2093⟩,⟨Z2876,Z7777,Z2876,Z2876⟩⟩,⟨⟨Z618,Z4871,Z618,Z618⟩,⟨Z1489,(R (R Z5815 u60 60) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2275 107),(R (R Z7321 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3238⟩,⟨⟨Z992,Z5197,Z992,Z992⟩,⟨(R u87 Z1618 87),Z6306,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2512 113),Z7405,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3525⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R u87 Z1185 87),(R Z5410 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1966 u6 6),Z6822,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2782 u126 126),Z7601,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4710 u60 60) u124 124),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1314 26),(R (R Z5735 u60 60) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2155,Z7191,Z2155,Z2155⟩,⟨(R u113 Z2921 113),Z7804,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4902 u60 60) u124 124),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1517,(R (R Z5847 u60 60) u124 124),Z1517,Z1517⟩,⟨(R u109 Z2320 109),(R (R Z7339 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1008,(R Z5220 u126 126),Z1008,Z1008⟩,⟨(R (R Z1677 u80 80) u92 92),Z6458,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),Z7428,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R Z5256 u126 126),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6492 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7433 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,(R (R Z3962 u60 60) u124 124),Z178,Z178⟩,⟨(R u87 Z1190 87),(R (R Z5416 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,Z6849,Z2006,Z2006⟩,⟨Z2787,Z7623,Z2787,Z2787⟩⟩,⟨⟨(R u70 Z391 70),(R Z4732 u126 126),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2197,Z7215,Z2197,Z2197⟩,⟨Z2942,Z7819,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4934 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1523,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R (R Z7345 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1071 87),(R (R Z5290 u102 102) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1818 107),Z6739,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7469,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4274,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1216,(R Z5483 u102 102),Z1216,Z1216⟩,⟨Z2050,(R Z6883 u64 64),Z2050,Z2050⟩,⟨(R u87 Z2828 87),Z7663,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4794,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1401,Z5773,Z1401,Z1401⟩,⟨(R u43 Z2225 43),(R Z7271 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),(R Z7851 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4995,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,(R Z6028 u64 64),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7373 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5373,Z1110,Z1110⟩,⟨Z1873,(R (R Z6776 u16 16) u80 80),Z1873,Z1873⟩,⟨(R Z2679 u124 124),Z7507,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z315,(R Z4524 u102 102),Z315,Z315⟩,⟨(R u87 Z1236 87),Z5653,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2066,(R Z7081 u64 64),Z2066,Z2066⟩,⟨Z2859,Z7697,Z2859,Z2859⟩⟩,⟨⟨Z559,(R Z4847 u126 126),Z559,Z559⟩,⟨(R u28 (R u26 Z1425 26) 28),(R (R (R Z5793 u60 60) u102 102) u124 124),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨Z2242,(R (R Z7308 u16 16) u80 80),Z2242,Z2242⟩,(R Z3181 u64 64)⟩,⟨⟨(R u87 Z968 87),(R Z5031 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1607 87),(R (R Z6272 u16 16) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2484 u80 80),(R (R Z7390 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3495⟩⟩,⟨⟨⟨Z148,Z3861,Z148,Z148⟩,⟨Z1143,(R (R (R Z5394 u60 60) u102 102) u124 124),Z1143,Z1143⟩,⟨Z1890,Z6798,Z1890,Z1890⟩,⟨Z2734,Z7569,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z346 87),(R Z4630 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1301 u90 90),(R (R Z5702 u60 60) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2098 u102 102),(R (R Z7176 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2881,Z7783,Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4878 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1497,(R (R (R Z5825 u60 60) u102 102) u124 124),Z1497,Z1497⟩,⟨(R u45 Z2306 45),(R (R Z7327 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3246⟩,⟨⟨(R u28 Z997 28),Z5203,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u28 Z1630 28),Z6342,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2517 113),Z7411,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z5265 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1744,(R Z6598 u64 64),Z1744,Z1744⟩,⟨(R u113 Z2556 113),(R Z7443 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z4062,Z185,Z185⟩,⟨(R u87 Z1194 87),Z5450,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,Z6853,Z2021,Z2021⟩,⟨Z2801,Z7634,Z2801,Z2801⟩⟩,⟨⟨(R Z404 u80 80),Z4741,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5758 u60 60) u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2204,Z7233,Z2204,Z2204⟩,⟨(R u26 Z2965 26),Z7834,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z750,Z4945,Z750,Z750⟩,⟨(R u26 Z1530 26),(R Z5864 u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2329,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1083 87),(R (R Z5307 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,Z6760,Z1833,Z1833⟩,⟨Z2628,Z7479,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z4322,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1220,Z5490,Z1220,Z1220⟩,⟨Z2054,(R (R Z7056 u16 16) u80 80),Z2054,Z2054⟩,⟨(R u87 Z2833 87),Z7673,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4801,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1408 u92 92),Z5778,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2229 107),(R (R Z7294 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z906,(R Z5010 u126 126),Z906,Z906⟩,⟨Z1584,Z6228,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7377 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1127 70),Z5377,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1878,Z6780,Z1878,Z1878⟩,⟨(R u49 Z2688 49),Z7533,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4546 u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1241,Z5665,Z1241,Z1241⟩,⟨Z2080,(R Z7106 u64 64),Z2080,Z2080⟩,⟨Z2867,Z7708,Z2867,Z2867⟩⟩,⟨⟨Z593,Z4859,Z593,Z593⟩,⟨Z1467,(R (R Z5799 u60 60) u124 124),Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R (R Z7313 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3211⟩,⟨⟨(R u87 Z979 87),(R (R Z5039 u60 60) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1611,(R (R Z6280 u16 16) u80 80),Z1611,Z1611⟩,⟨(R u49 Z2505 49),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨(R u87 Z1178 87),Z5398,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1930 109),(R Z6805 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z7576,Z2750,Z2750⟩⟩,⟨⟨Z360,(R (R Z4682 u60 60) u124 124),Z360,Z360⟩,⟨Z1306,(R (R Z5714 u60 60) u124 124),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7182 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,Z7788,Z2885,Z2885⟩⟩,⟨⟨(R u109 Z657 109),Z4885,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,(R (R (R Z5832 u60 60) u102 102) u124 124),Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3261⟩,⟨⟨Z1001,Z5207,Z1001,Z1001⟩,⟨Z1655,Z6354,Z1655,Z1655⟩,⟨(R u113 Z2521 113),Z7418,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5273,Z1038,Z1038⟩,⟨Z1772,Z6618,Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z7457,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R (R Z4110 u60 60) u124 124),Z189,Z189⟩,⟨(R u87 Z1198 87),Z5457,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2026,(R Z6862 u64 64),Z2026,Z2026⟩,⟨Z2815,Z7652,Z2815,Z2815⟩⟩,⟨⟨Z455,Z4773,Z455,Z455⟩,⟨(R u26 Z1327 26),(R Z5764 u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2214 43),(R Z7237 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7839 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4950 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1547,(R (R Z5870 u60 60) u124 124),Z1547,Z1547⟩,⟨(R u45 Z2334 45),(R (R Z7365 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R (R Z5324 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1853,(R (R Z6767 u16 16) u80 80),Z1853,Z1853⟩,⟨(R Z2652 u60 60),(R Z7485 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4354,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1228 87),(R (R Z5496 u60 60) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2058,(R (R Z7062 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2843,Z7678,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z545 107),Z4809,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,(R Z5784 u126 126),Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R (R Z7299 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z932,Z5015,Z932,Z932⟩,⟨Z1599,(R (R Z6244 u16 16) u80 80),Z1599,Z1599⟩,⟨(R Z2457 u16 16),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,Z5381,Z1132,Z1132⟩,⟨Z1882,Z6786,Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z7541,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,(R (R Z4578 u60 60) u124 124),Z335,Z335⟩,⟨Z1247,Z5671,Z1247,Z1247⟩,⟨Z2084,(R Z7144 u64 64),Z2084,Z2084⟩,⟨Z2871,Z7774,Z2871,Z2871⟩⟩,⟨⟨(R Z615 u92 92),Z4867,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1477,(R (R Z5808 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R (R Z7318 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z989,(R Z5052 u126 126),Z989,Z989⟩,⟨(R u87 Z1615 87),Z6300,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2509 113),Z7399,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩⟩,⟨⟨⟨Z164,Z3879,Z164,Z164⟩,⟨(R u87 Z1182 87),Z5403,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1955,Z6814,Z1955,Z1955⟩,⟨Z2764,(R Z7587 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4698 u60 60) u124 124),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5728 u102 102),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2890,(R Z7795 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4895 u60 60) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1514,Z5843,Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R (R Z7336 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3299⟩,⟨⟨Z1005,Z5215,Z1005,Z1005⟩,⟨(R Z1673 u92 92),(R Z6400 u64 64),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2526 49),Z7423,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1064 u23 23),(R (R Z5282 u60 60) u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1782 u102 102),(R (R Z6732 u16 16) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2603 113),Z7463,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z193,Z4118,Z193,Z193⟩,⟨Z1212,(R (R Z5470 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2046,Z6875,Z2046,Z2046⟩,⟨(R u87 Z2820 87),Z7656,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z486 78),Z4789,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1397,Z5768,Z1397,Z1397⟩,⟨(R u43 Z2221 43),(R Z7247 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R Z7845 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4959,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5976,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3761,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1102,Z5363,Z1102,Z1102⟩,⟨Z1862,(R (R Z6772 u16 16) u80 80),Z1862,Z1862⟩,⟨Z2673,(R Z7500 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨(R u87 Z1232 87),(R Z5504 u126 126),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2062,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2062,Z2062⟩,⟨Z2850,Z7683,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),Z4838,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1418 28),(R Z5788 u126 126),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2238 107),(R (R Z7303 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z958 u23 23),Z5020,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1603 87),(R (R Z6258 u16 16) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2475,(R (R Z7386 u16 16) u80 80),Z2475,Z2475⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1137 70),Z5389,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1886,(R Z6792 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2720 113),Z7557,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4596,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1292,(R (R Z5685 u102 102) u126 126),Z1292,Z1292⟩,⟨Z2094,(R Z7169 u64 64),Z2094,Z2094⟩,⟨Z2877,Z7778,Z2877,Z2877⟩⟩,⟨⟨(R u45 Z631 45),Z4872,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1490,(R Z5816 u126 126),Z1490,Z1490⟩,⟨(R u107 Z2277 107),(R (R Z7323 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3239⟩,⟨⟨Z993,Z5198,Z993,Z993⟩,⟨Z1621,Z6308,Z1621,Z1621⟩,⟨(R u113 Z2513 113),Z7406,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,⟨(R u87 Z1186 87),(R (R Z5412 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1967 u6 6),Z6824,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2783 u102 102),(R Z7604 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z4712 u60 60) u124 124),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u26 Z1315 26),(R (R Z5740 u60 60) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2175,Z7193,Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R Z7807 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4921,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1518,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2321 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u28 Z1009 28),Z5221,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1678,Z6460,Z1678,Z1678⟩,⟨(R u49 Z2532 49),Z7429,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z5257,Z1025,Z1025⟩,⟨Z1731,Z6582,Z1731,Z1731⟩,⟨(R u113 Z2553 113),Z7435,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,(R Z4020 u102 102),Z181,Z181⟩,⟨(R u87 Z1191 87),(R Z5417 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2017,Z6850,Z2017,Z2017⟩,⟨Z2790,(R Z7626 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u70 Z392 70),Z4734,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R (R Z5751 u60 60) u124 124),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2201,Z7223,Z2201,Z2201⟩,⟨Z2946,(R Z7829 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R Z4935 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1524 26),(R (R Z5861 u60 60) u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2326 109),(R (R Z7347 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1072 87),(R (R Z5295 u60 60) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1819 107),Z6743,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7473 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4304 u60 60) u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1217,(R Z5484 u102 102),Z1217,Z1217⟩,⟨Z2051,(R (R Z7053 u16 16) u80 80),Z2051,Z2051⟩,⟨(R u87 Z2829 87),Z7665,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4795,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1403,Z5775,Z1403,Z1403⟩,⟨(R u107 Z2226 107),(R Z7282 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4999 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,Z6174,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7374 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z1113,(R Z5374 u102 102),Z1113,Z1113⟩,⟨Z1874,(R (R Z6777 u16 16) u80 80),Z1874,Z1874⟩,⟨(R Z2680 u124 124),Z7508,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z318,Z4532,Z318,Z318⟩,⟨(R u87 Z1237 87),(R (R Z5660 u60 60) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2067,Z7086,Z2067,Z2067⟩,⟨(R Z2864 u64 64),Z7701,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z565,Z4849,Z565,Z565⟩,⟨(R u28 (R u26 Z1427 26) 28),(R (R Z5794 u102 102) u126 126),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2243 43),(R (R Z7309 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u87 Z969 87),(R Z5032 u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1608,(R (R Z6274 u16 16) u80 80),Z1608,Z1608⟩,⟨(R Z2485 u80 80),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3496⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨(R u87 Z1175 87),(R (R Z5395 u102 102) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1892 45),Z6801,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2746,Z7572,Z2746,Z2746⟩⟩,⟨⟨Z348,(R Z4636 u102 102),Z348,Z348⟩,⟨(R Z1302 u90 90),(R (R (R Z5705 u60 60) u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2099 u102 102),(R (R Z7177 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2882,Z7784,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4879 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1499,(R Z5828 u102 102),Z1499,Z1499⟩,⟨(R u45 Z2307 45),(R (R Z7328 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3248⟩,⟨⟨(R u28 Z998 28),Z5204,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u28 Z1636 28),Z6344,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2518 113),Z7412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z5267,Z1034,Z1034⟩,⟨Z1754,(R Z6600 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7453,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z4064,Z186,Z186⟩,⟨(R u87 Z1195 87),(R (R Z5451 u60 60) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2022,Z6854,Z2022,Z2022⟩,⟨Z2804,Z7635,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4748 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1324 26),(R Z5759 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2206,Z7234,Z2206,Z2206⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7836 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z764,Z4947,Z764,Z764⟩,⟨(R u26 Z1532 26),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2330 45),(R (R Z7362 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1084 87),(R Z5308 u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1837,(R (R Z6764 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2647,Z7480,Z2647,Z2647⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4326,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1221,(R (R Z5491 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2055,(R (R Z7057 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2834,Z7674,Z2834,Z2834⟩⟩,⟨⟨(R u43 Z525 43),Z4802,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1409 u92 92),(R (R Z5780 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z7295 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z922,Z5012,Z922,Z922⟩,⟨Z1585,(R (R Z6234 u16 16) u80 80),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7378 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5378,Z1128,Z1128⟩,⟨Z1879,Z6781,Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7534,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,(R Z4548 u126 126),Z331,Z331⟩,⟨Z1242,Z5667,Z1242,Z1242⟩,⟨Z2081,Z7109,Z2081,Z2081⟩,⟨Z2868,(R Z7711 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4864,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1468,Z5801,Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R (R Z7314 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3229⟩,⟨⟨(R u87 Z980 87),(R (R Z5044 u60 60) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1612 87),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2506 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u87 Z1179 87),Z5399,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1931 109),Z6806,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2751,(R Z7577 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z363,(R (R Z4684 u60 60) u124 124),Z363,Z363⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5715 u126 126),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7183 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2886,(R Z7790 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4886 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,(R (R (R (R Z5835 u60 60) u102 102) u124 124) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R (R Z7332 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3262⟩,⟨⟨Z1002,Z5210,Z1002,Z1002⟩,⟨Z1660,Z6356,Z1660,Z1660⟩,⟨(R u49 Z2523 49),Z7419,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u92 92),(R (R Z5274 u60 60) u124 124),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1778 u102 102),Z6629,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),Z7458,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,(R (R Z4111 u60 60) u124 124),Z190,Z190⟩,⟨(R u87 Z1199 87),Z5460,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2032,Z6863,Z2032,Z2032⟩,⟨Z2816,Z7653,Z2816,Z2816⟩⟩,⟨⟨Z459,Z4774,Z459,Z459⟩,⟨Z1360,(R (R (R Z5765 u60 60) u102 102) u124 124),Z1360,Z1360⟩,⟨(R u43 Z2216 43),Z7239,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7841 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4951,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u78 Z1548 78),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2335 45),(R (R Z7366 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,Z5353,Z1097,Z1097⟩,⟨Z1856,(R (R Z6768 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2660,(R Z7487 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4356,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1229 87),Z5499,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2059,(R (R Z7064 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2844,Z7679,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4810 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5785,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2235 107),(R (R Z7300 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z933 u90 90),Z5016,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1600 87),(R (R Z6246 u16 16) u80 80),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7383 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1133 70),(R Z5382 u102 102),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1883,Z6788,Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R Z7545 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4580 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1253,(R (R Z5677 u60 60) u124 124),Z1253,Z1253⟩,⟨Z2085,(R Z7151 u64 64),Z2085,Z2085⟩,⟨Z2874,(R Z7775 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4868 u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1487,(R (R Z5811 u60 60) u124 124),Z1487,Z1487⟩,⟨(R u107 Z2272 107),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z990,(R (R (R Z5054 u60 60) u124 124) u126 126),Z990,Z990⟩,⟨(R u87 Z1616 87),Z6302,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2510 113),Z7402,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩⟩,⟨⟨⟨Z165,Z3880,Z165,Z165⟩,⟨(R u87 Z1183 87),(R (R Z5405 u60 60) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1964,(R Z6817 u64 64),Z1964,Z1964⟩,⟨Z2773,Z7599,Z2773,Z2773⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4700 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1312 26),(R (R (R Z5729 u60 60) u102 102) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7189,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2891,(R Z7796 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4898 u60 60) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1515,(R (R Z5844 u60 60) u124 124),Z1515,Z1515⟩,⟨(R u109 Z2316 109),(R (R Z7337 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3300⟩,⟨⟨(R u28 Z1006 28),Z5218,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6404,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2527 49),Z7425,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1065 u23 23),Z5284,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1784,Z6733,Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z7464,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4244 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1213,Z5477,Z1213,Z1213⟩,⟨Z2047,(R Z6877 u64 64),Z2047,Z2047⟩,⟨Z2821,Z7657,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z492 78),Z4790,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1398,Z5769,Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z7257,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R Z7847 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4963 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z5982,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7370 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3762,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1104,Z5369,Z1104,Z1104⟩,⟨Z1863,(R (R Z6773 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2675 u124 124),Z7503,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z302,(R (R Z4502 u60 60) u124 124),Z302,Z302⟩,⟨(R u87 Z1233 87),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2063,Z7069,Z2063,Z2063⟩,⟨Z2852,(R Z7684 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z556 107),Z4839,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1419 28),(R Z5789 u102 102),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2239 107),(R (R Z7304 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3176⟩,⟨⟨(R Z959 u23 23),(R Z5021 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1604,(R (R Z6260 u16 16) u80 80),Z1604,Z1604⟩,⟨Z2478,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2478,Z2478⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨(R u70 Z1138 70),(R Z5390 u102 102),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1887,Z6793,Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7558,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4610 u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1293,(R (R Z5690 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2095,(R (R Z7173 u16 16) u80 80),Z2095,Z2095⟩,⟨Z2878,Z7779,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4873 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1493,(R Z5818 u102 102),Z1493,Z1493⟩,⟨(R u45 Z2299 45),(R (R Z7324 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3241⟩,⟨⟨(R u28 Z994 28),Z5199,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1625,Z6314,Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z7407,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3546⟩⟩,⟨⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u87 Z1187 87),(R Z5413 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1968 u6 6),Z6825,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7608,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z383 70),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u26 Z1316 26),(R (R Z5744 u60 60) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2176,Z7198,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7808,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4922,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1519,(R (R Z5851 u60 60) u124 124),Z1519,Z1519⟩,⟨(R u109 Z2322 109),(R (R Z7341 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z1016,Z5247,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6466,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z7430,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28559 ok28559)
