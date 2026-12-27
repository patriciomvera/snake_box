import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s35804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 15637815433) (lf 7379562420672666271798) (lf 15637815433) (lf 15637815433)) (node (lf 1062970472097464516) (lf 1044951123838697520) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485263) (lf 10737926204) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13490135177) (lf 900822190994817082) (lf 13490135177) (lf 13490135177)) (node (lf 11289920815357227327522) (lf 1116994970223116346) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1827033) (lf 666607515668217864) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 792726997066711082) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876933) (lf 1144030864524427348) (lf 10268876933) (lf 10268876933)) (node (lf 1581241) (lf 9150666036628746534988) (lf 1581241) (lf 1581241)) (node (lf 1827023) (lf 8707601870102859120652) (lf 1827023) (lf 1827023)) (node (lf 141303956250817) (lf 1071957873766400056) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 120956615032972) (lf 9150539907251877609496) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412161093) (lf 1062965520469164052) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 78069486813198) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 918841536568459288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042155) (lf 918834385984782390) (lf 4094042155) (lf 4094042155)) (node (lf 6510207053) (lf 950367285863284792) (lf 6510207053) (lf 6510207053)) (node (lf 62129722695729) (lf 6272640672762163413028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 106507) (lf 927848738507571264) (lf 106507) (lf 106507)) (node (lf 12013838485) (lf 9150503900445091135552) (lf 12013838485) (lf 12013838485)) (node (lf 5973385289) (lf 747672308961034248) (lf 5973385289) (lf 5973385289)) (node (lf 141303956300021) (lf 1071950177185005610) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10671546515) (lf 7379409281792660979736) (lf 10671546515) (lf 10671546515)) (node (lf 94905178115550791936065562) (lf 9372026969911710318676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892515) (lf 9002776796880513089548) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 140753058463804) (lf 3211529) (lf 3211529))) (node (node (lf 10805829785) (lf 9371765731446508404766) (lf 10805829785) (lf 10805829785)) (node (lf 8412670172895966150788) (lf 129757338665068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803273) (lf 8707628896098669903892) (lf 136905372803273) (lf 136905372803273)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 900809546275553310) (lf 10000375941) (lf 10000375941)) (node (lf 7315365925) (lf 9150666024534118629430) (lf 7315365925) (lf 7315365925)) (node (lf 925769) (lf 130856044576828) (lf 925769) (lf 925769)) (node (lf 1153054011731837104) (lf 8707655926492527198244) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927828394254614662) (lf 954873083104755784) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772698647) (lf 9372062987713613070400) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 882780298319200264) (lf 1007709) (lf 1007709)) (node (lf 1007675) (lf 828759092486406192) (lf 1007675) (lf 1007675))) (node (node (lf 101715631349897) (lf 7379535382582227583000) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211743) (lf 140751649439752) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852564517) (lf 9002839847275296391180) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 1153052362060709992) (lf 3440927) (lf 3440927))) (node (node (lf 1876133) (lf 9371810767442782191646) (lf 1876133) (lf 1876133)) (node (lf 57729259970569) (lf 950352991003951142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 792724804620124198) (lf 16040943787) (lf 16040943787)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 878307492667850806) (lf 13355786375) (lf 13355786375)) (node (lf 96768433111182) (lf 9371846811632964010042) (lf 96768433111182) (lf 96768433111182)) (node (lf 134704470204565) (lf 1099008065611399276) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 1153051257985663012) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 1080976071694614604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1117002666804510792) (lf 66524279136281) (lf 66524279136281)) (node (lf 1663131) (lf 6272559594774731063308) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 8707746005082144538672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 900803494800850968) (lf 10671579283) (lf 10671579283)) (node (lf 1441187618913452080) (lf 1062965519932293132) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274535) (lf 1153055654421626892) (lf 7047274535) (lf 7047274535)) (lf 3391789)) (node (node (lf 12416508069) (lf 9150539910550412492830) (lf 12416508069) (lf 12416508069)) (node (lf 15772278987) (lf 1044951123436044330) (lf 15772278987) (lf 15772278987)) (node (lf 131957302051020) (lf 96767761154096) (lf 131957302051020) (lf 131957302051020)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1044931881714614408) (lf 864791190456238134) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8707854107422429315212) (lf 1071972721602969648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 130852622024764) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885804043) (lf 954870335869190202) (lf 2885804043) (lf 2885804043)) (node (lf 12282388627) (lf 9372062984415078187066) (lf 12282388627) (lf 12282388627)) (node (lf 1728711) (lf 87970057519112) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 8781442906086034505770) (lf 17114783927) (lf 17114783927))) (node (node (lf 1745045) (lf 131954482479200) (lf 1745045) (lf 1745045)) (node (lf 2039993) (lf 8855392031758801862734) (lf 2039993) (lf 2039993)) (node (lf 843877) (lf 6494001588452941152268) (lf 843877) (lf 843877)) (node (lf 141304291786944) (lf 1153055657374416952) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 34636696838159) (lf 1143997876692320280) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115943859833552900) (lf 122606687879206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 1071934784022216718) (lf 136905372803303) (lf 136905372803303)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 89620398997528) (lf 2483101701) (lf 2483101701)) (node (lf 2885984269) (lf 7822347328837284118582) (lf 2885984269) (lf 2885984269)) (node (lf 7583948873) (lf 140751649833016) (lf 7583948873) (lf 7583948873)) (node (lf 141303419363565) (lf 6789167521225479897124) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112159649513604) (lf 105564055797824) (lf 112159649513604) (lf 112159649513604)) (node (lf 16443187365) (lf 8855365002464456196160) (lf 16443187365) (lf 16443187365)) (node (lf 8120967257) (lf 8560054936911655288840) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283609) (lf 140748897370154) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 9150296712871999160344) (lf 12282159239) (lf 12282159239)) (node (lf 137451504287914) (lf 9372063014101892137072) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990851) (lf 792710504258076684) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 1099009158747635772) (lf 3178773) (lf 3178773))) (node (node (lf 105563922088088) (lf 7822257243650597011486) (lf 105563922088088) (lf 105563922088088)) (node (lf 13893181639) (lf 17181696160) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579048063176) (lf 1062930883168141332) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 86867861331998) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865974057385996) (lf 7527136375461634375738) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1745107) (lf 17181597756) (lf 1745107) (lf 1745107)) (node (lf 111830139851395719213236274) (lf 828752495416639524) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3288457225) (lf 109957605818435) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407757334) (lf 9150503904843137646664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 1098953083654209544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 1153022671488221232) (lf 17114816699) (lf 17114816699))) (node (node (lf 7969822190145161576596) (lf 837753100017549336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 950350790235832332) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241477) (lf 1044912086343712780) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 10847144912192639614982) (lf 900806793335734302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 1098994318696153126) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 801734202898137130) (lf 1941613) (lf 1941613)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 927848737836482614) (lf 13356032135) (lf 13356032135)) (node (lf 130853696225422) (lf 9150503897146556252218) (lf 130853696225422) (lf 130853696225422)) (node (lf 9002984002601856041108) (lf 5239505895649074839560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004498644) (lf 792724797909237798) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1243006692703223812) (lf 954876383787122766) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405189058262908952) (lf 9372062992111659581512) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 6510321741) (lf 738678309214519308) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1153049059767681072) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627467) (lf 7600977376260437671960) (lf 12550627467) (lf 12550627467)) (node (lf 141300197630113) (lf 950352989393338382) (lf 141300197630113) (lf 141300197630113)) (node (lf 16577798375) (lf 87970460172302) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 11879637129) (lf 9150666011339979096094) (lf 11879637129) (lf 11879637129)) (node (lf 59928551710789) (lf 1098994318964588586) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 1062946279820984368) (lf 69826572574799) (lf 69826572574799)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 7527172402059630149686) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 140751649767472) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 17181179966) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 1080966176089964602) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 900825485033406528) (lf 16308920467) (lf 16308920467)) (node (lf 2023647) (lf 140748226887688) (lf 2023647) (lf 2023647)) (node (lf 66528440393785) (lf 1153019372550635562) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691192343) (lf 1117024657037197347) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 1144027563506270286) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 6567806579146423091212) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 130849266188348) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777367054) (lf 6863008537417445982238) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 122607358967856) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016103) (lf 792721505279934484) (lf 16712016103) (lf 16712016103)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 1080971123154092056) (lf 4630618117) (lf 4630618117)) (node (lf 7315218445) (lf 9371873831031705026614) (lf 7315218445) (lf 7315218445)) (node (lf 925775) (lf 116011630624828) (lf 925775) (lf 925775)) (node (lf 141303419363505) (lf 8707628904894762926116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961593097067773902854) (lf 1116998271643877440) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134152768077988) (lf 8855392024062220468288) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120901657) (lf 7231916385199915925512) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360888) (lf 1153049059365027882) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573011789929414664) (lf 7527091320773662916632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126002723126591642) (lf 950352988990685192) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315726437) (lf 8707655913298387664908) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 1071984262045827134) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 9371783745845017919518) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 1004399484933111844) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 765702107344224292) (lf 7449960523) (lf 7449960523)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 1080953531370700830) (lf 1006706695) (lf 1006706695)) (node (lf 16040468651) (lf 8855301948771138011194) (lf 16040468651) (lf 16040468651)) (node (lf 1744981) (lf 17181696062) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1062939679261163556) (lf 16846315699) (lf 16846315699))) (node (node (lf 106505) (lf 1144024267454660680) (lf 106505) (lf 106505)) (node (lf 1107986675685277862) (lf 8855365006862502707272) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2056413) (lf 1153051256106614792) (lf 2056413) (lf 2056413)) (node (lf 7852630077) (lf 1062946276330930224) (lf 7852630077) (lf 7852630077))) (node (node (lf 1269787) (lf 7379562404179991855128) (lf 1269787) (lf 1269787)) (node (lf 35738356260921) (lf 1004399483322499084) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906676901) (lf 140746884087820) (lf 15906676901) (lf 15906676901)) (lf 3162407)) (node (node (lf 12282290311) (lf 7822338308443889827870) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 950357389318963242) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194637) (lf 882798996190953514) (lf 7584194637) (lf 7584194637)) (lf 3228009))) (node (node (node (lf 4899151881) (lf 107214598307894) (lf 4899151881) (lf 4899151881)) (node (lf 925745) (lf 8855364999165921312826) (lf 925745) (lf 925745)) (node (lf 680007) (lf 630578718649188360) (lf 680007) (lf 680007)) (node (lf 8121147495) (lf 882796790993616934) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243039678253408260) (lf 1117005968225271886) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 9371873843126332932172) (lf 12416639129) (lf 12416639129)) (node (lf 761933) (lf 1062937482385784844) (lf 761933) (lf 761933)) (node (lf 9445881521099734106334) (lf 1153052358302613552) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805747853) (lf 9150503878454858579992) (lf 10805747853) (lf 10805747853)) (node (lf 140750441808032) (lf 950350790772703252) (lf 140750441808032) (lf 140750441808032)) (node (lf 16040911015) (lf 8707601871202370748430) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 12416589989) (lf 7379535399074901999670) (lf 12416589989) (lf 12416589989)) (node (lf 59928551661581) (lf 950357389721616432) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 97867272781874) (lf 132507192090831) (lf 132507192090831)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 837753097467224088) (lf 1204363) (lf 1204363)) (node (lf 15772115115) (lf 8855337975369133785142) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 140751649783858) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211049) (lf 140753058922600) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476885643) (lf 1144021520219095098) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 7600977398250670227520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 7231862342004387381256) (lf 2023575) (lf 2023575)) (node (lf 66527500640313) (lf 93462649602090) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893331) (lf 1144050655733727352) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 1080980466318442580) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 7231889365801174908940) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1071964470836232252) (lf 3293443) (lf 3293443))) (node (node (lf 999887088878043286) (lf 7822239229252087496734) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670172896167502018) (lf 14966587454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145189) (lf 738671706776043540) (lf 16175145189) (lf 16175145189)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 819744752982736926) (lf 9463472261) (lf 9463472261)) (node (lf 4094042125) (lf 9371900852629469298742) (lf 4094042125) (lf 4094042125)) (node (lf 794701) (lf 129749620514876) (lf 794701) (lf 794701)) (node (lf 141303419314353) (lf 792723698397610020) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671480967) (lf 918844288233209928) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 1116998268757999680) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1153018270757289992) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 1153055656434892842) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88520954912905) (lf 8855256894083166552088) (lf 88520954912905) (lf 88520954912905)) (node (lf 532541) (lf 950367282642059272) (lf 532541) (lf 532541)) (node (lf 7852630117) (lf 801717703512834060) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 1153051260133146692) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 7822284265248361283614) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 1062965521542905892) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1044925284241702948) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 1144021518340046878) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 7822320309438543102010) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632852) (lf 1062977070374420584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131109) (lf 1062939679261179940) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422724115) (lf 954875282128011340) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 8855392028460266979400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 6493893502061884063756) (lf 1728715) (lf 1728715)) (node (lf 1711434936395464764) (lf 1044931877553029168) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1302683) (lf 8855301930079440338968) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 122604942229516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9003074085041038983332) (lf 1153049057351761932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)) (node (node (lf 15503646887) (lf 9371864810638310735902) (lf 15503646887) (lf 15503646887)) (node (lf 5302231115) (lf 116009885745194) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 1098971778305130538) (lf 132507057823949) (lf 132507057823949)) (lf 3162479))) (node (node (node (lf 13490004103) (lf 1144014371850010678) (lf 13490004103) (lf 13490004103)) (node (lf 16174817457) (lf 8855392020763685584954) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 720654014831771656) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 1153051258119880742) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 1080980469741125716) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 9371900864724097204300) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 738667308729532428) (lf 794719) (lf 794719)) (node (lf 1148555360443678942) (lf 140749434241074) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87971266199692) (lf 9150512885654113337368) (lf 87971266199692) (lf 87971266199692)) (node (lf 1614019) (lf 116008409333780) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8707628892800135020558) (lf 1908841) (lf 1908841)) (lf 3277113)) (node (node (lf 15637880997) (lf 837769592691966006) (lf 15637880997) (lf 15637880997)) (node (lf 130306960629957) (lf 122607358148656) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 101165807665208) (lf 16175194343) (lf 16175194343)) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 15637880969) (lf 7527136373262611120182) (lf 15637880969) (lf 15637880969)) (node (lf 990904631520952460) (lf 1044957720908464176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 107762877497404) (lf 17114718443) (lf 17114718443))) (node (node (lf 900803497552822404) (lf 927843788759089210) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289920813158002606098) (lf 1144016568389992506) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777863) (lf 765699906710355976) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 7231916403891613597738) (lf 17114783987) (lf 17114783987))) (node (node (lf 14295441557) (lf 1144030866671910996) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 9372026965513663807564) (lf 12953526425) (lf 12953526425)) (node (lf 2089183) (lf 8781388846397831544844) (lf 2089183) (lf 2089183)) (node (lf 141304291852528) (lf 140749836877880) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 120957017686156) (lf 9371900836136794882072) (lf 120957017686156) (lf 120957017686156)) (node (lf 46734412128261) (lf 140751649538068) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196222757368004680) (lf 882783596854083598) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935))) (node (node (node (lf 1089541) (lf 927848735823216664) (lf 1089541) (lf 1089541)) (node (lf 3288686605) (lf 8855355989767643299894) (lf 3288686605) (lf 3288686605)) (node (lf 7583948877) (lf 1044951124375568440) (lf 7583948877) (lf 7583948877)) (node (lf 7584194609) (lf 6494001601647080685604) (lf 7584194609) (lf 7584194609))) (node (node (lf 630797) (lf 954868685058244672) (lf 630797) (lf 630797)) (node (lf 16443138213) (lf 9371864829330008408128) (lf 16443138213) (lf 16443138213)) (node (lf 8120901717) (lf 6494019600652427411464) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 1098971775351881770) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 7822131139562495524888) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1117024657037197408) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1153014972490792972) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1071986461069115452) (lf 3293449) (lf 3293449))) (node (node (lf 12953329823) (lf 7084387480700872769566) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 130856044986478) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 792714902304587796) (lf 16712081641) (lf 16712081641)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 7315169293) (lf 9372026953419035902006) (lf 7315169293) (lf 7315169293)) (node (lf 925793) (lf 130856849883196) (lf 925793) (lf 925793)) (node (lf 1153054011731804336) (lf 8781442902787499622436) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1006739465) (lf 954873085252239432) (lf 1006739465) (lf 1006739465)) (node (lf 34638307680295) (lf 7822338331533634011208) (lf 34638307680295) (lf 34638307680295)) (node (lf 761883) (lf 1044909887320457224) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 7231952435987167510576) (lf 8523833403) (lf 8523833403))) (node (node (lf 119309428072601) (lf 7527109335172172431384) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956087) (lf 122606285062156) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 1153022669072302092) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1153052362329145452) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 7527172388865490616350) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 950356289538883622) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 91270203015206) (lf 16846250155) (lf 16846250155)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 900819991971561526) (lf 10134610055) (lf 10134610055)) (node (lf 130853696258214) (lf 7822338323837052616762) (lf 130853696258214) (lf 130853696258214)) (node (lf 9003002018649834406084) (lf 140753327775852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114405) (lf 1153052357497307172) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 1080976073842098252) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 1144024264971386952) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056347) (lf 6493920523659648335884) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 1153029268558086192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 8855337958876459368472) (lf 10671579275) (lf 10671579275)) (node (lf 106115288670369) (lf 1098994316951322636) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 765699907113009166) (lf 7449927719) (lf 7449927719)) (lf 3457325)) (node (node (lf 11208532105) (lf 1080950779504492574) (lf 11208532105) (lf 11208532105)) (node (lf 13893197963) (lf 1062965521945559082) (lf 13893197963) (lf 13893197963)) (node (lf 130307833233612) (lf 96767761170480) (lf 130307833233612) (lf 130307833233612)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1044936279761125512) (lf 8855301946572114755638) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1062970472097415308) (lf 1071979318672736304) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911055) (lf 134151156957244) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033287691) (lf 102261024309283) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 7527172407557188288576) (lf 16308953267) (lf 16308953267)) (node (lf 2023635) (lf 87970057535496) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 9002803834970951778346) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 136352529055840) (lf 14295408773) (lf 14295408773)) (node (lf 16711622809) (lf 9150539936938691559502) (lf 16711622809) (lf 16711622809)) (node (lf 942181) (lf 747674507984289804) (lf 942181) (lf 942181)) (node (lf 1157564758855909568) (lf 107756703432764) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 10551960965571011592206) (lf 9150666008041444212760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 116009886548010) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404873) (lf 140747018305550) (lf 132506789404873) (lf 132506789404873)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 83569326710808) (lf 4630585349) (lf 4630585349)) (node (lf 7315218469) (lf 927841585239539766) (lf 7315218469) (lf 7315218469)) (node (lf 647241) (lf 140752455139384) (lf 647241) (lf 647241)) (node (lf 132507192107185) (lf 765702100633337892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 105559559266368) (lf 1171471) (lf 1171471)) (node (lf 16443187349) (lf 9150512907644345892928) (lf 16443187349) (lf 16443187349)) (node (lf 6510288921) (lf 8707628889501600137224) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283577) (lf 8560172049193664806954) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6715326495144419672198) (lf 9371657641756916432920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 137451504287898) (lf 950340894362599432) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990819) (lf 792710504392294412) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 140753461166140) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 837756398552432670) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 950352990869733412) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 140747420958740) (lf 1925227) (lf 1925227)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 89620801650718) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973654683660) (lf 7600923351756606799930) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1728707) (lf 17181696060) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 90164114718756) (lf 16577896691) (lf 16577896691))) (node (node (lf 122889) (lf 109964249792584) (lf 122889) (lf 122889)) (node (lf 93696104730988573316399126) (lf 9371864833728054919240) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 140746615652360) (lf 1827037) (lf 1827037)) (node (lf 16846315707) (lf 96761184485424) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 8855274908481676066840) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216705567) (lf 950352989259120652) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241445) (lf 1062926485121630220) (lf 15638241445) (lf 15638241445)) (lf 3260709)) (node (node (lf 1499303) (lf 8855337962174994251806) (lf 1499303) (lf 1499303)) (node (lf 1044953874296258756) (lf 140751649685542) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 893035) (lf 828755800662409258) (lf 893035) (lf 893035)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 954863187500105782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 9371864826031473524794) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 6051162634893771505672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 8707655927592038826022) (lf 2023543) (lf 2023543))) (node (node (lf 1243039678253408274) (lf 113262784675918) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1405189058732695576) (lf 7822347340931912024140) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 794717) (lf 765699906978791436) (lf 794717) (lf 794717)) (node (lf 141304358985975) (lf 8781713125362212110384) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10805797013) (lf 7822338305145354944536) (lf 10805797013) (lf 10805797013)) (node (lf 106115221553312) (lf 1004396184921784334) (lf 106115221553312) (lf 106115221553312)) (node (lf 15638257863) (lf 87970460188686) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 15637815463) (lf 9372026940224896368670) (lf 15637815463) (lf 15637815463)) (node (lf 7315497029) (lf 1099000916034355242) (lf 7315497029) (lf 7315497029)) (node (lf 13503584177088541573222) (lf 1071953479075741744) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 7181131819) (lf 7600959378354602573878) (lf 7181131819) (lf 7181131819)) (node (lf 131405532717199) (lf 140752455073840) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1062957274937262148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 1080971125435793466) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 8855337980866691924032) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826967) (lf 6272631650169745866760) (lf 1826967) (lf 1826967)) (node (lf 66528440295481) (lf 828755793951522858) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080563219) (lf 1117024657037197379) (lf 2080563219) (lf 2080563219)) (node (lf 1531963) (lf 9150666037728258162766) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 6789167508031340363788) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 17180377148) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572064459407374) (lf 7084369466302363254814) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111478853765) (lf 122607895838776) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 87970862825492) (lf 15638257865) (lf 15638257865)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 1116999920173121560) (lf 2483200005) (lf 2483200005)) (node (lf 4094042149) (lf 954863183003811894) (lf 4094042149) (lf 4094042149)) (node (lf 6510190665) (lf 122608700391484) (lf 6510190665) (lf 6510190665)) (node (lf 141303419347177) (lf 8781415881189735350308) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671480971) (lf 1116999922857476160) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077972) (lf 9150539929242110165056) (lf 134152768077972) (lf 134152768077972)) (node (lf 14564368585) (lf 8560081958509419560968) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 8781713122063677227050) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028832560988180) (lf 7600878297068635340824) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575931) (lf 950360685572194312) (lf 4362575931) (lf 4362575931)) (node (lf 7852597349) (lf 8781442889593360089100) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 1071986461069115454) (lf 3326229) (lf 3326229))) (node (node (lf 1351843) (lf 7379562407478526738462) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 116009483075620) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 792723705108496420) (lf 7449960491) (lf 7449960491)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 1080950779504255006) (lf 2617319431) (lf 2617319431)) (node (lf 11879637135) (lf 9150449853951027707962) (lf 11879637135) (lf 11879637135)) (node (lf 64327135043605) (lf 1062965523690389572) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1071946878650122276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 401421) (lf 1144024269602144328) (lf 401421) (lf 401421)) (node (lf 1107986675685277846) (lf 9150512912042392404040) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810587) (lf 720654015100207116) (lf 1810587) (lf 1810587)) (node (lf 7852499005) (lf 1071953475719888944) (lf 7852499005) (lf 7852499005))) (node (node (lf 2080595987) (lf 7527136356769936703512) (lf 2080595987) (lf 2080595987)) (node (lf 35738356260913) (lf 950357387305697292) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443547845) (lf 1062926485121646604) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 15503646887) (lf 918821191845249054) (lf 15503646887) (lf 15503646887)) (node (lf 1044953874296258696) (lf 950360687853895722) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 893029) (lf 1044928582776586282) (lf 893029) (lf 893029)) (lf 3260777))) (node (node (node (lf 9740205143286557491204) (lf 1080963977066709046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7583834161) (lf 9150512904345811009594) (lf 7583834161) (lf 7583834161)) (node (lf 974931) (lf 7231754255613330292744) (lf 974931) (lf 974931)) (node (lf 8121147447) (lf 1062940778772791334) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 1117005970372755534) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 954875277631717452) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 6272631652368769122316) (lf 14832804045) (lf 14832804045)) (node (lf 1153061709118619870) (lf 1153055656837546032) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14832378005) (lf 9371864807339775852568) (lf 14832378005) (lf 14832378005)) (node (lf 1153027619828400288) (lf 950352989795991572) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16577781927) (lf 1153011674090078222) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 11879620745) (lf 7527109351664846848054) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871749) (lf 950360688256548912) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 97867272798258) (lf 16175194347) (lf 16175194347)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 837759151089598488) (lf 1335435) (lf 1335435)) (node (lf 15771984011) (lf 9150485880549023481910) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998018190) (lf 116010825252920) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856913457) (lf 1071986464424575084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624500363) (lf 900825489529700416) (lf 13624500363) (lf 13624500363)) (node (lf 12416606373) (lf 7822338327135587500096) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002143725928598) (lf 8560027915313891016712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466164312) (lf 882798990016872490) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671562903) (lf 1144050657881211000) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 1117009263874277460) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925351) (lf 8560054939110678544396) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 140750642249788) (lf 3318163) (lf 3318163))) (node (node (lf 999887088878043278) (lf 819742000042917918) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 7822338331541218279556) (lf 116011631378500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 747678906030800916) (lf 136904835899593) (lf 136904835899593)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 878301993499017246) (lf 10000343173) (lf 10000343173)) (node (lf 7315365937) (lf 1080963973644025910) (lf 7315365937) (lf 7315365937)) (node (lf 925773) (lf 129756532932668) (lf 925773) (lf 925773)) (node (lf 1153054011731837160) (lf 792723698531827748) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 113810124955783) (lf 927851479636181027) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930803) (lf 1144019866924875840) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564270233) (lf 801715504489578504) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 801737494722134064) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 9150404799263056248856) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244535) (lf 1044951121154342920) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315693637) (lf 8707664920497642422284) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 8781713156148537688168) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 864777996316704798) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1062972118612672548) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 1062939682751217700) (lf 15906726059) (lf 15906726059)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 837769597188259894) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 900822186498523194) (lf 16040419495) (lf 16040419495)) (node (lf 134704738771141) (lf 1099005866588143720) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131093) (lf 8560172045895129923620) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 954875276826345539) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9150539933640156676168) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 639588116927201292) (lf 2056403) (lf 2056403)) (node (lf 1711434935858593852) (lf 1062946276330946608) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1269907) (lf 9150449835259330035736) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 116007872479244) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 8781713105571002810380) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 15503515783) (lf 927828391100006430) (lf 15503515783) (lf 15503515783)) (node (lf 13893214411) (lf 122606955511850) (lf 13893214411) (lf 13893214411)) (node (lf 1080994218402152652) (lf 140748898172970) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3244399))) (node (node (node (lf 10268778629) (lf 1144021519950659638) (lf 10268778629) (lf 10268778629)) (node (lf 16174817457) (lf 9150539925943575281722) (lf 16174817457) (lf 16174817457)) (node (lf 974871) (lf 6493893499862860808200) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 6567833617236861780010) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 1080980471888609364) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 1080976068271931468) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 738667308863750156) (lf 778319) (lf 778319)) (node (lf 141304358969585) (lf 101159230996536) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 990879889287708812) (lf 9371873814539030609944) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1630403) (lf 122605479100436) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 792711603769704462) (lf 66528037642313) (lf 66528037642313)) (lf 3309881)) (node (node (lf 15637717129) (lf 8855274924974350483510) (lf 15637717129) (lf 15637717129)) (node (lf 121509793800333) (lf 122607358165040) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735759) (lf 101165807681592) (lf 140203907735759) (lf 140203907735759)) (lf 3375485))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 7600923349557583544374) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062962225558880396) (lf 1062965522348212272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 127554087092284) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 927848738104918074) (lf 1138699) (lf 1138699)) (node (lf 11289920815357025861650) (lf 9150666026733141884986) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023641) (lf 792721504474628104) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 8560081977201117233194) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220741) (lf 131948912312355) (lf 1220741) (lf 1220741)) (node (lf 16711688377) (lf 9372062994310682837068) (lf 16711688377) (lf 16711688377)) (node (lf 1826975) (lf 1153011673955860492) (lf 1826975) (lf 1826975)) (node (lf 1157564758855909568) (lf 140749836894264) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1302559) (lf 1080947480969609240) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 116009483894820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860044872) (lf 1044913185855340558) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375425))) (node (node (node (lf 872488965) (lf 954870333587488792) (lf 872488965) (lf 872488965)) (node (lf 7315267627) (lf 9150503894947532996662) (lf 7315267627) (lf 7315267627)) (node (lf 647245) (lf 1062965522885083192) (lf 647245) (lf 647245)) (node (lf 7584161841) (lf 747687702123823140) (lf 7584161841) (lf 7584161841))) (node (node (lf 13758472331) (lf 954870336271843392) (lf 13758472331) (lf 13758472331)) (node (lf 16443138197) (lf 7822347334334842257472) (lf 16443138197) (lf 16443138197)) (node (lf 5973385241) (lf 765686707470549000) (lf 5973385241) (lf 5973385241)) (node (lf 141303956300009) (lf 140748897353770) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671546503) (lf 711652310450946072) (lf 10671546503) (lf 10671546503)) (node (lf 138001260109995) (lf 1144046255204073568) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 6567833600744187363340) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 1099008059235991612) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910169) (lf 7379535385880762466334) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 134155385176180) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 8707655917696434176020) (lf 16175145161) (lf 16175145161)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 927848736225869854) (lf 13221601413) (lf 13221601413)) (node (lf 7315365901) (lf 9372062982216054931510) (lf 7315365901) (lf 7315365901)) (node (lf 696403) (lf 134154579509308) (lf 696403) (lf 696403)) (node (lf 1153054011597586608) (lf 1153018272636338212) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3288457229) (lf 109957605818403) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407855638) (lf 918844281589432392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679963) (lf 1062924286098374664) (lf 679963) (lf 679963)) (node (lf 17114816755) (lf 8707691961886615994416) (lf 17114816755) (lf 17114816755))) (node (node (lf 6789122479188201341064) (lf 7600896311467144855576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956063) (lf 950349690724188172) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 76969975185420) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 1153055660864077932) (lf 3522847) (lf 3522847))) (node (node (lf 1324114369164140578) (lf 7600959365160463040542) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128106595147973) (lf 116009617293350) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 1044926383753330726) (lf 15772246187) (lf 15772246187)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 918834390481076278) (lf 11208351879) (lf 11208351879)) (node (lf 1071953479747289230) (lf 918836585008037946) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8117540287063797563540) (lf 140753864646772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114389) (lf 6494019617145101828134) (lf 16712114389) (lf 16712114389))) (node (node (lf 46730922074131) (lf 1144026466477916236) (lf 46730922074131) (lf 46730922074131)) (node (lf 1405158271937331224) (lf 9150666034429723279432) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956932425629850) (lf 666609714691473420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 8707908134668730171440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550660251) (lf 9150485864056349065240) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695665) (lf 140751649472524) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 792721504877281294) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 15637733541) (lf 1116979577060327454) (lf 15637733541) (lf 15637733541)) (node (lf 8634004080183119200394) (lf 1062972119015325738) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957302001868) (lf 882802294725836848) (lf 131957302001868) (lf 131957302001868)) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230536) (lf 9150449851752004452406) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302181903) (lf 1098994319367241776) (lf 5302181903) (lf 5302181903)) (node (lf 17114718415) (lf 17181179964) (lf 17114718415) (lf 17114718415))) (node (node (lf 9597722763) (lf 102265520914490) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 7600959383852160712768) (lf 12550824083) (lf 12550824083)) (node (lf 1728663) (lf 1044923083607834632) (lf 1728663) (lf 1728663)) (node (lf 9372063017957968363702) (lf 1153018273038991402) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237015) (lf 139648916504672) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 9371900865823608832078) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 8707610877302113878028) (lf 942183) (lf 942183)) (node (lf 141303889133760) (lf 127550328651836) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10551960982613777399830) (lf 9372026936926361485336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 122606956314666) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 140747018321934) (lf 16175145191) (lf 16175145191)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 107212585041944) (lf 1409392645) (lf 1409392645)) (node (lf 4093992973) (lf 8855364996966898057270) (lf 4093992973) (lf 4093992973)) (node (lf 7584096335) (lf 14160478268) (lf 7584096335) (lf 7584096335)) (node (lf 141303419363561) (lf 765702100767555620) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080497671) (lf 107215269396544) (lf 2080497671) (lf 2080497671)) (node (lf 16443023509) (lf 9371873836529263165504) (lf 16443023509) (lf 16443023509)) (node (lf 8120901705) (lf 1153014972222357512) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185273) (lf 1153029268155433002) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 6863008534118911098904) (lf 1253401) (lf 1253401)) (node (lf 137451504222362) (lf 116009215262728) (lf 137451504222362) (lf 137451504222362)) (node (lf 8929278100447367282850) (lf 7231916387398939181068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 140753863868476) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 8855274911780210950174) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 1004396186398179364) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 8707908119275567382548) (lf 7449976939) (lf 7449976939)) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 107212987695134) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879669927) (lf 7822284280641524072506) (lf 11879669927) (lf 11879669927)) (node (lf 1990867) (lf 129756532932670) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 882795691481989156) (lf 16846332147) (lf 16846332147))) (node (node (lf 401423) (lf 1080973872671359048) (lf 401423) (lf 401423)) (node (lf 135802102669491) (lf 7822347338732888768584) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 8707745983091911983112) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 882802288551755824) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 9150422813661565763608) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823216672799) (lf 1004396184787566604) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443613413) (lf 1071933684510588940) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 1368199) (lf 9150485867354883948574) (lf 1368199) (lf 1368199)) (node (lf 972888033719779464) (lf 950356289807319082) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194637) (lf 93469226270762) (lf 7584194637) (lf 7584194637)) (lf 3178857))) (node (node (node (lf 1122313) (lf 954870335600754742) (lf 1122313) (lf 1122313)) (node (lf 532529) (lf 7822347331036307374138) (lf 532529) (lf 532529)) (node (lf 974937) (lf 6272523563778688778248) (lf 974937) (lf 974937)) (node (lf 8121147507) (lf 828753594928267302) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981044251920580612) (lf 1080977171206242382) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 927853679867445324) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 792721504743063564) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985967) (lf 9003074054247129382960) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10805797005) (lf 918817893310365720) (lf 10805797005) (lf 10805797005)) (node (lf 140750441873584) (lf 1062965520066510862) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638257831) (lf 6272631653468280750094) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 12416508041) (lf 9372062969021915398174) (lf 12416508041) (lf 12416508041)) (node (lf 5167947789) (lf 140751649718314) (lf 5167947789) (lf 5167947789)) (node (lf 13503521126143666995278) (lf 1098975076840013872) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 819744752580083736) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 7822320307239519846454) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998051014) (lf 116010422599730) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211053) (lf 140750643003460) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476787339) (lf 1116994973108994106) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 9150485886046581620800) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 8707691958588081111082) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080563207) (lf 1117024662070427760) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399027) (lf 9372026966613175435342) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990885) (lf 765688906493804556) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 1044942872669356092) (lf 3260675) (lf 3260675))) (node (node (lf 88521357582479) (lf 7379517371482252951582) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377247941) (lf 14161281084) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 140748226986004) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 1144003925751349272) (lf 4630683653) (lf 4630683653)) (node (lf 3288637453) (lf 8855392018564662329398) (lf 3288637453) (lf 3288637453)) (node (lf 630857) (lf 127557509644348) (lf 630857) (lf 630857)) (node (lf 132507057856689) (lf 1153014974101405732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113810124955787) (lf 1144019869408149568) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152365310100) (lf 9371900858127027437632) (lf 134152365310100) (lf 134152365310100)) (node (lf 16711885013) (lf 8707655911099364409352) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 9003074050948594499626) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330573028832560988168) (lf 7822239225953552613400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575931) (lf 116007604027400) (lf 4362575931) (lf 4362575931)) (node (lf 7047258181) (lf 9002803818478277361676) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 140753326932030) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 7527136360068471586846) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 122606552842276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 90170691387428) (lf 16040960235) (lf 16040960235)) (lf 3490139))) (node (node (node (lf 2617368583) (lf 1080971123556745246) (lf 2617368583) (lf 2617368583)) (node (lf 16040468647) (lf 9371810782835944980538) (lf 16040468647) (lf 16040468647)) (node (lf 102762974726248130400632900) (lf 140751649931332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1098968476816998436) (lf 2007157) (lf 2007157))) (node (node (lf 401417) (lf 927853686511222860) (lf 401417) (lf 401417)) (node (lf 9076626847213796245654) (lf 9371873840927309676616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 6051171644292049518604) (lf 2056415) (lf 2056415)) (node (lf 1711434936395595868) (lf 1098975073886765104) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2080595979) (lf 7822284261949826400280) (lf 2080595979) (lf 2080595979)) (node (lf 35738356228145) (lf 950360685840629772) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547813) (lf 8707745985290935238668) (lf 16443547813) (lf 16443547813)) (lf 3227943)) (node (node (lf 15503515783) (lf 8855355976573503766558) (lf 15503515783) (lf 15503515783)) (node (lf 1044953874296242312) (lf 116009885728810) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 893005) (lf 1062942981286101034) (lf 893005) (lf 893005)) (lf 3309929))) (node (node (node (lf 10268778631) (lf 1080971125167358006) (lf 10268778631) (lf 10268778631)) (node (lf 1581233) (lf 9371873833230728282170) (lf 1581233) (lf 1581233)) (node (lf 679959) (lf 8707493781512778776584) (lf 679959) (lf 679959)) (node (lf 8523800691) (lf 1098969576328626214) (lf 8523800691) (lf 8523800691))) (node (node (lf 10268876947) (lf 1144027568137027662) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 8855392030659290234956) (lf 12953526455) (lf 12953526455)) (node (lf 1810645) (lf 6493992581253686394892) (lf 1810645) (lf 1810645)) (node (lf 1153061709118554334) (lf 1062947375842558002) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 14832377997) (lf 927825092565123096) (lf 14832377997) (lf 14832377997)) (node (lf 565315) (lf 1004396185324437524) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 747675607495917582) (lf 15503777959) (lf 15503777959)) (lf 3178809)) (node (node (lf 15637815461) (lf 7600896327959819272246) (lf 15637815461) (lf 15637815461)) (node (lf 112713566560397) (lf 1004403883784994864) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 1044932980823097394) (lf 140203907735783) (lf 140203907735783)) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 837753098071392280) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 9371846809433940754486) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 122607895019576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210993) (lf 140753327358060) (lf 7584210993) (lf 7584210993))) (node (node (lf 7453250302387237781643) (lf 918839888039215168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 918839883542921280) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 8707601867903835865096) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 1044928579018129450) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893319) (lf 6715326495137909162008) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 1144030862041153620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 8707628891700623392780) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1062977062656868412) (lf 3350935) (lf 3350935))) (node (node (lf 999887088878010510) (lf 8855256897381701435422) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8412634141899923931268) (lf 122608701145156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016101) (lf 6494019607249497178132) (lf 16712016101) (lf 16712016101)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 864780749256523806) (lf 11074084997) (lf 11074084997)) (node (lf 7315267597) (lf 1116992771199860790) (lf 7315267597) (lf 7315267597)) (node (lf 7584096329) (lf 129749620613180) (lf 7584096329) (lf 7584096329)) (node (lf 9445818464107210014896) (lf 7231916400593078714404) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13892706439) (lf 927851485340483656) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 9150666030031676768320) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 828737102253850632) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 801737494856351792) (lf 1040507) (lf 1040507))) (node (node (lf 119307817394325) (lf 9371765728147973521432) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244511) (lf 1062965519663857672) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693605) (lf 828739301277106188) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 9003074085033454960744) (lf 3359007) (lf 3359007))) (node (node (lf 1315106069256880132) (lf 8855301933377975222302) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7047028805) (lf 140751649669156) (lf 7047028805) (lf 7047028805)) (node (lf 16846282987) (lf 140748495519780) (lf 16846282987) (lf 16846282987)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 878304194132918326) (lf 10134560903) (lf 10134560903)) (node (lf 16040419471) (lf 8855337977568157040698) (lf 16040419471) (lf 16040419471)) (node (lf 134705007206597) (lf 140753059340392) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724918087124272316500) (lf 8707908128071660404772) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 954875284275494988) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 9371900862525073948744) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 8707502790911056789516) (lf 1728667) (lf 1728667)) (node (lf 1711431637323710524) (lf 1071953475719905328) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269899) (lf 7600959361861928157208) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 122604942245900) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 9003074034455920082956) (lf 7449944167) (lf 7449944167)) (lf 3195179)) (node (node (lf 127005875298439) (lf 954849988864278558) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 950367284923760682) (lf 15772262603) (lf 15772262603)) (node (lf 131957302051044) (lf 801737501433020464) (lf 131957302051044) (lf 131957302051044)) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 864793393975787578) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 9371900854828492554298) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 639585917903945736) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114800375) (lf 6789194546121779052586) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253525) (lf 1117009266760155220) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 1117004865827766348) (lf 16711622839) (lf 16711622839)) (node (lf 1040479) (lf 7231862344203410636812) (lf 1040479) (lf 1040479)) (node (lf 141304358969537) (lf 882806686598266936) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 120957017735316) (lf 954846690329395224) (lf 120957017735316) (lf 120957017735316)) (node (lf 1663171) (lf 950367283447365652) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 1153018271159943182) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359035)) (node (node (lf 12416589961) (lf 9150422830154240180278) (lf 12416589961) (lf 12416589961)) (node (lf 130305886822541) (lf 950367285326413872) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 1044936279357980728) (lf 17114734831) (lf 17114734831)) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 1044936280432230564) (lf 7822284278442500816950) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1062970472097464460) (lf 1062972119417978928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452495) (lf 129753110380604) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2885787659) (lf 954865386523361338) (lf 2885787659) (lf 2885787659)) (node (lf 12550856883) (lf 9372026955618059157562) (lf 12550856883) (lf 12550856883)) (node (lf 1777815) (lf 828750301493657608) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 8707655929791062081578) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 131952334995552) (lf 14295408773) (lf 14295408773)) (node (lf 1515673) (lf 954876377143345230) (lf 1515673) (lf 1515673)) (node (lf 1585320401457348696) (lf 6272640659568023879692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304291852480) (lf 1153051259327840312) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 34636696870935) (lf 1116976278525444120) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681115941660810297348) (lf 122606553661476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860028488) (lf 1062927584633257998) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 83569326448664) (lf 1409359877) (lf 1409359877)) (node (lf 4093992997) (lf 9371864823832450269238) (lf 4093992997) (lf 4093992997)) (node (lf 6510207049) (lf 140749837066296) (lf 6510207049) (lf 6510207049)) (node (lf 132507192107241) (lf 6494019616045590200356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13758472325) (lf 105559559241763) (lf 13758472325) (lf 13758472325)) (node (lf 12416491669) (lf 927847082797678656) (lf 12416491669) (lf 12416491669)) (node (lf 6510288969) (lf 7231889363602151653384) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283625) (lf 1062942977796063274) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282224791) (lf 8855148807692109463576) (lf 12282224791) (lf 12282224791)) (node (lf 102816283967642) (lf 1144050653250650208) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925283) (lf 6789194529629104635916) (lf 1925283) (lf 1925283)) (node (lf 3293455) (lf 140753326932028) (lf 3293455) (lf 3293455))) (node (node (lf 12953329817) (lf 7527109338470707314718) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 17181597856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 882786895388966932) (lf 16712016073) (lf 16712016073)) (lf 3490133))) (node (node (node (lf 11074183301) (lf 954870333990141982) (lf 11074183301) (lf 11074183301)) (node (lf 11068316686594471133196) (lf 7379562422871689527354) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 942163) (lf 134155384815676) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 801730897652367396) (lf 7852679219) (lf 7852679219))) (node (node (lf 122893) (lf 109962102308936) (lf 122893) (lf 122893)) (node (lf 93696104703966975552176150) (lf 8855355999663247949896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007643) (lf 1071931485487333384) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 9002839867066505691184) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969714099905612644488) (lf 7822257240352062128152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576148511) (lf 1004392886252634124) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443580645) (lf 882782497342455820) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 1324114368157466630) (lf 7822320294045380313118) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 110514274869385) (lf 1062965521677123622) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 792727003643379754) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 918841538581725238) (lf 13355835527) (lf 13355835527)) (node (lf 130853696258190) (lf 8855355991966666555450) (lf 130853696258190) (lf 130853696258190)) (node (lf 9003002018649834406036) (lf 140753864745076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 765703200144965670) (lf 16443547861) (lf 16443547861))) (node (node (lf 46730922074117) (lf 1144026468625399884) (lf 46730922074117) (lf 46730922074117)) (node (lf 1405189058732695606) (lf 9372026963314640552008) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510321749) (lf 8707529812508821061644) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 8781695110963702595632) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627475) (lf 9371846792941266337816) (lf 12550627475) (lf 12550627475)) (node (lf 141300197695649) (lf 140752454778892) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040927463) (lf 828750301896310798) (lf 16040927463) (lf 16040927463)) (lf 3195187)) (node (node (lf 12416589991) (lf 1144001175227203614) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1071979318270083114) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1044931881311469616) (lf 1957999) (lf 1957999)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 1044936280432214152) (lf 9371810780636921724982) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449731087) (lf 1099000916437008432) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 107762877497406) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403029131) (lf 107214866743354) (lf 10403029131) (lf 10403029131)) (node (lf 16308986035) (lf 7822320312737077985344) (lf 16308986035) (lf 16308986035)) (node (lf 1827015) (lf 1062937482117349384) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 801734196187250730) (lf 2039929) (lf 2039929))) (node (node (lf 2080579607) (lf 139651063988320) (lf 2080579607) (lf 2080579607)) (node (lf 136902151184537) (lf 1080977167783559246) (lf 136902151184537) (lf 136902151184537)) (node (lf 106994141370981130044981282) (lf 6494019602851450667020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 129749620342844) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 9372062965723380514840) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 116010289201200) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 765699907515662356) (lf 136904835915977) (lf 136904835915977)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 1080953530968047640) (lf 2483134469) (lf 2483134469)) (node (lf 7315365931) (lf 9150512902146787754038) (lf 7315365931) (lf 7315365931)) (node (lf 794703) (lf 14965784636) (lf 794703) (lf 794703)) (node (lf 132507192074417) (lf 8560054952304818077732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5301854223) (lf 1080969474624847936) (lf 5301854223) (lf 5301854223)) (node (lf 101167016476820) (lf 954868680561950784) (lf 101167016476820) (lf 101167016476820)) (node (lf 5973286937) (lf 792708305234821128) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360920) (lf 8707908131370195288106) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31337759285257) (lf 7379517368183718068248) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 950350789967396872) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 8560081960708442816524) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1062977062656868414) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 9150422816960100646942) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 950356289404665892) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1153051256911921172) (lf 7315742763) (lf 7315742763)) (lf 3539287))) (node (node (node (lf 1105927) (lf 1080950779503992862) (lf 1105927) (lf 1105927)) (node (lf 11879669903) (lf 864793389479493690) (lf 11879669903) (lf 11879669903)) (node (lf 1728659) (lf 129757338239038) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1044925280483246116) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288440841) (lf 1117002671837872200) (lf 3288440841) (lf 3288440841)) (node (lf 828762948696850582) (lf 927851480844189768) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810635) (lf 8707908112678497615880) (lf 1810635) (lf 1810635)) (node (lf 1144052310303654074) (lf 1044931877553012784) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 7969822190145161560200) (lf 9371783742546483036184) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 950356287794053132) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1098955282677465100) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 1892519) (lf 9371846796239801221150) (lf 1892519) (lf 1892519)) (node (lf 1044945627757707400) (lf 1004399485335765034) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 925805) (lf 93469226287146) (lf 925805) (lf 925805)) (lf 3211625))) (node (node (node (lf 1677795333) (lf 100066497658934) (lf 1677795333) (lf 1677795333)) (node (lf 7583834161) (lf 927843784262795322) (lf 7583834161) (lf 7583834161)) (node (lf 729111) (lf 6493884492663606050824) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 91263626346534) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243039678052057092) (lf 1080977173353726030) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515703) (lf 8855365009061525962828) (lf 1515703) (lf 1515703)) (node (lf 761941) (lf 87970325954572) (lf 761941) (lf 761941)) (node (lf 140204578889967) (lf 1153051258790969392) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10403094669) (lf 8855355973274968883224) (lf 10403094669) (lf 10403094669)) (node (lf 140750441873568) (lf 122606285127700) (lf 140750441873568) (lf 140750441873568)) (node (lf 16577847527) (lf 738668408241160206) (lf 16577847527) (lf 16577847527)) (lf 3359031)) (node (node (lf 15637733513) (lf 7084387493895012302902) (lf 15637733513) (lf 15637733513)) (node (lf 7315496973) (lf 140752455024682) (lf 7315496973) (lf 7315496973)) (node (lf 140203907735787) (lf 140749300826160) (lf 140203907735787) (lf 140203907735787)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 878301993096364056) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 900819987475267638) (lf 12550758539) (lf 12550758539)) (node (lf 999912930287337614) (lf 1062965522482430002) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946225) (lf 1062977066146562152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624270987) (lf 1144016570873266234) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 9371846814931498893376) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630359) (lf 738665109706276872) (lf 1630359) (lf 1630359)) (node (lf 66528305946681) (lf 1153022671085568042) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691241495) (lf 1144046259834699888) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399019) (lf 9372062995410194464846) (lf 34638710399019) (lf 34638710399019)) (node (lf 1876163) (lf 765688906628022284) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1062957271447273532) (lf 3285391) (lf 3285391))) (node (node (lf 8191075032088930599054) (lf 7527091324072197799966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 14966587452) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388489) (lf 6272631656766815633428) (lf 132506789388489) (lf 132506789388489)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 1144021517937393688) (lf 4630814725) (lf 4630814725)) (node (lf 7315267621) (lf 9150539923744552026166) (lf 7315267621) (lf 7315267621)) (node (lf 7584096333) (lf 127558314950716) (lf 7584096333) (lf 7584096333)) (node (lf 141303419347121) (lf 6789194542823244169252) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13892706443) (lf 1144021520621748288) (lf 13892706443) (lf 13892706443)) (node (lf 134152767963284) (lf 1080969471202164800) (lf 134152767963284) (lf 134152767963284)) (node (lf 14564368537) (lf 8781442887394336833544) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302006923448) (lf 1153051258388316202) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88520954929301) (lf 819738701508034584) (lf 88520954929301) (lf 88520954929301)) (node (lf 499771) (lf 122604673794056) (lf 499771) (lf 499771)) (node (lf 7047258149) (lf 1153018271025725452) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 8707908145663846449220) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 7600923336363444011038) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 122606552858660) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 882795697656070180) (lf 16846266603) (lf 16846266603)) (lf 3539291))) (node (node (node (lf 4764852231) (lf 1116999920575774750) (lf 4764852231) (lf 4764852231)) (node (lf 16040468623) (lf 7600959380553625829434) (lf 16040468623) (lf 16040468623)) (node (lf 102762089264516544363790356) (lf 1062977069569114216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131123) (lf 140748494700580) (lf 8121131123) (lf 8121131123))) (node (node (lf 1204243) (lf 954875276826345507) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 954873078608461896) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826971) (lf 6272532573176966791180) (lf 1826971) (lf 1826971)) (node (lf 1711434936395595836) (lf 140749300006960) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 3959676955) (lf 864774697781821464) (lf 3959676955) (lf 3959676955)) (node (lf 35738222010417) (lf 116007872462860) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369543845) (lf 8707908114877520871436) (lf 15369543845) (lf 15369543845)) (lf 3260711)) (node (node (lf 12282290311) (lf 9150503881753393463326) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 122606955495466) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 1071950180540858410) (lf 132507057873101) (lf 132507057873101)) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 1116999922186387510) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974449) (lf 954865382027067450) (lf 1974449) (lf 1974449)) (node (lf 778263) (lf 1152998479547695112) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 140748628918310) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220755) (lf 116561319559252) (lf 1220755) (lf 1220755)) (node (lf 106115288719513) (lf 9150539935839179931724) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810637) (lf 6789140486433576091660) (lf 1810637) (lf 1810637)) (node (lf 1153061708850118878) (lf 140749434224690) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14832279693) (lf 8855364980474223640600) (lf 14832279693) (lf 14832279693)) (node (lf 581699) (lf 1004399483859370004) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 765690006005432334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211577)) (node (node (lf 12416491657) (lf 7822257256844736544822) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871693) (lf 116010288382000) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058063) (lf 140749435043890) (lf 132507192058063) (lf 132507192058063)) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 878304192119652376) (lf 1597587) (lf 1597587)) (node (lf 3288686629) (lf 7822338321638029361206) (lf 3288686629) (lf 3288686629)) (node (lf 5302231113) (lf 122607895035960) (lf 5302231113) (lf 5302231113)) (node (lf 7584194665) (lf 140753461575790) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 927847087293972544) (lf 1155085) (lf 1155085)) (node (lf 16443187379) (lf 8855355995265201438784) (lf 16443187379) (lf 16443187379)) (node (lf 6510288981) (lf 1153011673687425032) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543862660726840) (lf 1062942977796046890) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282175639) (lf 6862900447727854010392) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 9150666041026793046100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 8781415867995595816972) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1071984262045827132) (lf 3178761) (lf 3178761))) (node (node (lf 999886538786652302) (lf 9150404802561591132190) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 127557510103144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 765693304540315668) (lf 15638241481) (lf 15638241481)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 878307491057238046) (lf 13221568645) (lf 13221568645)) (node (lf 4093943821) (lf 1144014369366736950) (lf 4093943821) (lf 4093943821)) (node (lf 794697) (lf 129757338239036) (lf 794697) (lf 794697)) (node (lf 1085498367919587504) (lf 8560081973902582349860) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13892837519) (lf 927851487487967304) (lf 13892837519) (lf 13892837519)) (node (lf 34638441930791) (lf 9372026958916594040896) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018828214424) (lf 74770951929864) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 1007723) (lf 8707664940288851722288) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 7084387477402337886232) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 1071972718918615048) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852564549) (lf 8707691942095406694412) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 1153051262549065832) (lf 3408159) (lf 3408159))) (node (node (lf 1351813) (lf 9150449838557864919070) (lf 1351813) (lf 1351813)) (node (lf 4899512329) (lf 140752454975524) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 765703206855852070) (lf 16040943819) (lf 16040943819)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 864791194952532022) (lf 11208302727) (lf 11208302727)) (node (lf 16040386703) (lf 9150485882748046737466) (lf 16040386703) (lf 16040386703)) (node (lf 134705007206549) (lf 1071986467847127148) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114419) (lf 8781713118765142343716) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 112163273048140) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 1080973869248675912) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 1152999579327774732) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 8560172052492199690288) (lf 2089087) (lf 2089087))) (node (node (lf 1532059) (lf 7822320290746845429784) (lf 1532059) (lf 1532059)) (node (lf 1441187619047669808) (lf 950367282910494732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274567) (lf 1153051256375050252) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 11879637157) (lf 8855392005370522796062) (lf 11879637157) (lf 11879637157)) (node (lf 13758980235) (lf 1004410480452206634) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152652) (lf 828759099197292592) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342703))) (node (node (node (lf 13490004101) (lf 878307492936286266) (lf 13490004101) (lf 13490004101)) (node (lf 11289668611578869858322) (lf 1080966172667281466) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1777875) (lf 1152999579059339272) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 792726996932493354) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441557) (lf 1117009268907638868) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 1144026463994642508) (lf 136901614297241) (lf 136901614297241)) (node (lf 778271) (lf 8560027917512914272268) (lf 778271) (lf 778271)) (node (lf 141304358904001) (lf 1062950674377441336) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 120957017735308) (lf 8855392002071987912728) (lf 120957017735308) (lf 120957017735308)) (node (lf 1613893) (lf 1044951121959649300) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 828740400788733966) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803)) (node (node (lf 15637881009) (lf 9371783759039157452854) (lf 15637881009) (lf 15637881009)) (node (lf 130306960629901) (lf 1004410480854859824) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 140749837697080) (lf 16175194319) (lf 16175194319)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p35804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4316337833f2069430e0c6900106bd43067ff835ca17f0a1c17882b2a17b161c3f650bb8cde407a808c4f9095213ac8084f9d88923e723bfc7ff0efd42e6222838108a942de01c80a88edf202c3b750b58fda1a72820c4f5208142ce3019052a0f741343f543a5874a1ea640587a908f9414e34186870a591cf61a0873d20f53e6e2248f9aa063131c81f478f889203fc25b84668e7b1cf419a90308f1b1e3c3c647c18f820cd482950b180e204d2849c4ff069a424a857c303028942b627c86730d860d24855c6e3209e141a81ecf83207941660ac9058a1531134272503d86560cb414a903ca14f024c01050a581660082851c0fd0291428635e903ea13f01c409850938d7a424c6394f59892212647ac506b8f0a1e2c40587c30e7a1f04835818ca06f40dc08787c5031a1d163c78744a13b0a1c34082d2a1370b143b8c7f10ee142663df90978fe21ce284ac67f0cf614b2849c14f207d424607c8020a007400c0c65053a0a60d6a847c7ff0ffa1b6a846c7850f16202c3e1873d0f8206342618506a0670d0c81990489fff3ffc404508b8a0a3d627a9c50502363d4a7fcc5051ff142262fd8414a10f140c7a3505ba0b61cf2842c6c70d8a14b2841c44d0d8a194a3a1c74320a60d72840c5030d921be283fc44909e6119a83ec44908cd118e1c58462a0f7045c8134dfb8a8a17726f1cdfb06ae378a83cc3d7081141de2248462a0eb1f0c3e050738b6a189c7f74f639ec604ca838c10f204d41be28185fd0ded41b61d6849aa01f1654807506b88de141a834c6030c1214b2833c65f0cc614b2832c287064d418e36083350db14186143832aa0bf17bc2fa852ca0bb12f40a4501789fa405a82dc80b0f75416628281270331405e28387bb10161cf44049016a05b13f48165019894a111480c50579e920d6c82ac7c120a71f0c3c5501b8972168435b47a3a0361e8a828c6bd1e9240fc827c7bb209b202c404504b8d02049c14382f305a5412627e867906861b8a823c7bb1e91411607e817ca0870dc4355836aa08303fc0be503f89fa19e41a686e2a07b0864296503b824e3d6281cc4c30db140de2558506a06b1b8c819c8092063202c3c2835aa05f0d1427f902d89d63fec80f87fd08da1ffc3de850681f719e41a1901e81e703ec0798020a0573de436c50298ffe1ff2813c4ff067a055c0c650258f4e1f0c40286d88f4b1fc43d25023888a127c22c90219efa3d2280fc4fd0d7a3fec371901d8ffa406e3ff880ca033116409987378f461ffc39b5017831a11ec37150158d9219f428186fd0de5404e08d8148a0231b642838f799ef21ff2807c67d0a06162429686c70bde1bc2806c11f0291402e14382d2a0131f0c3a150078d3a40163e087c30fe5400e1ad90018e7a3ffe40587849ffb047c34482d29ff71af436c4ff982363d627fbc4b309ea11927fac4f3071611922bac2e3096204d22b9c5750ae6126a7f9c6c90d121bca7f8c7f30e771f0c39d4fef8a8a177a7f6c1b71fd906f62a6862b0bb906ae0d581bc9fdb024410e41c5857e158c0e24feb8a9a178a7f4c09909c93f9e2db8fd89fcb12640a54fe38cfa1ad27f0c06309353f7e3408fdd8972169c35a41c5835607123cbc7b90f2d3f6e3a887469fb30fdc1ff84e49faf0eac1e94fd587ea13927e9c5610b053e960488fa49fa30eb40104fcf86ea114c1c346b98966126a358c6b1090a1ae23e8c7e90fa13f362da85dc9f9705a40b380208e1f1c3c0024fc982ce0caa7e3c1ad057a0a027e2c5510bb93f0e30d857e9f830ff42f14fbf8b8613927decfb30bc53eee2db85e287430de41fe83a09f730dd429f845307113ede1fc83f309c93ed639487658fee1d923e5c4df080d1d561bc83a080d301a424d47518fee1d42389c7130ea91c76287871d0f953ece2db85b909c90776296802103ba14b4010868b1f6304a416b475d8ff21d72388c7650e221ca4077476981b209fa38bc7170ed13ebe0af832a9f5b1d943fb87749f570de4025855707393ea629185dc9f4f0de40258557073d3e962dd821c8e6306b40e2471b8e361cc27d1c5bb0bb93e863a987678ff21d9a205c48705ad101620584cf08093e7e7bf81809f3b12cc7cdc4f508cd17962e2809b043917862f085130bc93e660d78055038d3e5e405873c9f2b15242d44f9380a615840e34f9182ba3e3e04d84e49f1b193c2a386689f1719bc34f8f8986be3e1e3f787f10f113db62808f6c96b72d6c5ae849a9f0b0cbc7c1c6cd0d9614b22dfcf5d033e0f560b18020879f0f5424183ce8b7b16fc2de84e49f0312ec0a54f7f82b605740104f7d8f7a161e3ff87a28b0b161c28485849ef7058c04e4f798ffe1ef27bbc5cd14753dd61f1841c9ee7140c24d86eb09c93dc61838103029511de23d84770dc53dbe28083a907b6105a7b6c3a908353dae36486f49ed30f6c2004f678a061a2436486f91ecb09741964f638e7a202c39a4f6189fe055c361818f06531b8c0a7c7430f8620420a2c14f090e0512193c32909c60c9a7afc55d0b6617b27aec12102c2067a7adc5470b513d660b281989eaf02041e84f5589620b8434e4f5383423d1a7a8c34118e53d3e30c86151e393d3624c8485010203f47a5c30702953d2627c849f09ce141a7a3c159033131ce08b818c8127023c04984e4804b0094017802918e5009667e80251931) (ReplayFast.packedGroup 6 0xea41ed860d082946c602f8206a35f1f343da85eaa35b125420e51aba17a11628d4c5e70dc1469e1a59114a34b01141ce51a388aa468689186d4a33f1fe4107519d811a02a28cdc49903311cde39b845885570aac0be519983a61a2c2bb5197807e020a8cac6890df144fe0ab913ea327016c041506d901e04443cf406380c641b287cc65521f1464635e86e0a31f11ec34e518d892a1ada8c5c2ef226d462601f80390809461e342828b0ca5461626386e2a307085c1965181812602a2818cf97209a31ce8188c72a2ff14b48bec3e10be210528bdc091064d45e635e866f0dc145de19284e4a2eb40fc83d8f54a2e705940cf51718076020a7adc5471eb645be28e8668a287048c8a15163814a458a7f8d1611fe23d528acc34d22b240fa8b6c6c322d719bc37151118caa44428b4c5bd08260f92880c2e12201459e1d48416a2cb0e047be516387be100a8b0c11105c204d28afc66f215545762a685dca2b70f7427247ef82521fba8acc811201206428abc5ff08313df6273865b1e923df422a51558f763e5c0c5504fa09e141a8a9c45722a3161c3de8506a29f0424334514d824200828a5c66f22931af437151478972169c81183d0a28b01b40985143851203828a0c553073942d61ed8414a033129432d84ef08b240642c3847b216944fe3618347065144f609080e0a27711ac7d582b68e6f1cdc0985139839609a289bc1cb05ad3ec60e88fb0a23b072c10651038e1e1ca286bc5c1043942b632d8f54a11b072c835c287059d408e24a86b4a01f072c1674f71838206fc3aa4f618d021ad2405c3a907951ffe32a86d48ff300ec01f84648fef04a43f8c06109351fbe09180208fd312f488e47e589f242323f1c4f920d516fe28285be8fc3055c86b47df82ae440a3eec6fb201d1f6627390228faf12a485647c986963d823e3c5b70bb91da60d887688f8712dc7b8418f89fe063a141c1b105050a060d88280850b06c4142427f836209fa0e3c1ad038d08560d78214870b0dd41c2438786ea0e1a1c4c37507111166222845888ab111422a46e389fa1b8a0c9c4ff0325062e27f818a832313fc0c846e589fa1b92370c4fd0dc11ba627e86e88f5f1f0c3d7472d8fd21cb23c9c7f90f251cae3fc872a8e931fe43a447638fc21d8a3cfc7f10f3d1ece3f887ee8f5b1ffc3d947ab8ffe1eaa3b0c7ff0ec11e0e40587ac8efb202c3be47158f061c523dcc7830fbd1ede3c187d68f331e0c3cc43a78f720e9a393c7b90e4d1c8e3dc87228ef31f743bc472f8fba1cba287c7f70a1d1c3e3fb870e8f6b1fdc3ec46498fca19223d9c7e30c91143e3e3850e8f631f2428744c98f6e13223d7c7b509911eb63d884c88f571ecc264447d8f5e11f23cfc7ad08f91e763d5847c874f1e741d3479b8f360e9a38ac79f074d001638a8004a26b19bc875c6c302ae43aa899c561039306b40e45131822e063627f818c88c712cc27984628dcf13f43734f558ce63d527a8c4ff1ea1441625e9104a10f068c8434ff788923fda7dcc0351f713f7e17e8fde9ed7140c7b54f758a023dd21ccc37907310e7e1bc839e8ca7113432940e1889e0382235c44908d51196224846488d3112423443e586fa0f921cdc37907350e761bc839c882f140420b43b586f60ed210ec1b7043910662808418882b140420a441b8a02106a20ec50108391be628186f88de3140c37846f58a061bd214cc1b905310676282819c9e8f14147a341978a0a065a0ccc5050331066e282819a8de7140c37946f78a061bda897c1a320b1420e34190829f4b06dc7d245e5836e17927aec5051eb944b61c78402a2571b1c36285f5201e419c358419f8a0a067a233c4b509ea1124084866508cd44a683d869ca24f044416451258a020ea424d51198a0619f488c51238f4e2012890c67d0df6446a84ec30b023e427288fc11f0295447633e830b0d661adc32f900ea237140c88cc6c90de5141e27c8506a1af043c86b511785e2434288ac4ff021e0632889cf8706b13ffe7ff835ea223038c83e510f9ffe0d62886c78506b91ce639c87f10f120d6a862c4fd0d864312404c80b09fa2024371510b8a0617f437a510985b61aca883c6c309fa0d2433c86e2a02f405c237846d0651441634082ff0d6d41e62e49078a20712a4361834b202d4406339869e88af111422b50f7a1ee0d82861c4ff218543fe0d982b0a1fb19f43594719800a1ee438c503789fe40da87dc10f026531ce27f834d18e53fce2818ff2a1f311140718458a1130ea484447a78f861e9a87bc133212e1e22231c44908c53fd62248ff4a1eb1f14879c78d06c143c624384990d653ff61438ffca1af1b0433790eaa00713fc8014ffd85e23ff23fed0d70ff9400619e810f06b6400481350efa0521e1a876c6c921bd3d9e0b28f6721cd43ae1a5832989fa0ca286cc4b121b142f685e869ca06b13f481a50e9820a0082848c10b2121439e282812702ca067a872c27906d94386344850321c1438e1ed84e4a1c33fcc36490dd0df1437e0af9060a1bb17f438650db814e0602855c4f909d61af485550d982663fc434e50d78ffe1fb286ac28705a30c9c12682cf859e126416850d38dfe0dba194c3290319434607f811f096e0522867c4d109a60caa866c4450cb6116281dc5052075432e19a835aa193038c863c15f02f9428e08f82f12145)) (q (ReplayFast.packedGroup 6 0x15442ef532381fe1192990c62b0bbd4c7e98f8ed71c8a08fc69b531fa63e395c11a8d50a63f08cc11c8d049c7f38fc74e8e4f043e3b3a71fce3f044208cc7174e3f9c7e089c742531da63a393c6a482351d9d4c7698e8d2f046633fa98ec23f047238fa986d30d1c6a348c11f8ea4a61b4c3411682271a094c369868e56a6370adc98cc0dd05314c2e98c930b1a2a08ac67c530b84624c2a98ccd4b1ca208a474f5317a62e08b411f8e30a62f34741138d009cb30c049014e3b9c764c5c72c823b1c954c5e11982371e1d38ee71d8edb04823b2a754c3191d514c5648488cb085223aa989c27b26230c041b6530f84a21bd2986cd5104523a92985c2431c554c2618d8ddaa60f01ec982c07500414c0e21c844312dd4b5e0d192d6a60312a428352818b4a4a0205dc0bb016a00821d3c3770abe0e9c3ea8580a5ff098c0e78f82a5fb011c0258464a5f713d483b5285822e19cc254834d250a49869308506a223057c0c05103804e44540c884c502aa054c028879f01de0ddc88150a58f66425c8884ff58966118c7fa865501c6429297cc1ad03620b1a97bc4f5218d4bd62c685f90c854bce3068f6aa5e312c409952ef82be05fa888c4b11eaa444409950d9a09a1b82852c67321b1041e95b81831e8e05640cd8107024a4292976c4d109a60cb2975c5a507a54ba60e78576a5cf17f437b86f5090a1a1c268846520fa154c84252e59eba4b940cf85bf09c20ec420b52e5892e049420b92e387c60082970c41b0832125c270819ea5bf12cc7fa52dd89660f4a96dc6ff06e14b66020804508c94b5e0ac817ea5ab15141044fbf843a17947df43d5a56e06740cd812507a9060e27a8f47256e05642438125033605ec232808d008a00820bcc17909a6060a969c6c10db142ce37990b30de94b462558506a59f06ac2c087b70e9d4b360ac92cb89ee05f2964c73f23694b1e26f8400a58b05940cd52c3890e125c1e8505ba0b644c2960c44312954afe12e819ea57b19e4855515189ce4542900d201070944f60b0913ca577048484552b98d3a1ff436e52b782423d1a95ac15902f94ace8038506a5631c8c3ea52af89be1bd28a6c1252299466e26984d123361bca1d2c4fb074942f632d90bca55b173436086daa55702fc0cd50bda17a1152954c157068e3d8e08b8f6322614a9e10e825d0d8e1be2952c5d50db54a7e94f92a7254a39fc11f8d0ea54f087c11a82331a294a9611382291a514a7e94f8e3919ea08b4713529fa53e33cc11c8e2aa547087c11b82331d3d4a86113822b1da14a7e111822119f14a7676a8d35045a3a2a94bc4a9252d4a6e0248754a53313042835297894612c44be456b89da11622b4c56b0ad2126a94ad293252212a425884ad12c14a4e24f84a509422582948c98109562c6a947c22704663a32946c111026544a635e91290dc54a2e337867314714a26337867312794a1e3378673147d46ae32d91aaa50b130c2608328a507128c32d84ef2355436608890d8a13719e484d880ea5030ea41e9527f8682045c3f2835aa4fb057c90a527b859e0a8410252798726041c7fb525f8b420c1492686b1092a198c1e9925f079549de17c8681249949d632d869ca4e712e42d083caa25719f4379912b0ded49c617a9202a4df0024041511d84ea4472936c095004149ae13a9204a4d30a1c1678259064d499e2dd8fc4a4631a0417c9231050e1ad416781e505614996344906ea4c719543d98f54a4c340c43dd525f807e1d5292ec37d09c9496e15786cb24b3155433452578dfe49562fe8f6aa4a742b48028f48a4a30dfc201524f85f24392926c7012035492e182836ca49317ec20a505ba0b63d22923c66f0d3549162ce86b0a487196c7f852418c1a1bda91fc567210948f624c819ea477085c0eb8020a4730be40e58275059e0db415186a7040d48de15982b7051206fc908d211004148d617682d0a4673d241a381570f763e5c8985231890e1214805522f8ee61dc4804922d901e31ca915c15706961b0c80b52298cde1a72913c1cb040d489603f8020a447164c2cf852ca4430734102521f8a9a16d4296521da00a3d5287ec6fd21f90b4614382d106d9486e3068268a4331ec43cb8384a42f002490852158d920caa909c73b0269484627b80a51f3d483e35e866f0daa1a6c30986e0a41b169c35b520b84320cb2904c0af0315481e27b84e4a40b1efc84b87bb0ede0444099813501c601b4159820d04fa070c163520384ea0db28d3c157234d3f9e1ee84f7080610040b68fe6a4031e643a746078b461ac2300c6070c0214b28ffc54f07390ed61da849aa27f045c89f51fd8d821e0a8fdc117214219e43cf880ea3f33dfc01091f7814a05ea8fad0750a0d47ce1838144a3e31ecc34e51efa34a06028f6c49507a547ae1d48414a3d301d408e91bea3cf121424c8146a3cb12640a451e3814e00828f0c4e1080d477e0228553073d4776057818ea3b712f42d183110d6d45468a88458a3b30e7c2a78406a3af067c8eac0b3017200828e9c0ab23a30f6c8ab51cf89ee3dfc0be51cd8df619f435b51cb87be47262e48408a38f19f43784295852a194a8e2c483092e052a8e1c679229147062ce852ca37f12f4188814aa37b155c3aa51bb855e3e3415b51b9893205328dbc25b042e08140df8020a28f19541bf9146a36b0d1c0ab9130a367) (q (ReplayFast.packedGroup 6 0x1b5e36b84c10db92dde2bc935296d7130426390369687072c9a7483d873e1002265cb6b107e20f426b84d5099612045a388b316ea16ec7d2836d06560a3c5a1851706f22ddc15284650bba1c043344b77907a2d1c41f8b6b16df4ebc1b54b43907a2dd45a3809111662dac9c2938304b607347d284d509ae0cac147828d0b7606dc5a18b6e96eb2dd45bb8bd704662eb25bbc22127692dd65fc8bb1044e2f3a5b5cb6b107a4eea5b5c83f107a0d9c5c34b43907a135c26a803926c6099c0488021043a0a3419549b9800e26de00880a891674ec445982330482301a459cbb104762eea41fc83d11662d1c4db883e874301142a783a0936f20f44598b4713722fe45d8822704822f3c4db8c06937320f44598b4713722ed4110823b175a26dc5dd49b9907a22cc5a38233043e4ec45eb89b7a7123e9241fc83d17ea22cc5b58b43051e0a340dc89b909ae135428289b7065a20fc048821916de00e4010807503522e1a5b7c20f040a15b40e6852d0042151c02082b696d74dec4db483f8a06141445b883f069a21825a1c9b911660abc459883d26ee2e1a4dcc8b3107a4e845c349b7976e30bc1198bfa916714145a1939f168606fc0e081b317ea20f4248848116de4d2c45989b705464e1c5c9934727862e345ba8bf917ae089461f83a116d626e25bac1b3092212045bb8bcf17d62dd411d8be507422e745ef4b77836612442408221045e2ddc6078c0707422ffc5cec453137322944dc80210d6a02340f2935904c92e4e4598b4316de20f45c9937b185e2f6c1108bfa97271244249850509020b5c0f18b92973317e42f9852c916722cc5a18b6f2696024410e85c1107a124c28284810352052c0f1939291672d0c5b7934b0122135c26a84930a0a12049e1832b27120a8c4598b93829606a2459c1bf03662fd424885030a0a12040fd86b5035201d401088b7115a20fc430928511652e362498505090206a403a814a96df4ddc5a149b789ae13542488493065e2dbc169937b185e26dc5ed4b8983960b525b7c83d17112d0e0e0883d17222e5c5a1822104762e345d085bb1f822dbc9d682a117112dbe5ce8bf5099612041778309054e0aa45b78465174a114c4dc4b8989ae1354195849109260b4c9bd8bfb189e30ba5b5cb7b188e114c61949b98a06141455a8aaf1372281c9428ab296872e445cb823916852d765f78227189520f613b8b5d107a4d946284b5d907a2e624dbc22d16b920f65fa850304ea140441e8aad085e2aea41ec27527562fd428084d709aa141441e825504a609341968b6b17ce4f1c1a5840f136d20f613a8bf509ae13542828b93274e4dec4c9832b065a0a3410b8c67107a14140d48b88907b03f42828bf5107e20f42498481029605249d9937898cf14145fa84cb09020a7414f907d13724efc18589bf2746196c63353a784ea1244249850505ae0b64178829d27792e4e13a8bf50922124c5c99389274e0b5a5c9c34d0a0228142178a0897132e4c15f8b88a757135c26a8211065a4eaa9e3c5010a0a268c0578a4aa7571244249827527553e4e150832a985709342bb4bf59f2630ac5fa53c5837206dc197538d867240ba4edc5010a0a276c21f89c498573e4c1a7827726ca30aa5c3cb91172e08cc5c34f93860e0c241a785030a0a06a49c641ad835a3e4a9e1c4d709260a3407053c19fb606aa9dfc505277b06a49d653bb98262efc1198c4aa7731f941af53b79896304c1108beea76b087c5da53b380724c129d8cc3f17f208dc5da53af82e20ada9d6c4d7099605f29d5d37b274e44da9d4cbfb189f08ec1108c4ea74f0bbc9bd4c1f83d20b5a5facbf5183d4e9687a8f48989f313c7d28bdaa747140c3834b47a7462d445ac8233168d4e8e9d18bb104722ed29d1c235047e2fe29d0c505273f0c1c0d4539d82ae44529cdc7b50f994e661a2833f134d307e5fd8c1f06ae30ba9cbc72b0e4130ae6158c50a72b140c31b8708985730ac1a88c4aa7274d8c134539180be016c132537b8a0614149bd939126de27069b589c0a7234dec28185051326283c9c7c34b13dd142e2858282a71b1c1c5d4538b85360caa9a7c49109264d3a5cccc5106d22e627afc40f1ebd4e2626b84d520c14e1604a9384a27f19e489f53878996120415082a320f94e16280850504b24cfc1025383840e4d641344c1d9fb64d725facc1d17f20d445fa5381894e2a3a9bfc4eb24554dee282937b26fb0d141a1833f13214dee281850526f627fc19e89a0a6f7140c282833b068226c29bcc4d7099606049bbc50526eb03f40d45373972e2e441ab8b92a6e3129c930536f869a0d244d1536d80a64d5a9b5c34714a94da615f8730a6cf014c0e453658a061c229b1c5010a0a4d2260ec35306aa30729b0c61b26bf15742c0535d80aa4d5a9adc055038d4d662b385010a0616d4313860ea6af158c0e35355811a03029a9c2ef244d4d4602a8561038d4d3e17682d6a69b0a9c0c0534b89ae132c0c05349811a4cfa9a3c4d709aa0a1c1975345838e4d0e2c093418f6e1d6a99fc05b01814cf625e86b6a6770ac423082aea67315442f15337834e05e299ac0bf21cd4cce2fb83af08294cc627983db0bb20e542004f7b816a3dea997c3c90a9200fc1cf532d8a8a1534357532b9a5238e41218ed0a653167435a4fc78c8e3f1a993c03f0a920f241ce53258b76) (ReplayFast.packedGroup 6 0x2c6408484f503464ad2843d12f147619cc170941b225e28ec33982e109da12c44838909034605e432d90bd1eaa0dfc3f69029210e2c94a09c6bd2825421e0d18159210e4adc0cd8487092e04940469423004150960ac8f47033602349c4542380720f32a10c18b01561072a0fc4f5096e03fc9f087f928330bec0a55411a052504a9f3c4b321490b4616893b388722ada168c2d127664f9c4f150af834e03f485753e7834e10cc9f389caa79f1a2408f82f7034e307c0a253c9886628629d9c1a701fa0c0c0a291e52766047c60fcc1f06d54ece07e9337034e0c0c0a2803909e20f9c9e484391212241c51d8b252206428458c880d0946196c2c3845507024ecc56f53c981fa4cdc0d38303028a00e427f83e7281e10e44848907147629fc339811702ae1b041a391031632111425183e90e7e1e740c983a301564f3c0be80af099e105c587510381fa440a1f4d0290b0e13c4251865b08aa0fa49e45103896e4f4482093bd1efd0b461688927220650444ce52b38cde4acaa08c9e30d1e0bb4a0884b109e2141ca0c87bca83b13d489d5419a05243b44d686c105da13c41f3941913be13d4084913b0caa504aa0cd02909e2196ca09510393c6249c27883e70962141c92987bf13be1ecc27a81091eaa1954482c30122750b4621c8985120a0bb4087868f22061c0c592866f21d60b4453f5103821e43b453f86c102ae140c27f84f107ce17842ea80a3066e352c70386db1e4e30e461d817502da1fec40283690f5e3e5c1eb818b0396139405586ed04d124164c28a3b05c219cc08784b1120a13fca0c8b25069a1af48508f6322ea203c408865b212e40248818648a837038c08492831631506651d82e10ce6043c258941b283229fc8da83470e821ecc3b8869d058a195413e83010565506e071810920322c62a0cc15f0d920cac1478a3b02be1b24195827d065a0f9ca0c844909ea3e3c0c086c902be112428184f509ca17141f280a925b218342429080a8330b84339810f0962241c4848b190cb6490c9cf8f5500da2b7c3f5876f06020b1c0e182750432488c106541589ca16f4a0a4f8f8a061b247c7832ca82f175436b54158c1a0f9293dc1cb24f5504e2ea86d4a27744ec83e43e987d21b5289dc4b3227550463819202a4d715e4935540f82be1b2419681a701fa0c0c8f2836b04a2420290dc1cb04ea486aa06cfab08d5502e0d982aea8131954a03c4b72761447617a911ca80b4e4c0218039041d500e0e09352a803070415b53ffa1f6426496853fd83a208329fdc26f06bd4e1e08790eaa6fb0d0419e89fe93634df49c389b0a7f343bc36b503fa1de0d727c5c345101211bc7c54f63822204cc7b18735098e413481f53f7866640029fac157067a430a404c66f068a0d7c8618785098e20229f9d16b098e44529f8c33f1ffe420a9f7c7fd0da94fb62c6859921094fae72092911d0d4fa6339866f141d4f9e07e93b29af3361c6b882271af14f9674a86951d694f8e1bd844b09354f868e384b722824ec29efc28d27b54f7669a845319c54f6e08c80e0a3cb12148f253d9823a01aa9ebc4d109c605ea9eac1b9036a0b529e9cecd1daa114c6d15387867a4e1a9e8c0fd238e13d425b93b10aa60e7496c8178a79f057407e8307216e05129e6d11b21ba42029e5c15b03720a642948f7ea793111427687aaa78f17fc8f551fd82ae47f27e0c4a31f814f0e344811f05f644da9dfc2b7055e193c14c483b816e3dd241cc839107600829dec11d00ee051a9dac15f20894ece04091f2a76303fc7cd53a1867e0cd49d0501f8cde0d1480f53ad89ea057c9d5c10902f94e9e2ff8f6ca7470ccc1378358a74319bc276865b203d4e7e278838121794e4e10b80a8a24713c432d838120c6448c22a5389824a036c010538786760cfc4d052ad89e24ab2953c095254d3fc62588ff0a2cb129c8b25159822e45623f4c6fb0fd14dbe1a1936ea54316ec99c5291843e4a828b0d29725213df624f8f7ca20312c4880464989624582223c4470c911eb622387ac8e2b0ddc38a479b86ee1e6a9a3c503268d2e362a98b8ca70b1af48244f7b87c63dea8b1c4f722c542262819088834b046c0d250838d860cfc8b55017851e420a623c6bd068a405a3c0c31d0f021dfc804880d188d4b8e20d841907624b8a9c1c159034205f25d0c287038206fc5d0537b84f64de637f836c834b069484546f58d0e1a0c842905f0de91ae622486b8a2d33e5c27f86c1204e055c23a8782812f112427a84e5012e45a29bbc6892015404e0d09012a6cb0adc157864f0cd14d661bc934b89ea0424232534788960dec25e867d0935378e6f1835106a6377a86cd0d90f754c8e25584a511ed238e2ea85cf11c549ce181836aa3bb203481486d4a38f13d45ef51c1861e19f437e933ca3430de45ef50fd8d9e13927e0c65b1725319e18784bd21f9314607e8178989f138c0be4c4782ae303e1a58bff8dc62fee23d818c97df06ec9858241262d2fae25d837906f616947ab4be58a06112c1bd8bb58d122ed245fc34b23b922e645c8421086622fa45cc8d5084e22e25efc4b726452f6e1bc837b24e52eee27a8464976f12f4225837b0d022ed608f849a97630c3c82e4bad824e0b5a5d2c2e325e12e8616781d103a63f2c7c1832a973b1bec8e34b9389de468422c4b8d88c20e7a36ec5912381)))) (q (q (ReplayFast.packedGroup 6 0x2624850880d0b0e0424783d297219a25f25bbc4ff1292055c360810912fa0fa4964479b822e19cc07182e125061e6c08492f1212e48b492b8b1c90070d347b1479b8ce6038c1709283096204249548a76872310e41c84737a7de1a72206c09101510e4612582d1072224dc3cd80e3081a25240af8109050e25f419586bb12e9103627f815706961b0c8b5880d02122dda1c8c24b05a20e4492b824b05a2041407b81090722057c08784b101c613c420687371e0e28cc143832710060b3a783c6bd12eb17547e04803836e23dc91d47378962103451f890f121a2c74143865b06560b3c39b86cb0d9a074c13d8ba100da01c4296820f0b3e2b8a1c8c0e302120e4437f94131466406413c82db06d90e4607b810909e2043c25880e3072227e453b865b20321cdc9d3807114b50e461c884f1021e12c4401834b1e0e4e9c58e8ae30cb601c439b439189e212c41c887e10d82055c27f8b1d07d21cfc9ce48038fc21e8e80c8b1c881b0b6c1769287235628ca1c8ca8314ee452c3d190cc84970b4421c824b07222494206880324ae279a401c6bd07ce25d4180880292eb13c47848f54881b26ac206908713cd10360889107069250321c8c24b08720b441c8840d24ae2624339830104f242844078771101a40a435e834d09e2045c8ac80ab015e25d42ff826903860b2c13e85d50ffe0aca206d2570819503640783012835350627a8b119f3a5032206d31305c2045c339840d069a4284407877128360b141b3827d219e431a206c2e10d1e09e42068367162213d48678175163a0a3c32d85d50146350469f8ec78a9a19a2588c2e10962057c1f38181162244ec58e865b248603547634b118caa3fc4036807115c61694a1e440da18e4bdc26784f105c212c408b84ff0ce62c742ea84450cb64e7c7aa8ae30fd61fb47cb87a920521b54263818b278e1034588522d8e8248b2a0dc2e10ce61ecc3b88f55058a504632a827d05654dee7528e8d046638d21c8c391129244fc4c481570dfe1b04414882d09fe46d439f92e716ef0fa44be4905876210721c8c3e70722421c54186bd22ea195432d8a7709ea24121c8cb77227e0e425bbc6ff068e0cdc7894391868e045c17084b109e219cc1f385d5066e50ec95c87fb0caa196c3b78b1d058a13d47ce846b04fa3eac15a424b88720b441f383911336509c12548038caa196ca0e89dc8ec72ddc34d424b85da4dec4f3866f13561b04278868f0baa0cdca1d80a30ff6200c3be904d0ec61b842f382791686072c167826904c609f410885e5012a0c84125821d02a206ec28985bb0b864d9461d8ff789ea13921c8c439072224dc16883e7284e25247fb89890dfe1a2437b85fb223b10944ba4ff78d8213c41a5943522953fae81494288f37504c4c4439188720b441c8879a9e0f28fc94390ea8f371e6c37a4e978d7a51248a5479b8f361f84a09843515c51e6e1f39427086a296a37ac435142d1326278879a872310e416883e70722132432a865b1f3a28cc17694271d2e29dc3f08b1c89931bd426482ed2872043c258911d0b4a5154402873b283604d274bc6ff0d124de437b8f0304a218ac613ce97045e3c1a264c4f113f21f843608a3f0dfe3fac18089f902ae13fc61384c90e8a51327f5c3d707b2422451546f587ce509c180886f10e213c425886f5147e4a1c35e8f6d8d3a3c26a0887ec8deb1bfc9bc911b1ed63c243178485092a1bd42a983ca872310e416882db0722195432d8f9d056628cc143828928264e9a1c8c43905a23faca1f943928264e9c2598f9d1fee0e449ac866105b6504ca1c810f223a055c3f0890d28aa1fec7cb818b015602bc5888b991ed95156278943aa74f0b6c08784ff223a055c3f086c1163a0fa439f818b015602bc9d38b10a23b223c446827b0b4a4d4c88e81cb038206fc03c82cf00420a2c5cc826328a70254134543f85b613c427f887110de27e4a26827b02ae1f84360873f147e40a41f486d5146617247ce8ff707221984a1f4feb85b610e416883e702be509c438886f04f616949bc8a3f250e3fac27a8f9d1fee0e440c0866117324bfea0292fe9fd728cc222810f10de21c416d84f1096213fc7f582b7056607040df828f051a2e649e487fb0f5210941d18a2b28a320ec20d944f817a00827f5ca3309e23fac3fd93c89fd71af482686e10bce16941f3842514564f1c31f83e11fd551364fc937b234e28fa9f3c4f527cd512e28a82988f374074a1d456b89ea11aa1c1c4450ad611543d480d9070601642b280e90e561e6aa24d4111019511e8da894ea36346c410754458396098aa21d2d92725510637a906ea87f1bfc82f86408817121420551b1a362020aa1ec20f037e0a8c8bdd17b015150ee3609428a873056c8a152ffa5fe0cb2a1bd029279150d680e9428a867196ca18c6c1285f0cdc80853e5a7ca3abaa16c34b22d950ae13c836aa8530cdc952542785da508e0af8287219e0c9c1578181256b024495a541b80da4472a09c6ff24c94f2632d9412a76709e41b8508786024dea168c2d11ea6421a95ac0430151421e16893b3225e421c95a898514762b7c25882e1279244bc51d867328354f268978a3b0ce6068c0ac939f27922c6295ad427256a0424a115427a56a068c0ac817d09ea508e21f8ad8a79313d40be52b5886644bc9e4925312c5421e21c8985210e) (ReplayFast.packedGroup 6 0x52de07e94a68d7303f435c91c6a96b112489294b3884a2a9aa58c39b086a2a42a57c4f5096e4f843fc814aa95b1a2484054ab89ea12dc07f93e10ff2506235cc503023e1a2417886b9078e3e02a54d49f13f1529e08f808105f63e0280fc339203d529640694a3a0524a9627883392549528619c8f1aa93f13c48315123895a448c58e5419823e50627c5c26d1f1115ee139857b1f1552763c2826d06bd431619990c4a3e319bc84190eb101e11bc8f84f899f121a72a4dc335067a418c877835aa9331b247c7832d292f17141f254959f061392a48c65b09e25244a49880d0b0e0fac22a5493868a452aa48c34523b9523e2ea86c1066a0cf427886db100e52363c6948b84da0d729fcc26d27f130366228c0d04763182a44c65b14714fe619c85d527f20d827e8c37b1fa1521e81486d6a9070a1ca415485a052505e19c9416a9070bbc159517b850e45eaa3ec2ef211951de1778fb0a8a313b485c54458a9e15141e5542b8f120d7a9dec3a928a12e965d2873ea7471bb427244c98b4a18fa109c21f1cad054e35e86c114a9015e02b815302aa0016002872f01d1064e27881930736084c4ab83390baa132449b82df11570d0408b88aa89930a1c87689890cde0d1435e91dd206a132432a82db05654ae633982df0d39409649b82df0e7a25222d4c5450b511326071810912fa3c1c32d902486b30b7c08b90028327084c1cd895712924f44264833302ae1b04a2a87fb100e3e5c3b7877d0f1a0c7c18e821104fa4ae449b867305be045c16493a306b2064c0e1898504d602ac2fe8264a5734ae416d900ea5730ccc9d18359130a09ac2fe94448993084c4a4839b12ae26242649082974b40a4a2a428585c61ecc84b877122023d545d28575058a0b2432380d9050925d61a28341147d1cee19e947c850b0a147d081ac842712c410982e30e7625d41cd868f067a0d141a089f9147e21bc438815f0d924f34278832d090a19ac341868704320ce42ea92b90a5a196c519939f82121c7239dc73b04260b8c4ba473b8e76084a9b2c4d127791cee171839b0d1e1cec87687070672423e1778f028e7713c419e82e3021e1a3ca3f888f111a0ce434485d50f5e1aec36d8805100e1cec3c6857506c201b4135826f14fe0bbc0e593ed04193fae15b854d26c93db632d86d892eb043c455c33906b6400c3c384c32905229e3c384c7211d200608780e302124bc439a8f97273a1dce80c8a7684270e6c10982e114120b6c846839b04260b8450481850d1e293c36087e115761a243d784d109c606a40be80e3021225d455743d989c20602109c10f07360f9c1ec8a090ce6084c52788a70ee62aec35e9477115645d23b9c15f141219cc45688a90d1e1b249e6927d065a121424a86830d0e09f410c852d058a20043b980e30e764bc2455c27d1fd5229e1cd83d91412084c527815f115a22a4347834d15761b2493e93cd065a0a3c24284950d0e0864296880101c6042480c8aae9003282433984f1115a22a4258871d155e490c85e939f00da0dfc548922307a11c763338f9a842719cc278839b1156229c08784b102ae1b041a383370baa50ec95c87fb1002196432b8f970ede1df43d9819305920c7c880856104261c743ad8f9887b30e6c27884b107ce0f6414390ed157619bc35e8f6d1fd7195432d8aaf0212350415a43d9873613c452786c107b24e747f5873ea1bb038c084901928551ebe37990dd0df10f661cd8a4f0fc22aec360815709e2043c258943b0ff620144008f970e761ecc0c58133026a02ac07187af07ae0f64553860d083a01c41d48a908f5f0e6c527815709fe1ebc222847328561a7434f86551f3a0f0c5485483898e175484747198e321d621d9c3b30aed4fce7cb904d27e552060ae84e4a8ff51fc5278345150551fe19e834b157551f61a089f89e1309dc2fe8f08a8971344627542b955e0cf453b53d192ae0cf44a453bd89c6060292bc2e327ed43f6294852506fa43f21cdd25707364bde0d3830306dd0e6e92b83030736495c0d383e70d1e03f4857933725ee1c0ca0793cf06d64f440f993bca7a300e400c80a8a77b4d94a2582aea5ef495c0d3942aa22f047c16b5103823200821f4c4ff02ae1b041f4439ba4ae069c07f92f709ea468425b91c707ce440c1f3839b24ad440e93c93bd20820c0c88b9103279606cc99d439b834e4f421ccc39b07323eac01f8549041d51ee1d88020a8f301042065477a45e0d34162531ba6360ac2a3ac045030147be27a846b1f3a46ac8f75473a36201e4107547189ea042489d546f8a221a32a36c16f09c951ae1d686b8a8d316ec10e5467a8ce0d2c1a38a3ea8cf2a0c1a689f8a8cb18442f0546389464332a30c2e11471517e1f385e0a8bb057ca2dc6c9065951663069080a8af1e5c3a681aaa1ab43541b5544d890a121c16954498c9a1b3aa1fc3ad00f20f42a1ec77d0639477635e91dca86b144c2918668a853128c258897ea84f0c04a0ec27506d5503601c840ca7df154c0228754a413043c90453d7846639829d3c6890ded47768ee914aa55312042725257869e061421d824aa477140c2f2809109ca1b1c10e51fd839609828d5c54d0a9e11aa7b1c33712913c2634486f90d8e4f5c0e58fed04c52dde27f91fc8f37128c2568ad687230eb41e9424b88720e4412582d101c613c43cd8b7724ae)) (q (ReplayFast.packedGroup 6 0x1cec17193f713f20ce41ad83950f113c1e4158f07022a24b2783c4a922461eec7cb80571ea252740a88c4f89ea4eaa415c4a922460b8c413d0f30f89200619c873d84da0d821cac10f0e790016a5c834f0d1e0014171839510021c1ca48480185c612c489187bf212e209c87d4395872a0b8c9fb834f00c62a0c53288011056440a400d0dd100120ae27192ca872b1a3ca5b834f2981022e333839508d50016a5c8fb5000a12a42759123022a1ef44a7808b0b0e20aa002c005131120aea31882781c6512c88141158952448c3e2878d0f7a40a43dd877d09d6055c19e83352969022e4a384f50212313c8814005869e2524415882727a2055c784929712fa13bc32d90630ff620147cb91690f4e409c0c78f0708aa044c08a808b006a0012784c1091e113ed615c94b906260a1ca618ff31bee262425484eb22461ef42c394bd1efa518c01a8fb4a9870d3c34794c18e0e52fe3649102a97b4eb44c15487a90e1ef2a5dc057126152e6347834f0e1a52de19c8e0ca96b1b0418f835d2963089436d52f984e60d7202bc65b09de128c22284ff0ce60b7c1a08117257242f494187eb06ea00d47cb876f0f523d440c892f900ad3ed606c827f1f6a03a2806c2f12019407e277865b203d22fe0ab88bea957524c409878d29530d14a50c339291543ce19c826d21e5527649a8809128d526619c8b9487cb024c1f2549185de37fa3a1c0e3250506363a1818ca91f41a48ca54758396514634482d6a31f41a484043298f76463c194541f8952448a9fcc0e327eb13bca3153e18716471a9c7c48909c94a1e2779062a07f0cd4360903f0db1415682a9122a3e314b42eb83dd23bb08642e351b786824ae47c3835aa31f130c28350078cd61a244fc84a9200e448e2758506a20717f48ca47f5a1e61fd2861c431088225727c5c963085625da7bbc46f231d3b0e306919491570d14855473d8ce60d0414246f5867a432a34bc6292101180625482df24fd0e6e8e393e101fe00fc0a24383869a4e3a0c9c3811f11018e0c9806307360e0c32a94070c021a5c16f93c314651a5e300819307061954a03869714ee523c031469783260e0c32a94070c02018c34b88aa8c03196c1c1c0631eee0e0c37a839b2786064a1c1c063032618041c182df1d860e0c16d819300c6180416f808101fa3e04086873d13f2409c39f902929511cf60c9838305b6018c30082df010203f47c08119023a3d3443788710736057c39e4f89894613b422a473d8d9242041968251236d0e0e300806303263e2c1c18ec30caa501c32d873c9d871954a03865b14650e0e1c1826d00c51cf639e8a768707064c0968063076e18047c5873b22060e0c08b867307360d7c8618ec30f0a0544446888f14ee10947cb876f010249e407f8a6f03220b2416283a90c1a20ec05581c304fa3e221c1c1170ce613fc25184ed0d3a1fac3f68f970ede161c1c18190a20727e41368ec29f17064c300839b00c63e2c1a090bf0ede527285fc1170ce60b1413e927c9f171b240af887110de020407e93df1e9a0c1c19690811f02094408e91b69f134f649ed8020915722ac5194f058e3a414a761cec308de4fd2761c33d1f111a5e1cd8ffd032515eea4c84e48737018c1cd857b15061a5c51f880985be1cf234bcf0503260f9c08f941f1e0a15ec571839b1506448c031457b87363c142bd843514b644fc50b457b886a0f9c0c98f05023e15ec16d869700c60e6c52d93a115ad1a5e07f94ae8af70e6c782806303261a5c32a940705e220242bd90c514ed15ee031857b1e0a0e6c0c98655280e0f9c1c0826d27e229fc13b83991d8520268628a5a8d2f19bc1cd8f0500c6064c1f391f114b612b434e94ab0fda29dc2c3945087373c1403181930d2e2b8c1cd88090caa501c8814809947e0b7c4ba9287095a3e2a1cdcf050d2e2b8c031819307360f9c34790bf10120b6ca5580fd050e2c7415783811f561c1ca504809a7f2018a34bc15f1e0a018c0c983e710121a5c16f8a17095a51ac8ee46979012018c1a2815f1e0a064ca3a8655280e1a5aa3ac063068a19bc0c983e728d61e6c34e87eb0fda1ecc8268587245a1b8c5198a17098242e2a35d1c727c213d407f94749013202416d819307ce4ec607e9422a59334dc65c80c31af920260c990bf00c60d141368808a50302049404f89a7ea11ec7c448098cde20242378f889e0b064c25d80630c0225d4782865527621a5c881c65b16391a5e88182df0d2e4776a488a32a2071af4a49865b102628cc3c69159019a0d7a782c0630c023c1451f8f7785be4fe2782c0630c0225d40c984bb1e0a0b7c27891dd084a02047bb928114553c16031860112ea1a3c1cd870703260c1c78250bf8caa3a5e07e90be8c0352dc0c9438385920b14057838280c7064c1cd8063149e52c474b868f1e9a4f32031c39b032652c4a5c8a091d2e018c55783e92591018e28180fd097622b4454844909ea4ec493c871d00c6293c0af86c922224f7c27280930042047403b946b1f02414c14f85c5065d018e25d93b10cc2195407e871d24f2112428184f1115a22a436091b5084a1cfc55390290752180436a85cd156e42241f083e30836414c031910329693a5e1cd94b9141213c455d90a1101a40a474b93c9155d3a5e1cd94b914122aec1a68193296212ec27893b10caa3a5aa5cc1932962) (q (ReplayFast.packedGroup 6 0x504c2af47638caa0a8c3b154c787b6531aa73c935250a260aa70c0350f260e12945c369041d49ae3df928b0caa1ecca4482e124d5513e1fb8414a4f702dca27514581c6451493d455f8d1e157ca6fc7031cb1511e9429446a9b7251ca168982a99b13dc270816d081149469289285236a29f2928c9f7234e28e28d8c4f701c605c492884568abf53340af86c9065a069ca6d844329be13dc987834f030a092c25491230f7e1ecc3de85870f7649f428184ff21da24e408b867329c2539c34d8579077225fca7194c102120a8c05392df23610ee627584a9088a43347be87a9006a14d42af83b929db16041c294e98f261f3aa70c6550cb6538c4bf47b18e361ec2a6dc4a922461efc3d994cd034e0d3c0c294e129b63d54221824b21da288aa73c2db06ce1a7433586f2a9b753840d3834f030a195432d84430496536c57a54e18952448c3df87b3299a057c364850309ee5384a7394e91eaa110c51a844909ca0f6ca75c42f145953a6a66815f0d920cb498794e729c212a489185030caa110c3df87b329c628d433982e1220248161809204a9cf538425491230f7e1ecc856844329cd4c3e1b4930ea9cf10bc21f8a2d23662862935d101060249aaa72c4f52981538e27b815f089253040848fd508d5538687694cca9bb1fbc16b54cd834e5334a6e9302a9bf0d3c0c2824b12dd537608794dd02ae537ca6681a7069e12a40c291231e0e1eec1a38f97031602ac221824b2436288aa1cc0f7287153760d394cd29b951c6531947105ea27caa6fd4cd034e0d3c0c28443049610bc57754dd869e0614221824b14cd536e1809470a99b110ca6654d9a2020b84902c5792409535e084846aa99f0b6ca3a54cd834e10bc21f94cd14e246cc52e54cd8952055ca6683db0c1a535420c89630156043c8aad1552245533625489772246533ca6654d587b647aaa69c36929a31a240e58269254e098aa67c1570f761df47cb810f031602ac36082f504ea072c167826104fa084419b8320a99b1efc3d987bb1f2e53344a589fb215a10fc1708a791fea2972a66c157236a24e49048a2ca997140499990a8a92b4cc4a4a54c987b64ccc28083a922fa42a42ec838d1ed142a62968f832151531e27b838b25be05c420154c5a98612542fd86f6a9870f6c92454c182124442a5ec4f708aa11641bf80e307b30f6420154bb8526038239dc3070e75429e246811d214d52e63068aa4a37312148dc51839f96460c01054b5941646d4528549d8a9e1d52a4dc2d1153d52460af93c4a6d70e0c9b58a0ea88b08ac6e6543d85be0b8c49b4b8d80922e328fac7e306b91e8e3d18dee8f731ee43ad514188ca450483e4167a3ea1e2a07ac0f502cd4ffe08b834103214f7e3a481aaa6fb0d149be53d1867a0d1453053b586a20d546f053aba1223e72978c0ab1edd49d66f18e00a3f306e40db8326a3ef089c6ed45a98b5215148b451d98a9e17728dbc3471e0d45a628d85dca1f743ec21e842714e143ee52b842d14b9437686e843d084e2c2286ecad9085a2b3281bc0fd266d1fce81b87f2a17f201481bd075283d4096270817ea00f149c2ee5003866e1b6a7f0c0671fc13ed62968f518cc2461a783c4eb206d1cde33786bd217a0fac39b4d9589d64ffa486ca01236a291a437c2ef28e9202602d80208ffb128c93a47e7894613bc32d92b90ffa418a3d1c3571c19059e0b393de8ed74764201473b80f604040a246f58a1e1f9a002c34f0d1e001436f8682873713bc02bc65b20c5001600280fd0ed60e6c002812d0dea1e8c02b873b00c61ebc57947a380c61ebc510473b800a0e6c3b593ad0deb1cec37a82db05be0514437887113f201ec03a806302ae0cd43608f7f144213dc0bd80a504da00841ae93db0f0a09f4a1e46f5825a1bd43d184ef0cb6015ca4d89f88f4728cc4048a768deb1cec3d18157066a1bd48018789280e1ecc32a8f768f4727e403191c7280e29941c5865514b612b47da476b873600143d1890f121a0bc407e80632872051457f807b00ea1daa3d1d3c300091dae0108f7f1e0d0e6e002834f0d1e1dac34180fd07360d3c3d147af89ee4ed23d1c68f279a0c1c8f2439b822a03f41cd82db05be05140408601887e27c21cdc39b06720d3c347860113ee196ca2590070f5d0e6e25b87a305b60b7c0a2814910ba216c0408119023a01ec27a91f907351e8e19c84b70c02217442d94070e3a195433090692896401c37c476b800a0d3c34782b9022a1e8c7fe82870e0e37dc09680eb01fa3652075c76901b21dac38d80eb01d200d47be47a3822a001417887a3112e226407e90a32872051425d807b00ea29847bf8021086629ac783c4f723ed1e8e07e834f0d1e512c1cac6890f5d00160028f07072a42fc1718f51147e40949d680e30f4542fe49b8057275a25f27a8c10f05c6018c7a88341204a038c97887350ede42fa812c063275a12c417190c709ee2bcc32d8fb5867246da7a8d3ad1466288480c84f721910e561ca84a922461ef42c384eb1e0e00149d68f09126a518c07190c709ee10e4a5d4f09867218021cacf07000a0d3c34783950d071c1ca5b43958952448c3df909705c643ec07190c709ee1b240af93c5275a1ecc189834f0d1e4f341ca8485092a19ac3418687065a1a7410c865b10da287c19c85d50a5a10cc703944514293c1e0028f07204a) (ReplayFast.packedGroup 6 0x4f344f7815716ee062c1eb80ab015e455c50243b989ee11247ea91c6849706140c381a9049618441f384a909fe13ac89187bd0f7e161c3d983b90ec60454784871d13ee43347be865b006a1a6c29a908702262054074471d9e12045425491230f764134a4989ff10ba216c07e84b7280e1c7432a866120be205e25491230f764134a4989ff0672404435d842f13ea1be424a94c28ec712a489187bb1f2e03f430883e709fe1d8c08b9087236a293496f843f12191d8e4f786c10ec6474c50347638d82501c32a942e877312a489187c50f1a06140c381a901fa092c27b80f5222220fc05280a70772157c4008f0907ce1d8c0898817021a0b6c8a2881981023e0240bc4a922461efc3d987bd0b0e13ac8668f7d0cb600d434d80e90a6a205639987990f070ef41c2476385b618441f384ff210e21ac4369145004216c6040811d1f01157e0af84f70892471ca0383f50caa139435d8447867240421dcc187030a06a4125861107ce1a3c27f83b9022e4a148438447156a4f3424a94c308eb10bc552444782be03f441f84f7222212a489187bf0f661a3c22484b7238e501c8d0871d07ea0ff432a84e50d361b2436685790e0e22d485485f90c750ee607e84a922461efc3d987bd0b0e1eec2758447140e43347be865b006a1a7434d83b9022603a438d877b05c90ee630883e709fe0ee2223d2df05eb10fc500424b830e061409681a8830f069c2af8611106a0bd40c3834f030a092c9428931095213ac891922b0f7a250c2c382ed12f6508c4b580e32199061e17a88350abe069c40a8865102e1d8c0898475250a19bc25484ff09d6448c35e90ab24561eec3de87bf20ea061c40c881d128e41342c390290f661e0c8668f7d0cb61b842d884468ec70424a1c82ed0cde12a4275912324561efc40d881f0f6609e43b18888902f19bc254913509d6448c35e82790f761ef43df904d20521ecc37085e71132205c4a34865834e157c41a82f528fa2056942866f0dbe12a427591230d7a48ac3dd892d209a1b8413c85e71029111e07580350daa1a6c22380e90a6215743d8481590ca2054a7348658952448c3df87b30f7a40a427588178cb61b5434d85c90af218fa40ac15f102a205c27b926b085e24ca17ac835034e157c17a810f226a4a14337834f030a184412584a909fe21948749123210e1efca3882790f660bb43b150e9869e0614308824b28fa21924bdc2ed0212508a432c10f226a4a143378611095213fc433886513e6448c35e908702be1eec3df8a1f209a1ecc27a82790dc2179c08494c1060244ec32a86670d3615e497f42f589ee20d433781a7069e06142af8611049612a417a815f12f643a489186bd0f7641348fc86e10bce48440849204a42349ac1bd90b4a40b4b7c942843f085e284a874c10f0cde4a1430884ff210e43a48a2c43f142943a6435886d02be13dca64842f145125ee41a81a70abe51f417a4601842e43a217ac10f226a4a14337834f030a184412584ff05ea421c4fb810925be180217ac10f0cde0d3c0c28611049612a427f91230d7a421c3dd87bf1f2e41343d990970dc2179c17a866f113312a489187bf0f66226249ac3db08312266084943905da13dc13c876308d60adc0d9837911111d8e0e58763059d222627b907f08d61214243839705ae075c90842f5821e13dc89a866f0952221c444827b05ea2d0c0e59145059e09a413187630156025491b818b1f6205442458fbe906b22640d3834f030a157c308824b095220d44b986ff22461eec7cb9413126246d42fe8f6b128520d644c81a7069e06142af8611049612a427f84f7126a20dc41a91230f763e5c9029289127a045ca23815f210e539c935842f12f549ae224850107b64ccca4a50878952448c3df87b30f7a161c3dd865b210d481644c81a7126a49ac90250e38a02438a935c1a7106a20dc17681d2a40b12a489187bb209a253ca1994db02124b7c21f8966a3a7196ca1749358abe1bfc92a94ef034e157c37f94c5095224d408491230f763e5c8e98945885e25128e9c6ff236a205c40a92e6926b53bc0d3855f030a0d3c308824b095213fc89187bb0f7a1efc7cb85870f6624d432d9431125a045c339908787721a6a49ac935236a251a613cc271e053fd68e9818a91cb0f6c9e34899a10e043c0d3834f030a157c308824b095222644728a27087e0b84929912315964f9c57c48e5a10e226425491230f7a161c7fa87bf0f66157c13c88e524d64b7ca01867305c23d5488086552409500e21f8a1ca4d712a489187bf0f66500c929926b1ea9500e0af84f710f221ec51c8f7d06fe10bc51892518a020f6c9998f690bb2175c8544ff589d612a407181091b2a4334a3048e59132421c2af810f0952448c3dd8f9711ca27fc21f82e124a629847fa925091cb055c8da818b015602bc8e88a30913351f4176855f04f20db4843810f034e0d3c0c28611049612a444c8a6b11ca239c0ab94f122452266176855f04f20db4a1c9087021e12a427b91230f761efc7cb909729e6062c0a881571132225ca019145030202940538021017a53d62178a74a9e702ac05781cb059e09a40dc85ff11ea500aa78c7bb1f2e062c055940283a70a1c167815f065613dc5d081d305620abc7c1854d02e21f2aa01c1cb059e09a4145862d28062e62843d0870abd4f9e9f387bea9df))))) (q (q (q (ReplayFast.packedGroup 6 0x40a41898aa309d61b042e683e90daa50243fb43d78952448c3dd8f970f7a0f5c8da902909d650ec3608a030d72474c54d43d78952448c3dd904d285a3e5c8da87bd06263d5c45b8aa3141e10bc1f4811f28720bc455687f70bfe52bc93c93bc81d706140c381a9000603ac28783d70d1e1c3478487ad0bc2175419c8f268f5b4f0c2218a2287af12a48918f090f764134a4987ad1016457c1eb480b8952448c3dd904d29263c2421b8a428f5b29ac8af8a268a1f110ca4d40eb830a061c0d4800301d6143c9e187ac8d730bc408f86b9295d1eb628787ad1e1210e44f947ad8d1e057c9e686c901ea4f1419682170932121425491231e121f143c6843910ce200416d93070295143e287915f0952448c3dd904d292610e4535463d85be0d041af450f8952448c78487bb209a524c21c8a2681d706140c381a9000603ac31e880b0dbe440c876850f09be29248b28a4721121eb2405c63d030e000c0c281a901d643a40c380030d1e4f343358611087213fc5018a9b022e421a31ec187000606140d480eb0952448c3de90290f76413431e87f714aa292427593c88c7b061c0018185035203ac25491230f7e1ecc3de902922be4fa48a291571efa196c8b2837f0d3644ec2bc84bb101613a49e4863ca2bf0bc4a115157940e4a1455a514595464a14501513b94024a1454b40eb896e03ac87484f502be1b248889443065903ae254912301d643a621c8a4881d712dc27a911125b245ec27a84b722224b643df87b3107e501c33086550cce468422484a927d21a7416d807d1732460436684a90f7e1ecc9f4869b0af21a3c38385e301d543361ef809ca007112c92e41bb845a3a32001c1870376000c0c293c3035123463e288998f1a52821ebc3d7150d04e609c820c87af10f446842938952457a001c2931132000c0dd83d72006195474b90cca0070a4c0dd800311320f5c34790790952448c3de90290b0e13dc08a8a7d102e0dfc19c86d7085e17247b49002a19b045432d8a7ca0f30bc407e90df1d2e0a1c92d505fa4b20aba468d4a714c10a4e0dd889900060a4c46883d7087a04545438b7785e250e48e3839706f203fc25b84f729820a1c052933b03662dda468d3e107ae110c57342938006226407f93e1280e471c1bc81bb07ae23442a984f70526417c213900307b64ccc20385d705e2198403e852ca0bf0a4c001889927c2501c8e3837903760f5c468839702da029421390030a020ee4a1c86610d9e149ca3d917ca007045453a429389ee530444c81bb014a03fc0af8293238e0e5c1bc84b723f22dda468c4f711a20454530815f24d610bc56a4f81885e2a327bcc43f08862a4a5bbcb7700413dce7928ea3044a3b527abc8b5285a21f217dc11f05f62e225bbc075283127d62758ffa92f70bec80547f7956a50b452647ad885e292a149c29327b51e56a6681808c7b10bc556450f949a43b455a447383ae41aa001c43f00050f1e34d86d503a715e42e480eb84ee18f203ec1b92815000e2549123000601f43de9029121901f600187bf0f661ef481487bb209a22640dd8187095203ac275807c81d703f427b9111294e291a03ec2f1023e03f4a1c80a5014e143c8768e9700fa195490740038376226417880fd2872061c075800280fb074c54b807d1f0103ae3dd904d285a047c27b80eb08e61e5455888a3114a2a3c55a84bb1f0201dc03e910324ca00847bf84db09be3dcc1e391628f2b1b0427587bd20521eec222865b1efa2ddc36a837f20f111ce08f84f7089212dc8e392df2342052c1cb889b152e140c34487f71f3d03ae360811f014a029c0e983370d1240449ea86550cb6501c45280eb151d000e0dd8899030e1ef407e84f70d1e25ec001911108e62932001c68f12f60bc408f80fd025a50e405280a70006074c9bb850f90fe21f40758a4683a72a5c45a88b701d73e0403b8020800713ac3df87b30f7a40a42c387bb209a0ae41f384a90cde1af437081d328c6196c7be80eb0d361b541ba80350a761eb42ae85cb070a1e443ca850f0e5e000c07441d3914622940e98a4c92f70bc408f80fd09ee12dc8e392df02962a4c52390ed050e4444383933b07fa07cc0fd8644921b13ac38e447389ce161c254865b297906ee2398f0908e606ec0c3889908862432499c4bb1ead20761ed881c921b4a14339811707ce12a427f8abf121a421c558490d8a0603f427b91230f763e5ca5a815f22221b241dc4899830e06140d448898d822196275912310bb3de436d48358e5e1e5240bc4e708a92056227844d053111ce0c381bb030a06a4239881508e6110c40b481f86720d7240ec4e509161bca40bc11513f520562548a0b13de13ac89187638f7a40a438ec6c10b9e400a2afd3c5231d11ce41f84f702be1a3c12583d708e61954a0394890d92157a239c24b07ae12a4239868f107e1b240af84f70abf157c27283db0d23110ca75455f89164f32239ca4322460ce42e7948687af12a433788aa8497110c50542478666522a0ddc185030e06a412584a922460f5c08a81bb0ce619bc4ff84a922461f143c688010d2217f440b41bb97ea03f427b91110abe12a489187c50f1a200407e9111013e057c33582db0d221a4c25491230f7a1d84347833904da404435d832d0422091c0dd91bb1e424f3438343d78f763e5c275867308e611ec335868f27d2) (ReplayFast.packedGroup 6 0x3ac0ab843f1436424c57445f180ee000c217824a85eb043c4c7424b94e64dfc58b40eb929a27f440c8a8880ef01dc87680770be2000c07581a704960bd43f2c67d28b117c603b800301d6069c12582f50be21a4422187e4903b03f488847e58682045c217846729422c2424f87e48be301dc364800301d6069c12582f50cfa10bc37c860d08862aa217ac70d0d92057c27b842f10be0bd440e8117068217c445a8b0a903b3fcc364850302be13dc40e8a2e90bf1c343648aab0be3438c245911a849701dc890824b00ee1b240758003220613dc0af86c9077210bc17a8a2f11fa0d0446843b98bf6202a17ac6c90a06057c27b80ff07724442125c0772242000c07581a709ee057c03b86c924b610bc555407781d6000c0d3807705ea092c84e80eb034e17c4233887910be1f1243ccf4908862c8242fc78d25ce110c52145f188862afa17ac24b08862ca2125c42f05ea1c2484e824b08ce12f448186bd0be2110c21f8a3515b24bc48ac45f188862c22125c4670be2414412545f188862ac217ac2f50be224047a4917a8be3501c32a938c85eb110c55e407781d601dc08f82f50d020bfc80542f596ee41e203bc07701d6069c0af84f700060bd4217891908ce217c2f88f49224628e42378341115517c63e2878d25f2528427b815f0be20f6c1a088789233246c48c8b1724a20f6c2f894cb0bb21524458c5ff0c750bd607581a702be13dc001842f1162119c17a8a29868a1b8e35e8901224611b43718a079132204a481c49f06724422458c42f02be13dc4588c73120223f67a4912311fe23f458584a716d522c60af84f708a2501c8d08655271a22c223bc18f0322131c23b4901868a234203bc0eb034e1c1c84e8076916f12f408f82ff02961a0414382af03c60b52430c633080901de07581a70e0e057c27b807709be1b34233842f10be218443c8117068222ac45ac49f114522ae0af84f71202240c58694c915ba229625388a38fca528243cc15f09ee21ec43c8a312666532c07e830b20ce176415b85571ed121861a2886110d740c43c294a090c30d14435849f10c121ae1a2815f09ee21b44358a29299228542538861a40a528242fc2f5155a22dc45a94c9087e2a5a17ac4eb11560bd482888a3114a532450342f590be2184a6482f480ef03ac0d3870708ce01da455d25d154901de27b815f24b6477425e815f09ee03d441f80fd061601f415b90032222029405390a70042052c03b81fb0d6a19ac93c842f2512448c3e2878d11564be651892e786825282944c4a7093e2b3293cc42f154a2ab492ed0511409281e5039371151d477635086a70d5612f40af84f701ea20fc07e86630cbe01f40c090031732029405390a70042052c030805f093615dc26c90670bae477292dc5ff1015492e2fe8b9ca423168c35b46e79f2e413437286e7098e2fea884d02f0caa0d1485592050cd644241ad5205868a1e143c587e5209a41d494c8476a3a70bf435a51bb847a33e28d8c67f0d6d463e84c8130a2f7110c58f51658d961b3436e8f830cfe1ad28afc6bd0db52ace2d1820e916322c4559926b1555455e32a8ffaa28b0ce497c513ba0ea448a85ac4ab05ba49fa843c735212e3e5c3df90868c0b0dfc40b455f87b62412075c605030a06a400180eb202a1b24844891681d712ac0878185035249f4146815f0d920cb49e284f70a06400c10c8217261e03ac89187bf212e157c0c080e3020a0a8414e8131004201b4910455f830a06a40af86c9065a4c3c93e828f051a4f1427b8503200605c4053855f004206140d4927d202a42d4874c3012801157e36493c520a6157a85ac29f05463e34a3940eb82be1b24196821924fa0a3c9e284f70a06400c08480eb29c6199c2af50898dfe442a843d2d10986445283fc4b520fd3df62558d9498e72834560905115651816a3e860492f347e47be460592f2000c3028f491e0a245c233844312fd245e221898a8c0b06140d491f912f2057c27b87bb1f2e4134a6f8305122e110c4c6843f088631cc3488875143214041ed86bd097253542f3860b0c0a1b8485490670cd6166c35a4917885e12ac27b8185035225e4a6f8467060a1ef42c387bb209a3e5c8fc815f088610fc8448c731642245c58a908715cd422621f844308ce057c27b869110ea28d450c908787b613ac8d894d50a02182c30290a920ce50023ffc5cf0ffd3df62c8859d1f060cb41958219051e1b724bcd47d12f13d5e35e80af22b125e60c281a9000625e25b5d4c924d62b6a2f8c6cd0be2202a4bcc4f702be09e48fc8f5717ca2dac21789789eaf17fc7be880a92f325e4782c4ab22452dae13c8be50f763e5c8268b6b0bfe3c14639842f162d2dae13c8be523f213dc7ab8b6b1efb137c85a933306f63e0c2ec84010a9218fa7abc27917ca057c27b880b16d53c162178a2e97cb1c049254b6b885e25e458b8a2f103313ac2559260901714041ed938f21690ca65b5810f095219bc9f983288fef0c1c40c47ad867a1ae63e2863d8f1a091a2e6c7e3048d143e136863c87d312ec5f243d78086467208aca55236a283a001c187000606149ba40eb890a4d647824003830a061c0d4800301d60454254868f22461eec3de8f97209a46d41eb870d2936143c35c902909d61b041f485cd0daa1954a038a070d1210bca5c86f68d734f0c501450fa85a)) (q (ReplayFast.packedGroup 6 0x332c1e08f1aa197007400780a89ed7059488d8f6b09324afa852c7510eca4d9c2868282a1133ba434a8ef2a0f7187430c8ee8a0f305c4a12505f8a6215841e1861f0b01402e29a81ad1feb0e147dac7930ea53da62a193de8f5736d410f8dcc88e31eac238457b82ca1b24281857a9ecb514c10e4c7382ca1b247b29080988f05646274c0f8b8608725d0c50502b2400a0a7c3450d7a1b940a7911496ef12c4171869c96d7069c17b90d0962f138c0ad90a6962b16ec2db832c8d6712f43594b0b82b2066a3d5c7ab161608cc11a8d4a96171eac698823f26551eae1208243046e34a2238c4710f5633d4122932a8f5708ec8dd44719c82340411c8e50876b15cc1da42c98cf20b22208c47108221eaa560c6c90de12ad61e08384955b3de45488441156d29d6187933c94e70d0c860938490ff0cec86547ada0be0aca302c0fd279d11de83d938485f7055c19e818e822b0d1423b40b7822a02dc0d38077087e3d2417d937f152e4f8455a42fb948e4f845264115822a18149e182f50f763e5c3d682fb022a21fc8da8605034e1ef4814890d1415239608684972841157e05e855e90ff19f42fd86fb0ded20ee08f8681161504563dd8f9705f618143d681a700ee092c539811485f701dc30282f50f5a0bec33e860d0df20c4427184db0c1a19f40d3887d10fe12f428084f711ca20ec24d8119023a04dc86d802091cb1b1c33e887d10fe0ebc842932910fa21fc83347ff8cfa1bec8ed42fb80ee18140d38a550f5a1ef481487bb206227bc17d8a5105fe1a0425e870909d6054c3ff86b285f70bfc34084bd0b460bec13b922705461ad23d6c605034e1eec7cb80770006294c8da8a0d278601dc0018a5304962b02302c7bb1f2e0bd40758077000606140d480b70c0a46d423a893b0d121834a6992408c0b02dc0c281a905ea03ac03b8003129a11d637e867d24810bd603b82f511ca10bc21f844308ea18143d68883867a055c42fc4eb0b991eb6217885f27c23d24536460585ea2394217843f088611d43d687c50f1a01dc21788e50c0a0bd444188850fd201dc21788e5034e29d223ac1a700ee292c5468aa927c2168423a9047097a3e5c8da8a0505fe47345564b0d9f2e1e141234b0b85fe4f52584d085291d2b762cd858f21092ab61258aac94eb29d456e4477a09a3e5c23b4add80ee23940d394a1149529d653a834b067a2ab253aca4b068a29d2539c2ff11db1a0408f913691cb0bd40758185035202dc217843f08862574472897685eb23b40ab82f5034e000c2178aab067a13ac3f194a091db01dc001876281d704b405b8185035203ac37e867d248223b2075c12d01d529c60af93ca93634df44d84817893e205a14ac68505291e6e254879a947301f491b4a3185c24292517c1b31741260e25c925e927b13ac62349178946490a481c6fb225523c627e91fa91db02dc0758185035213dc4788903085e12e433e86fd0dee1bcc26f86c5088623bc4769069071a4cb4200490391e210bc221843f15a123f68ec840291e306140d480b70be203aa472c67d060a49322f8c67d0dfa41ba075c4ab021e17c40ab80eb05ea3dbc055915491273e5c3dd912285eb000c17a8003016e224c0c281a9085e23cc47890890bfa09e483786c70c8217648294893816e06140d480030dfe0bd2075c0b7030a06a400188e501d6224a472c42f087e2b4a449c443087e2b922f8c0b700ee000c2f891b30ec710bc53945f180ee000c21f8a5e88df46b437b40eb8dfe531205bc0eb08de02dc9bf85f1131a119c4c187631e9117c6075846f016e17c49bf8157021e119c22188928ec7139c3b1489396423d243dd8f97031602ac0578f6f162917c623780b726fe110c21f8ae6816f11bc07580770be202dc2218a86816f01dc9608185035201dc27b881908861814449889113f60f6c7b794d505f21a0405b825f05ae1fbc053912c8c0b110c2178a708be311bc03b85f088f30e8c23c91a9083917c6221843f14b911be0758185035217c43dd8f490c0a2394481912308de11b425590eb130523962f887bb087e3d2407584671e0a257a302c5f10f763d240758185035201dc302890324ee29f44a3881913ed181621f8f05128117c6075818503523e5c2f8824b02ae23940878ff50c0923968da8701249e24f2302d1b502ae1c04087818b015e493c51845f1922e03ac03b88fd11ca17c47a4842f14d917c60c281a90c0a253c0c285f103511816302903129e9181625587bd0b0e0c3425c85a10e02493435884950d0219541e5860513ed23f603b8185035203ac21f88fc9233120c8c6491788ce03aa481c4b50e0216841c583cb092a0c3435b48fd94c240c447e490185f20db247ec701249e27c242fc42f087e295a2f8d0310e02493c49642f5888610bc589424b82ae41347cb86c3181d03ae00185f109d603ac3dd92d1122d03ae00180770be210bc1258f9701d63dbc05582f508862a12075c00301d61c0c0c29271035117c603b80030be20f6c42f93c709d64a5428387bb1f2e10fc5748965234e297a42fc00300ee17c4a6380eb030a06a447e885e85eb055c0c7818b06960bd247ec501089213dc27190fd05da50e4084807d030202940538021076245f4455d4490d9e21e632882b290bf4cc422483db266613dc871816b02da100c20383790bae0bb403e8fb481d7) (q (ReplayFast.packedGroup 6 0x10d47e74c87990e322c6ea82211c0d322e11d82251b99321e6e38de9045e3782142c67305092bc6578897315fe3d4c92789d895e30d3c57f8af1283d1fce33982df0fe61ff2578cc8b144e321c57c8af1087e2b2a645c7bf212e1ecc55184b12572442421f865501c62b2c7ce925315f1321e34782ef190d2bc608487bf0f662a8c0968f9d0caa3d545bb8a270cd62bc44ec81a900092bc62598449024e44942178af0990f2c146439253144d321e5828aa31e920b8c64380e32031321e3de9029160a2a8c32d9287284629aa5f8c681226d25ee08f897a9463044451846e7868a1b9a5e1d14d0935290e1a290c094830d141258335221928ee0ab8335031928d619a905506b928b616f887e9447128c50cc65b0cde44a2505cbf317e20af45e149fb86820d1c528499da43a4c024bcc65b22a124e6191917688df4abc23748758cca41fa141c5a72801044e089828290e701ec0a5478f8cca1e3a3d1c1a124b509960f28264820f502450587a3020d1a460848f9a820f267449c9409141628ec51187c50f1a041c520818385c62002083c1831476288c3e2878d2812282c400833904da28643de9029133a06a408389fb1272057c439887512f228b484093e70d22180c304825120ce3b52516ca3b09d6290c3849376943328ec51187bd205213ac08389fb02be502450588750cfa290c38489790d620ce48ab499d830628ec0d0899d000628b45204183a812282ca05818314821c3450c8dff05c624e408d94209433502450587a39476288c3e2878d2831060e184940b020e27ec84587a31476288c3de8587281621cc43a8499023624e464380711432169c7ee92c30caa0dfc40b8a3508c2060a643d4091416321c645835119111e8ea04940b020e27eca1084990f4631cc58547a38932121c50587091bfe1adc10087a2a843502c083908b13f5502ea048a0b133a00145208a3b145b5024505810713f6288c3e2878d145a52829f0d097285528b61a28a430d9219f437c842f0c1a28b2511d1231e9210e421f84ab146a288c50c93e11271041ea048a0b020e0cf44ce8a3b09d63d4c49c84ab0a0e1f143c6940b28330b6c400540ba812282c083833d133a28ec27583350d820cfc5218f53127212ac28387bd20521b643e2878d10021a4632a940914160b8c520867d1fba502a083c1072812282c19a8691034228ec49c84eb0956500e283948d0f891a464ce81572812282c19a8a3b09d61f8ca4541079476041c5208467146a13bca048a0b093e141c3dd8f97280624e4838899d161602fc3485403a812282c82e810d0236409c4ce4107a812282c19a86c1020e24e451d90110caa196ca014107a812282c1718107146a196c94388070f1a50244008a0a820f50245058005133a21cc43a8106a82b055c7835409a81224e405a899d284e28ec0759414816b21d44398a3b03463d1c05a914d020a4b34a0a40b583462c2c51d80b50d21502651d9409282b10e45115409947650249f0940b887e2862a04ca3b146a502452084a30cb6069c4398875206e454405380e3215e01d48e75409834e21cc43a903720ba03f4053811d239d500ea038a34a80312e41e953e9837206d41674ab58a6a2ad29f3c16528b54f7e0d0819ca797071c9a0857e804b00ac01253c79b8e37841138db2a77b000c031516b817e1be426f84e3083a125c0cf50bb89de196c85d50c18d7a0ce4860916aa71f4adc8ea538d8bca16ec7f4821ca713083c10681bf039a460a9bec3090c0d4dde8ab86b0983f069c60f503385be40ca9bac341067a27f29b8c58727e94cee0328262a3e703f48f95331843a148c14c4edd8cd20ad276cced91dba184c76d4bb58a062ed2996c3e509c94cae1188e26a2d314448b45317a86a4572853c119214d4c3e28186ed28293d3e7a78f1f0c3e3c8a948d30f25464a4473f530f9c7239441128e2a983f047c18190a3215e121460f4b1789262c5a0cbc0fd215e07cc157416382c6065a985cf2d0d2a3c82984c49920b9319e53a854718cd3eb625e831124190a0e1748fad05054c1e30d83570afe0bac3e9c7790fa54bfe01385330782114c1c394e90b054be625590aaa5db047c169507982ca0664585810520f24e240bf809525d94bc607e87aca57f068c1b75295a276201285fd0bf0e39466e0d18159233605f496b928d820a41e2944c1a306d549e6361815706961e0237ac16706b9197637a865ca4eb0bf4a3a515ba2b614b2895c4eb0956059c895525f889a126a92ec0770f5d496e08d905d81fa0c2c82e524f80060012902c4a9209e420a8c2c785240a1f8c826846d230904ce08882e10265493616e9032a48719bc1719034a47b3c9c72b923784563a92437c12710dd489e91e86f89e97123423f8f4aa433176429651fb8cc6151435851f786ea48626f1d2751bc64ed46fc46f78cfa1bda8d5d1ab08d641f41fe84b3234936f66de91f71c1947766e78e01062a0c6c6e651bb9c0e089c6ea4dcf862a0c646e751b3848237a260ecc1d035546a6548842b154d46860638ceca31b0874132517ba6164c5c122822f19e50e261c480ee8c8f036407642838c8e0a0a8aac541006606aa896c5370355429615e90a4a2570b7443f510985ba4a32858c4af216105860b08196a1d7049c05f8df782b2067a41ace11261237da1c4c835071103a606c80e8a1a3) (ReplayFast.packedGroup 6 0x4ac47a8151104623ac25591230f7641349c288690f8a1e3409388d5030623ca46ac4b50d024f8a442c333248504ae46a815110460bd4450812b11e60b8c47584ab06f213ac89187bd0f8a40a43c688ef110a21fc83188690caa196c1ca88e909a2535a477c15110461b2439b84f511d2494c876886891ab04ac47988eb05ea22849278844825723ac46a8151217e2214364867d0a06057c80184f721da04ac25c88b891ab23ac85f88850d9219f439b911b0df623bc27b843711a942fe0a8882305ea228485f8845225621a4869c2f317e142fe0a8882305ea22840ab833d1e0d05460a888ea9b8351f44424bb58ffa196c3f69029250d05460a888f305ea22849278f53108905461bc91c711d20bd4450844b06f612f46e088f50a064d1c5da811b10d221141a0905b1e92054426381570f7a221481486c9200613dc95288d49b830bd44508dc110d22fd45db4dc186f2471c474849f05ea22841a192bc88d3199423447378a0a059480146058cb613ac254873685eb23ac17a88f3264218149d688eb05ea23cc990860502be3704071817902fa13dc8654dc185ea23cc47488eb188f12a44bc460585ea23cc30288690ce6007c29482991bba208c17090bf108a068c62388e90e86370285fc2f5003e14a430282991bba208c4348885068e055c78388ea9b830bd42948605003e0a646e04ddd86f214a418191c725e1370618087ac8c0b181441188eb05da221417a88f3225e4c84422810f226a23d486988ef09d642fa234c4b708d1181647588851b82181447a4dc189d644bc915884485eb119c47488eb060a0bd4442901511ea3704422905110d2435403b93ca9b830c140d1941c97b737046ee42f591d60c14225831305ea211428281a302b24f1c87e84f711aa22e421b8bdb11dd4f1e37e836e85eb23ac9e3830506de0bd49e5c43911a94f1e37e88f526fe23aa9bbc681268b141409393e2a643061c0d18844a6030cf454352b18d021a2438552af9f6637ea935c4f702fd496e0628d8aa47f192ca378668a45f349c67b821f1a25487e891846d2291487625592bca37b04448de4285850a1e228dec071095e0b749f08134a3770f4c1e7838f1fa1460e05f91d0a2ef52448c151578d02168c17e86b6a08f1384200501389ea0aae07f9407096e06840ac82ab202511a608184688dcf1b9c823515198e645ca89bc10310e90b2608b922f059144a637d9264a21b092c8865125896a3e6a860c11b27bd3f6e7ed81aca14b0bb486a4bf1824e2fc284fc4c50f3d4266257909e88fb06d40d98206876b111423e406980d20ed283fc67f0cf6191490f8642866308641984fd583ea0ac27e9c5471bf12ad60158ab48257005c00f812b27c53f3e07e807c9bf319f437b923f0de53766279926a9b9742648844d938a8a189c2ee4d8f8a6a0ef430c838529d215f20dec5b50379358e2da93208c8f358c32385c91bb9191e6c78647044a08bc6f08df903e607d40ef8c891c0a370c2b080530786417c3e687d50ea21c8c0e482bd1be20a846c98dbf825e009c0394d8f8c8e08941178d630b9237740f88de0972315742c087ab8f561f322e8c0451faa460229dc561078200ac29d900b035a17449a14725806a3f3a323cd631b62191c64181f320fd191e5c88dcb1ac636c432383b70e4a376415682a31b1e37346e48027025e08ec06c8dc703be36fc02990c09723358c6d881f120fd1c966b18db10e4a36fc0ef907e8e4b14e46b18db10c8e0edc0298b911b1e009c09780730e4a1edc6e6823b1b8e07d46e986951fa5415606c90a4972314e46b18db10c8e0edc1508dcd1b9208ec15e8dc703ea374c34a8561172244ca323cd631b624154641907f03be07c46df8dcb224a37443238dd90da23732323c04b0aae0e7c2288b8d0546363c6e48027025e036432390a50e51449683f8d631b6207d46e981df1b7e4154641805303e2372c01583c11b9a1b446ec82ad0546363c6e4812f01b2430603990a50e3d415682a907f9b8e08ec6e650559ac607cc6d84f69a782071a705c56100aa4d126f6c56100aa4f2a6f2c7990e4a01ca6eecdb11b7608bc6da4dd5808a0e747ce87549b8346ec6b1c241288935067b487ce99d715849e54c8b8ac24d9a5cbc583256201ca5c8d3410b051f4631a85e08f571d440d6475f83e21ac21bac1091a81014602883750e1e08e4396c2231b991c3e677822119d50dd60288dc719da08b46f040858a46178a028c051010a4f1c11087aa835f0edc041408580a2371c6d882331b9901460288043015202346b180cd1b8d014602180a9190e15440288177035e08845c88b8f010906be2a88b95172e02167dd809280a306bc02180a9011a05740428c870aa217842f186110b5616d439682a302fa13d49f794350d1e168c64583750ebe364c6b48e091be2381401a80d90a6a15742bf87cd0ea21c3c9ae80511b86078c644475f844237ac6ee8de7063214d42ae82150afe1f443af472d990e154402180a90bc616d42db85ab1a8246f43968c8b9bca0884701472d811a0214645872d044203346b4472d9aca36446f58ded1bba00d4229829b1bc2377c396875f066e0852396c7130e5a4d740788dc1025e078c6424c8b82ba09f46458d911bda114c1978de105660ce419b83011499322e1108d931c1614fc01a80d908a603bc39987991f72)))) (q (q (ReplayFast.packedGroup 6 0x108e433882124a6237200fc151002e223c00f85e9121e04ac88c86fb1212015c21188de8bd305442f48017111e04aca3e884d1eae21c22f4c1510bd23d4c41645e98bd2054400b888f003e1814890890f0d7a412c438874586724932302c151025610c448445e982a222b40d18151003e04ac218831f121113ee33e86fb15810c7e38093b2829f17a433c86e080af1b24281837d0896057c9034017802e053c00fc1511215005e302801f105a0c7c02b87450fc2243c27d86ff030a04ac00e8017018202bc6c6401f863e000c3a2860502ae1e0400f84eb0fbe20dc8db887a803f0c4c00f85290532015c292801d0dfe087441a4781863e1d1430280570256504c275941f0fbe1eec3c088368e8b181418f812b0e8a2424418941f0f761e067cb84108e8b10c4095460580ae053c60f8313003e14a414c8ddc89f70d1ca098870863f0c7c19b884d0d820de480886550cb620e218fc31f00ae04ac7a9827903464b6c0d1912f02b21414189844b21fa13d427b929706d60b6c27d860510e223dc1a48a188c0b1d141a4886d0c0a219a3a2ca190842237227dc90f0842239a1f4cea11d1208cc71943b583464eca18fc12b063e21342168854863f015c17dc1a3284d015e419831f09f61e0409583b500ae061405782fb0e8a204c84188b907d2243a02bc3b51066015c18f84fb0f02053c294851712122134139812720b2068441688a105c612cc9f888f7121e1c343348df7274e196c12b8ef2876b20cc438883300ae24243c084fb063e20cc19d82df0ce64fec3c487b310ae1ff424e83b490b30ccc1b04833863e1e0402b84fb066a1b041bc941f20221ef432a865b205220cc48688fa80af054427d887710b2228425988f70f0220b418f82e309de015c45fd0f3100d22e63c0882d063e0b8c095801d002e21340d480c1015e0bbc6b348a18f0220b418f82e30256007400b90c5121e1a249a2884d0352030419e80af1ad521de5f584fa90b30c7c27d878102a22fac438882d287a12c442bc67306f228b43c487b325721ff432a88f7106712cc97d473d89a2440a18fc14f0f02242c27d831f11fe3d243e2878d0e7a246c19f82468e7b053c3c0890b025613ec42c8833063e23fc7a487bb1f2e41c442b87c50f1a0cd48958877024e533c39e485990b22fac48a486980c6237a42cc42d1215211e1368a40908740748af44fb8f0213ec465814f119e0cd436083792022195432d856b118520e62b588469047049c6fb477f8c6e2112374cea51dae0894793456b821215aa27dc42b02550ed69ac88f6863f12cc9ac414f825610bc0a7418f861a480a0a7c18f0cfa053c45686fd063e12e4186920c863f04ac21588ca831f05440c740b5a25e02d20c7c6e90a520c4c29286cf029e22b4182812b09f6063c5d081a309ee237c1b78701084624220cbce011b9e37ca0c7c197105a053c456812b001e007400b80c1109a02bc45f83b50e8a21c4409831f0862242493b8083031e232a374c4ef08ce23da27dc42f121d10460ab9208876b19e4087834b02ae1b0c27d91a70e7e1d1440986e90822119c99183b511ed0c7e1a5870124560c7c484451f97de45ea0cbc8230efe065c07e81a7061e0c4c00f852905720a640a281fb055d065e411830f0626007c294877f05720a64292801d0a3e005c8e088390c1e210c08d80c1215e03f415781970a4a00740f1918c9087208c0d3905c9073069c380930914e9208e0a787818f0204aa3bfc14f02561dfc3c0c42f11591dfe095877f085e21c23bfc30f11d910ce37e86f6831f01c463f414f829e0bd40ab833d025602bc586818e829f05440a787a310590bd64268151885e04aa0a7c2f5025610cc3bf833f066a1b04411868110720b6c42181570f02092c0a78f0704fa1fec2f481cb05aa242423384870b4623dc0a886b490870cd4411833f109a40b432a8fdf084e210a41cc33f066a1b049fb835b206a21343c5846d22751dfe42c833d02ae3c1c48744338a520bd418985250d9e2e8427b877f121e239c895887b26ee12e421988d28eff0bd429483130a4a1b3c5d084f509ee0cd43608379067e1dfc47b88df249a21c49bb84b911960e04785477f867e14a418985250d9e2e8427a932309ee0cd4891912b0f7a40a43bf945510cd1dfe3e2878d06b60b6c5f8431f8d8617a437242f58d820cd417a810f067a41c40ab8a3b0e7e3c1c3bf9029063e119c47b84ef29610bd617a884d104612ac27591230f7a40a4831865505e620e487886fb0e3a215241cd2751047003c00f801d002e208c41c912b1099208e19a833d02ae400478382dd10e11b6e0ab905a85eb149428b83290bba208c09582f506521b6c402907510d23d244384869894a19f49a284b922464c5236dc4ef066a1b0436d88e3108b0de41be84f708010ca633e8328904704ac17a82dd225613bc33e887f0f0e40a438e890906531bec83742f585ea23dc33e912b10da4d1425c842711850bd625a935882a31954943412b82a2208c17a88a10a4a14a447584ab025623d489187bb0f7e41343d9938510d20ca447488d5108a23bc479868120964d1436784b9174213dc45c48ef85c619bc3fe48d5825623d417a88a102a2208c47584ab22461eec826938510d2092c6e04329825623d40a8882305ea228447588d5108a0d14194846711e5235617a88a117ea) (ReplayFast.packedGroup 6 0xaf408347338b763fba395c23d18751c963688c5a889706dc226844b0b761544296471f8ef21d5a1f7c3ed07dd1c6e2ae85330d2a3f0a284c2bd05d7158c3984281a9d21602078c0f10a122452078cbd506720bac5b9891517aa1c7c5e682811756137426d844904760cdc5f183a117ba03c414d82a9065e2fa42298a4c81e32f54175828117560cdc5b984dd09b6123423f8bd30e362f840fd8b31029604bc078872b127d1c6e48a84490e3e2f345ea82eb04762f8c1d0848908fe15e438d83cb0e3e2f341408bab036624544048b6903c62f049a887530f2611245ea823b17c60e845ee83bd122a112438f8bcd17aa0bac1408bab04762f8c1d08bdd066e2dcc26e84db148e1c94395c32f05462fa238dc57917a62dcc246847f1662052c474812f07862542175cb7305022eac39582a317d20c045e9834f122a2f541408bab09ba136c224848b08fe1b445f183a117ba114c078812f166207ec5f086b5066e0cb434a8a7a81e324545ea86d117c611241d08bdd08a600d45f680f10e661c6c3cc877b1f720bac1f386950bc218cc5f0472b96e60c045e9834f122a0a045d581b3089a11245e887690f5a1a3c17587750eee1d4439580e9004e2cc440481e303f62da45e0935117c11da61808bd3122a2f541408bab036604bc598880903c607ec5b48bc117c20af49a887530ece243c3b449158e3e2f345ea82391695243e18a8bd8829b123423f814b02e20532474c48908fe0f4a3a1c09f0ec91c7e4878b3105022eac48a82ad16e6009c0ef81f103ea2f045e98be100a615844748bdd07821d0c38f875103920af41518bd091d3014c1408bab055a2dcc01384491f4e0edc151874311d22f4248ac90f05022eac224848908fe2fa448a81df03e207d45e08bd317c214cc34a891b07a63e9a48dcbe10ac22cc4029828117562f741e085830f9a1d440e482bd05422f4248ac281175624540f88bd2922b243c5988b73004e0a045d58449025e077c0fa8bc117c2014c2b085330d2a4bfc5ee8fa7076e2e5a487c28103e62eaa486c03f2939242e29b89098ac21602286cfb9086a1c92140c50d12160a045e981ff17c207f40f38b3112122f02438c3c110e124267ed912c8ecb1374266818085032f543b2828112122e2a140cbd505022f0426e84db065a1134227890d03960a62486cbd906a20b6c245848d17a20b4c18a82bb13dd242e5ea876584662f323a4c2a5030115062a68fcc8503112414085430a7a150429b8bdd17c62fa45f083a1169608d45e68635262e1a9c5f6428185021d4c3a481ab0a1b00cc0178b73169614260b88b8a85032f6415f844905021d943a3850d226607245f08509035600dc0148bdd265e2cc2286c4490002014c0d5912d1662150c5f0932f17b90a065ea8bd9057e122c16d848d03860b5c26e84db089a113c196829917a21cc418a850d050124261b48bec901300e4225844f011a202247fc8ff177208bc5d548ff8482089c5f148fb96f204bc59a48f7965e04bc5b848f588fe4aa2479c4f7080d23be2b1935d11db1ee42f648eb819a361a474d0550e3d239e1108d4a91c7238c4738d0f045e34a2473c245046239fa471cd311d0e08b476848df91be08d411e82231c61237e46f8d01043e347246fc225046e33ca461c8c315450fbe1f78c5291ab10fc2218ac691a711247fb44a1894242e2467ca91152a000c4d948cb8876110c56248c395e22c1200ec011003600740468f9e91734f7469648ada45e22b471b82231c5122b611a82291cf922860b292148327196c0c9438787820e1a43dc345230921de36490b290e300ac805483589de20d2099c4b1026521b633e8c66905b007441648698b6a364a433c3031f9d009603680248e4b14fc392409b8136525a42bc111283521561778a3883bb4fa40ee483989e24f22003c00728e520de1778a2e906b128c85e48338e02260a418d0c31f1505a60b48f8e905b006c90b4383868a0e0a412c207028208223d7c15709d60cd48fa477f83b20b5a14ac6cb05291d0e097807288df13dc27a8754884712f438642f5808a0e841fe92dd23fd066630a8106830f1414272848d0331054670f86151c3904ae4ee865b13c9015e84584992101007e306916a802f183405f846f22d61bac913400f82a2005c17a801f0256003c2118057030e243c35e80af22b251f4438418789ee12a40c390c701c625e43a193ad10491d0e27b8187218e038c254868f00ae365416d836b06de1dfc3814423802e0bd400f8743030e4eb400f800f05ea1d0c00b8187214a108c212812a8e870bd4434801e801f1d0c007801d015240da3a1c017034e1eba0a8c151115a054400b82f5003e018c46f80572956243a23bca072925005e00b84768c0b1a3c38142f5802e0bd423bc151111d0bd6302815105ea007c4168477034644bc8458871090e19cc170935911ee1d0c0a8801f05ea11dc0d1908b090e4d6447b912f10e2181441692cd11be1f7c487882185c213bc33987fd286e1fb23efc1a30e6f05940cd8f5918e511de0a882f5003e181441684b1115a0b8ca3e88710ce61f7c23b88f70cb61ff43f587ed209a40a49c2890f00ae505c46f447786f213d423587370caa1b2495c8477121d1f7e41688710ce622b417180e32506042447b4781a0ee0ab423246059ea60bd2223c6bd0cb6111a2f4c2f120d5)) (q (ReplayFast.packedGroup 6 0xd9c70048d986d23b2a46bc5d72431224e80292b890db020414148338a96155435a4819883a003a38ec3db0c1a46b484046f38e060db2372c67d0df119de24c84870612168c35a4609841a4e2c10444338dfa19f421986f30c12180c3628b4a8ceb107424b91728cbb3b5c1b38de082cf0d0c255835b02ce49320a7cf6b27cd04ce0a78a63026637020d2c4ab20920b746ca8111101e425c06a8134826706944e8867702662be40a78a63034a27448978a1f069219e497c8af2834b053c531813315f24dfc579414f8cba19d4579814f15ee197446e88d90dca27440d2903b2576422c962896b143e10fc561941f0f7e1ecc84b907923aa440432481790af201b402292c28dcb053c57b813315f22bcc3729285183e287a372c13315e6197457c896b10322da20a7c65d029e19d654d88d713a219d47fc896a8ceb2bcc32e88d713a240ec50f813315f20d0c90e414f95e6053c3dd9123094e2b0c4198db0829f053c4b581a513a204cc57c90310cea287a0a7c3050cba04cc57c8af309561c743dd904d0dca27440b2904b06de287c3808af50d7a053c9558aea8e3b448c57946e582662be457986751032287a33ad0a50cbb2bcc46e88d90cea1b9454d81a313a2000c32e46e58cea04cc37241678982059a33ac13315f2287c33c8af30e3a19d454d81a3034e27444b5834d25f11c7638e833915351c7650f871d02662be45798819034e25aa38ec1a313a104ce6e489d111262a6c38e8a6315e6405457b84eb10da25ac96887bf212e1ecc36488dd11b249f40af90ed051e0cb450f81331eaa038c32a8bd5043243a4296486d9b9227444498a9b0e3a503c531471d9b9227444498a9b1bba2bdc38e896b23821bf446e88d910da37e239fc73f20524b4a38ecddd15ee37244e8889315360c1457984eb11ba236496887bd120640a438e4ddd95e613ac6e489d111262a6ca0f87bb0f7a3e5c81491b5143e504c38ec71d15e9373e0d38e0c9b9337245318dcf1b83370454d4dcf95e6237446c919b0dfe36c25a5d067169537263ef8a9b067219d26e0c3350ce92da68528a1e91b7168c5b4467591ae27440ac867515f2005c575842f15e519d633a8a1f0d7a235c4e89033249a2bdc3d1896a91af235c50f88930dc9235e579889315f20d1440c92850cf225ac57b84bd11ae42ac2538ac3085e4a0457548d795e6224c57c928515ee20644b5834f15ea10f45618f4d0e123eb2449c89311ae287a449caf311262bd446d8a63295a18342168aea91b72bcc19e81571e0e4f0c4b5489395e6224c9278af69127224c4b588d911ba1fa2449caf30956224c579924f15ee41c446d48d79b82235c57b4dc19b8225ac6e48af515e644ac46d4dc988862bca6e0caf31e122bdc3ff8db188862bd246dd12114c5235e9278af28dcb2be433acaf311ae236c275867513a20d149158a63067240bc29c86551d2e25aa33ac26d0cea19de7a9896a8ceb19dc19f83430cea298a33bc67714c60cd45e08af28cef1af46ca8675a8fa287a32ecaf70c030bcca1c84732846180483245398d7a490c27584ab205a448c85587bb0f7a19d433b904d20521b948af85390b5a19726cad04905ba3ffa6c9c1ad0ac214cc9a14d8d9b1a364c727824519fd364e12082431a9136366ab8e5d047e3c726b5d2fd233d359e6728da90462367a690c64b0d1934761138e829a03120c242857699c7338c637812f1a4d33d68448ec883772d3476b81bb1a6d33ce7668d2d045a3a0a5a6cb4d1d4a08e46914c7996b2098a633cc6718f2089c1198dc698f336cc1108db098cf36d46e6821f1bc1084e9bd8c6704263b5a633d28f0442391262dc37b06fa10540074bfba5222fec62d8221047638c262dce41045e389a5fdd291254609049f54bf597ea2fec693823b1a7d2fee12282391d892fd67608d3d047a3bfa5f8c28d1f912fbea33899b13560d244f34bed8b1a14b2276cd451a5608cc67d44a189da12825f5c1b716b12fa62a18c1c97af388471182211c492f3e5e78e67043e39a25e7c233044e39925acc5ff001e2e625a8d29d16a2353c1118ea296a308e41108d20969b088c1108d5091cf239c5fc8b51045a2f3a473c8e717ae08e45a648e7844608845ac48e391c62fa45f5822311cd2fae5f48e9f047234725f4c23b047a089468a4bcda3aa0f5246fc8df17992f8e1ed9332979b2f345f1824326552f8e67a822b1a1d2f8670b83bd1c252f76288916e97b3057c1964bd58c121a1c8404a3b829204649df4197832e477451d83171b912f4e147865297a352949c24147823606840a34bcd91be390474382291a612f061ae8bab8f0a1e2c5d0d04d20ea487a5cbd09710ae038c0994b8ba6ea267c19d89ae96e7185430e8de890e70c1c43947e382ae0cf43f1835a96e3049c8eb4b698e02181c13d907f0d6d2d2e18686dd0d612cc659880cd01aa31e2598cc8501963592597c1f31f4e07d41e94b0d845208b45d94b05896a0e7a24dc4b509352bc635e915894eb458494b849f094a261a520ccbf194a0c6c65d4a3ba3ba37c2517cf13145e3bda51cc1b5036e098a517c31b1d49286608f806905b1281e0ab91b6930714c42d691af0afd25e62a892d491fb23f42f0491ba21e470a48acbfb2291243e311861d18bd1e6618493288ef7113422486688eef16ec2f14775970231842298c528ed3) (q (ReplayFast.packedGroup 6 0x235621c88d487331ddc1cc8ccb008602a40468974943f103437449e5a87200821cccf271cae0e647938e57199608ac752824f12eb032c6c549018c264d7a439c2531b151dde439890112ea15443bb8b4c92eb21cc98f49019aa221cc76b823d1e4d21ce4398d51018e362c12781f312023a9209fc141027e05e2480c2291cad21ce665886d81a23542303c54f23490ed615f9132873308dc76b438184a248da0a1c38102860e64873912f266a237439f824f20c90e66819838102860ed41cc8607153a028c6a885a304ee4df41849405064e0a8c1094607873209dc76b830910e50e6613b8f53076a1cfc54e8a0912ae2ae41708f03120202fca594381828640cc4ba9313205e09dc76b815f0c0e0c448ed886d28d60e6478d826d0701181e136860692eb4c4c13b8ed704da26ea492c0390301240676b8d8b018a03246a88ccb007207b49c9826087032a7455783811521212e4ba8abb069a2822257c6630ea9050e0a184af10960ed487588dd04ee3b5c177887291bb52cc54e484b9096050c25782771dae09b41da8abb149e28241a48f129097050c0ac84af0bfa442c00b800f04ee28e49f686428afb4e6c2be463d9e363f3c6a844af8c7a050c25787e110962adc53f8b25111f0cfc789484b8fc212bc875884b1e2621366e08a83067628fa425d0eb153a293c5048abb220e203481492ac8fc3056400b463d8c7a1f2657d8425161d18f621d9088895f068c7064143a06612bc0a145f184ee1cfa0a1c1430be218f4a3f8f128e7f09b476b463d8ffe40ba2f8d02f097a18f48ab85f08c7b212c42687e8828740bc0a185f1023e18f4a3f90a50c0e1cfc6e49279049609f43c2835b05b62e2433580cd0f911cfe57f8063164d18f60a189bb13ce27944d5833f22da18f44094143828642940ab92650c0e1cd41368af48e6b28840318a3c8c0f2a740318ab8828740bc70689e513a649944d589bb13360cec33982df176a3c0c1ad80fd13ba050c3c390691f3517c671b90a7137512be2f890330fc2249413c8e0d034e2404a3388dd0b4611f43038655111e12bc5418a6513f2296c81887a10942119c53b44af8e7e092c89f87350f42288450b8937094212bc038810f146604c427a84b51ad6390239fcaff13124e74278873e911f519c80d866b143e223c83f4a1f943e44fc9c38936943f2bfc4c48ba5273924964d589e704f20db417c88dd0692266a3f0c5f1124a429470681a70fc22c9c1a58f12924b17c44d589e713ca38340d3892524e2266c1a490768be340cc2f890331b9e42cc7d490a5282641e450f8a3ca0f3018c83c50b39b9e24944f2941313360b841808f02a14f4dac789433182ae0cc2852ca6500c62a027d4cfa912d9422e1148d508fc34ef457f8a650fc225b283cd079144142262188aeca0f30d1c83bc2e11fed41be2ea89d4a0d340a432a949ea06b41a481a9301157d41a64de89eb067e26b281ac34506962942819c5e10efe3c9a817c1a91c193ea603189868a2b14547d4502b8b861b3a80eca4d0cb6294a80bc6471c0d402e54d85e4a00b08d46da50039a7a39241148e928eff173c2ea8afa810b1454042468b8d161dfa800c5cf0baa25ba7ffc5cf0baa2a7a7fcce531a9a08a47504ff79df6237646e8f1286c70d941b18e0c9fdf123424591508d3f19cc16f869e9fb732bc0618d7a9fa705948eb47b98ac6071c3dc85ea9f871a54767413b8cb63f0a09cc13b02713f3e1f88f269f93073c63c4fc385be444c95c4fad91ae10023fac67305be1a763fa869c9f0f51f4083428582220a125bbc35b1f0e2dda3d7c33d0f5d0b261a682c89f1f158c2f64f8b98b64b8a3ccc6630f310076004801c870f14d41c34f5f8c323d7a5e9c6cb17a51dee2a6877a8a8318a42a0482d802220b27acc5f50bde17ec007852c975b2eb49c44f4d8aba4c1a6a0c0331a813c2624990a69c1714dc7054f07836e4e3a342c68b0d093bce7e883d297333e0c5cc91f08d0b1254342917e9d93103c4774c7f818a31fa743d14d08d13996146913c8227044c18e4e4181c645025f6d0850df118269e286090b322fb240cc37b06fa2062198c33d03190a569f4829483a304a40e882d4852b0a54835847303b23f2c143906b036a0cc2081c30b0cca040a71bc9b11e2538c68ca93e915f1040e87881029c4f405c711caf9210136561a18d9488d3059471141038cca040c234830b226e46fc99386b09c474f148eb4e219f06456a70bc68123a537e620b800e9be716243214df1836a06dc1304ddd9f6617725dbcbb7056137261a2910c90db12544364dc186860cfc4fc4db189ba067a6c7d13f14fd2f3634092ec82cf0b740b34bb7a1f20aba5d6c1b503660812439cf1306aa3c0a080c10110e52da63448bac803f007c95b800f1799007e00f80bf093206725a6cb4d1dad1f762ae8d8e8b2b0bcc37d86b10b1216543ee9085230d2d2e815912295f31834007906895ef3b0476582bf1cd12bd61a08117031920ee281910510762edc7e986b2885343ec53f90fb14b643ec2148a6e884f109c4b14af38cfa198c32f90690df209a40e790848e730b7439c910885a71a1416943319f060cc42964aeb9a6e033466f4ac39a7a0d9c6a84a9b89be13841954a638c323b3a46cc8d91e25287e1a38f1293a30cfc19a85388d670bfc34086b292d7134426f840291bb) (ReplayFast.packedGroup 6 0x9c0744c7f8686041a63bcc7f18ed283e35e89b1941e2002485d34112150e0e4d883829edb049c8c5466d89de19b2642c5cf20dd283ea51878688f712c4171839b176a201423d92129087210c9c249c1a40206aa4c7c95905c2041a494c12f19090e0e1c189c1141d0e0e1c1898e917f22fc49449938ce61ff238ec0ab0e39263e9b78992917f263c1a5894c914f19cc893435986820d620c6c5cf04de45140c684c3114d226617f911e900f22fca2a46bf924e00144c544fd89fa19e483693848ce34a9444c88068cdb13c409945d385c620043c490970f661e1c81485870962196c27790190ffa1c7c7bb86d7282e115407386710cda1afc85885d323ed31a606680d318d133660688cd88e3f13bc7b642e58e3e0b927fac5111fe9406e8fd909520353fd628d85e29aef35dc1148d6e87b30f64638438780560e1a7edc95705c22822727c07d20cd37e642589ba87b332941148c9686fb3a741148e4e82c313dc1ec4121824205821bdc37b06fa37e27e7c01124dd3eee5d98bf7046a2d5a5d2cba502f13ed66728d4708a6353a3eac7d5195e03446944fa9834605e27ccc48d02952c360788b0d16ad3e567278d4904523a727afce4b1d3208a46a24bc3814a03cc8e74ba5830205640d4497592ea2e9465740c5818a2f0a790c5ad0f711fc61c58f94881f103c6f0405d80ba1fc278ac4d3208d3bde25a84b91f4d1f2e26887ca8ddf134c8f0456f8b7a15bc377860e9d4b3294662823118e139de15e8c1491f723ec60d48cb8882232a73ac1a720893906729822b1d41373e0638c709b9337246e74e378cbe3d626e7cf15078633026e4c3bd077e330a6cdcd9b1e39370664b8cc504563292121cd8719b6090c6b74d639ac639ca6cdce4f04563a726b5cd6f045635da24dc4490935358e712822b1ccd0f960b685bd07c931162b0857e97873f6c6944ba5819635ea3eac0d50fa92e461a4834d13592d362828bc2833b45340ce49e5a29a067a1f2c17507ca07ba4bac0d5019a31f2207c40f1ad123be1928651053123b624584db0de121b624581ee8e871d0c5ab48699cea39c42298d9a8fab034c63840c58faa31c40628c7c8fab03240678cda8f073114618845316f1103e0648c8883af075c4f2439d9b6a08dc70343998282381a1c0c3b707390a062b188ed26d907be0ba816d09c9050e0db8f83181d03a609780e8800300040f782810c5616d47e28e57050207bc0008143081e3a9484582551cee395c12b8d8b10d23c842b083991f6a3e62140c00103de3c9c14083811e411dde1218d5087030e0472b877703e6332a3bbc3811cae095473b877703e23c0a3bbc0530ac2417c1e187cd0faa1d4439193671b7e0af46d582a11ded0a060f782810001103e000825103dd0a0679381f50702395a0f7c00102863cac20781ef03e6332c3bb8f2110da157466583e707fa3c6c86886190a6a0a0455a4777800207d40f7c40f1e5600040a18e570eee3c840f78e770f06362c1278ea5045235441fe83991e361e5c30c83bd0faa242a3c1ce570eee3c840f78e770a6e103c795814326ba1d4c3c983991aa200bc60e43998a6e0f9c1fe8f1b006e1e0a0f7cf2b0eee3c8472b8537081e00040a183e703de3a941148d5107fa3c6c01b83bd070a1e443da83988eef395c2078f2b0002050c1f381eb1cee1ddc75282291aa20ff478d88730402332a439c543006e014c1df8ff526ad1dde000840f0c6a16ec6fd440f9e560004793840f0eee3a9411588ee8eef3c9c2d6824d1cee08043bb440f9e563c9c0008ccb081e07d479085310c2607d479081df1cee1f3e1e18b908eef3c8430987ce881f332c72b840f0eee39da3e7c24f1b811dde7958f2704563a94014853d0eee30746c54777849e0002207cf271cae08ac75281ef849a00060a183e71dae287c20781ef0eee3c840f18e7700023c6c1fe80d31aa100062b086250a6a0ef400041c78ac200062c087cd0f9e1d443c981c700020e120f7c1ef081e3b5c0a18e570eee3c84312931f0426096c12e83fd1cee362c78d83bd1c151dde207886903df103c50f8ed702860f9c7958c5b0c3a07bc0d9803d03f63c8432181e31cee499c7528b4d0b660ff47648f1b1b1614d41de805b011a4d8401080f70f9e53846d541ef9e563b5c1f38c4b1cae4c7c10983fd1e3600dc2a181ef1e420ef41c294e926c107be1ff83f71f4a16ec0db80390a8a07bc134805b1f9642a42c68dfa881f3b5c793840f1dae1ddc374825d019a362a3bbc7770c8a3b5c7938f210c4225d450f8f2b18b616b4374809103c639dc7648d8b03ee3c0c01e81b300b6008478982bf2872041a3bbc97503f6287a207c23d1aa10e667af88728287050c3bb840f073123be0f98e56881f2e946b1803901521f44790808d081a3a94207862b0bc1103e6c58f2b0c32103c2d988ef03d239da5d2cd631ad607ec2a88ba50bc135ae6b18039081a084a6b1ca1f1ad607d42a881df1e42358c79586191e5639dc021840d01523a9404685b31b833b246c54d6b9cae35ac79085371996287c6248c4b1b820f3c022854f08de3eec8c04dc18786235430388cb0c563c6c795855d0b021f3c3c98439156935ae3e88a1e974b190c5c4c5b50bc5287e66580d51dad0e663bb8399143e07cc72b8f270072103491b4a1f8eee0e6401c8a1e92eb3c9c76b82371cad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x473a3f4c00f0fd1419e007906681e7003c0795091801e4242829c00f20a54216007908483bb003c0ee4f9f801e3e7a7bfc00f1efd3e0e0078f828b7f003c2df4f85801e3e12296c00f0a5900860078020a26b08849f250079dca44d47624e5d8a32401a717ce2f1cba089c7574e2f848208bc7174fcb801e3f2a8c3c549228146167728ecf048a34ba8bfc9dd00c62c6a8bdc4bd0d6945be24584911fb145b605280a722d7003c8a68f469a0b38cc11f8d1e8eef1ddc72b8d05048a39823bbd16b0eee3c9a8b5c241047e357a87cc5d50b9e299a577d0f913d12bb65768aef084a10bc57d4aed886210ec2218aec95df2c3c21c8aeea2c33a1468d82391d39457e89e90a4830f17946078186a2b71a240da81b9024e0b628abc6c9292145460b89144a2931aac3835145836e06cc94f514189a24b1a843c00f036e49b21bdc23f1c5d04d6255810f06820b748438134801f003c1bd513f866a2b7289dc487033d44de19b8adc98a3068462851358d2a3bb22e6c157067a139c2e651339c6a432e5fd836917b5149617682988a2f1af46ca437b8a4a145c2ee837a908b0ccc37a437b86f6211486551279dde3b5c722c2411c89316e828810686f70dec62d825d04ae238a7f2c4bd1fca4cf2708c709070638427a0c33914e53a362e781068dd33d043748e8d045e3bba007c00f0bfe316a538c3dd1f661002294c4f7239e05f42948a710f5940f68e380ff09ea1124281815f0d9217440c048938952224ca0f4e379066388a58bc0f501fa13dc41691e3103920ce3318833056d1f063e091228c07180c145900e90070604053930e898313041a2835a86f3042427a84b7238e0c0c81b81a710ce4b641bc8149162e313a14ac2f3050e0ac414a944d10651c66345903c8acb070485944fb85de049c8eb81cb037e2edc1054155a56e429458540e7856e07ec70b40e58df64df427d90771c6d016635e84a5088a0b7416484fd1006424c8ac80590aca039407381550e324d6a1b9d015060a1bf407e81a7215e12f41b981f311b5430e13e90c2a23f504496947e389d60cd43f150a78612429a743c2171d0d41ee27485069e77189479d4ea38476089474e8ea30d2a3a4a7a0c6e9044208ec75b4e35a47a3d04730822f1c693d0611382411d6d3bc6218842b15253bae83d8ef10c4a3d02773ceeb1dca18547734eeb8c3e18647754f3b8c3a188c79d4d71936a000c5504d6d845e35b266eccdd19aa09146b84cdd848208fc66e4e83844233842298d18873b08e41168d9d08a63a0a1b2c36506ce0e746ddcdbb046646ca6ddcdb3047636ea889c2451ddd443e1168e8099d333b4677823319d10e761ce83628c072be46f8442797f611c4048821d181e180c8ca442188424b7c213510d8d7a2d2a885ccdf13c54346868898aa04b133c8124f518d8a3d426c7d223041e001c9124cdf9b1e2c92465c8d5119531de9f48c769197232c56f843515f531de0eb94dc8f2b196c27784f70b0e40a49fa84550daa038c1bf85c90f29215e4a580cfa456249a064d2c918ee03240678cde8e830d1c8da88570e812e5e1a68b972459442630f8ecea20b16448d8439180f20e4287ec4a921f943fe15b80dd056143f6a0f900d8ce61efc931900ca1f743ec24b83b10b7d43ee7ba841d09c227927e5c6c91f960cb2274c4e909ce04ca87cc2d113a943ce4a68003123d43a654090e9135543c648f834d129d43a60318a64a17304240bc4ef9887242e2754cea91df13fde1a38ff6a1ab4a140834459894a11626b0cd5f0da23582868c2d112dd426e08b834d21364282862c4ab021e463c96850c385da0aca85fc5b50c1d42f628387bb217a092c81889fca17b26bc827899ea173110c4ea4bb7807a00ec15b4819860a41ac83281d904b648c412c82191032419a3e1c1b903662eda080c4b70f86040498250b38cc60ada7c0c43f1f0141fe7d38b8d0561411e2178aa8886f06e487f442d86ce4a2a213c437085a109a21bc977087a2572210d047086e1082823c96f085a25a26acd08104a24f9a169c28b05a5350e6ac8d430d2a35825f6d30b1e0519760e7825b17d90d8e1b1865ca01b1efc3d994d89fb713ac8234df1a95a5342123c33d048d2f5ea1e8fda8f9f18643e741a586860692309c55d0c252f361bd92e4914f0b8445349018a6224025a1c2ff17992bce5a1883e94774d3c41f460787fa181a4c1cdf115e5236e8068a3a8d471a8c83f430d861a236a309c61313052f3e5e78bd6a14f2f4c36e86b4a14b02fc00791d4a1171b349054421884225da23cc0bf08f1130e1a284c289830d14260504fa09e441a844d24f151141e632d8adc97ff10bc54c4ba18e024df243dc7fb174220120bdc10509ee05ea261c35d09831e1443d8f97209a130c2608bfea0ef0c243319244a0db1bec8368663288141be24f89de9dc3369477084531dd9389e24f93809c4719f4711865f1c4d38c632a8adc90bb139c2e7885d1e912d2e2758b4a95bb13ac83745958df60bcc344859521e24f522cdc4b91c2e0bcc9f4859b15ba0bcc718417b814e05ea718ce310cbe461a219c67d0dfa49040078432a0df4a54969506d8df64df2834c33b05be0d6a82fc4ab05ba209c89144a3887e10e4545413b894604ea823c85d283d40ce3238e1ca05f17f451c408b89e6022a80cc60d274d3dde0fe86b681d3) (ReplayFast.packedGroup 6 0x43ac21041ada25e48d442b418b953e0b4455e40b5837206cc07e830b055d022e04582c9020e49c40d6408b835a0b2405a89e3020e022c592870305f2062c53f81ad0592041c483881883170b24083833724f209f4807408b835a0b2405a89e3020e0d3c48386fd16460b4457d90ed14fe1b0419b818b0e3e2c640848f51085a022c1b491a509c6313a0c5c1ad061e26140ab810f0592041c3fd8f970822062c58780ab243510b60848f510116469457c8b090d8e076438e430f835a0b2460f8106859306b41879037061e06b44c2811104ea0b2416d82e11646119c58c8459085a038c9b2856511b606fc3a0815f2116444419585dd08de0a8c45c4741930a0b2448381ad05c22c8c2198741221511664c282c9120e06b41708b2308662c943a0922d13c510b625284ef212e1e94098909908b2115c036914715bd0b260d682750e82278c18787c914fe057c21692ef05920602216c4f7060217845fa42c9835a0c040d6874113c61f2453f815f211609d4187890706da2fd428a8dfb0bba1544103842d000e22b40e19171042e0b246c78b2501ba49f23e4c3371fed1d0618781ad120e068c0aa81051f510c3e0d682fb035a1d043e492f7281e0c3c38147c98e8206b40af908b069e241c3e48b2305a22bec05383011cb21c0c364927d17aa2fc414791770a5a029413a9427039a07040b882b7040e363c0458f5a8f9326144f18741035a057c8458907202a0c142338b2516321af41a69159088a129405580af11e22c3c1d1850104ea509c0b881750aca177471d80430f92136426f83db23011f26280841d0c1642a23a0c1ad14fe0cdc3e489e3068e3c4c70081a702e20d9c66f89850e821f923e4c1ad120e05640d192ab22da1f223f2c6fd164513b66a28d2b09da08ec9928d528e3b3d9413142c781ee42940ce41ad956e06b4a3e8a7f058e278c38e89852786211c592471d835a2adca3e8a7f058e278c198c10f066115d60af871886c300049588f6c858f06b47a9815921d62c3c483842515f613dca1c8b71020a029c5d241ad956e0ce455b871d13c606b453f8f53130a09b408382dd02b2241c3f2801727ce2284587821704fa0b1c591867d1ab231cc21289e515f6029c27b8181018b00ec06242c782220b741b08789212e42c43d987850ede19cc25887f5220215d46c982c68fcb2adc5928343123506b60838ab706661f944c282dd067609b48de8efb1d9607fc0fe81e703e23c3465f8e6f1c96242c0d647e58e3a3d4c4f1471d820e045c55b89d5161e1f945778331103e29fc3c28f9720624ffc38e8b248fcb27545878107022e2adc1a08afb04da0cc453f806316462ec41ae878520621f945924bb186722ada198c26d06660cc2577c26d156d27560838117156e0d0413680af03223e5c3c2881f956e0d0440f491b964a246c55b48db88e24a7c2dd8529a2ba0ada187c30f034e03f45d88145023a219c29490c7266e0dcc2688039081a2f62294c30f034e051425e88db03e649ca1bccf5306070c0c4f14373814e2f0a181c9d5137a069c42890af206e00e4181870320ba04745e18ef8860726f4857903700720c0c07e8379034e21449e7837315de01d4294485984da21624ead0f3069e1c3485181a113aa41bc78551c181fa20cc1698b08a0df4f0c08389e308ce41bc8e049d593c6214421c89d501fa47a400750a3a1e60d3c38684231ea6278c851810701fa47a41888149028a046403d80811396129c8e089ad0d9245da8e0c4eb06760cd4a0150f3869e1c227e1c0350fb9058e0b180209f6b425435a4f0b834226b210fc0f11e16088410f8bb29e172fdc1138bae8a7739bc65f8f0b1e1a14ec7874ee5866e2a02292c15f02b61492757c04102de3f648c04e7b99da08ec6784d1199c634941108d1099c708e41168e7a99c343cc4a44c6d99c23abc11c822118d933866708239045a3b92670cce30442344c0978ce09dcb39f40978d9c9d5f31bc1168ca29d073bfc34a8f1c9aab08bc7404ce799ce473c7724ce7844208ec75748b9a38222e411c823b1aaa35742298ce6873b2d441ce93d31f6a088c6cf84531d3522e6770824511710e761ce8e8311713a2e8038e8b045e3dcc7e18ec09d173a2c73e86951d09473e1178e84a3834f4c7da823d1b523c5c2298f24a36f05dca364dbb9b76381c6da82371bc146ce2e0852c962f1a043f782d6801f003c58b4295801e0a5238cc00f0e3113ee00784fa9d0f003c7434d8f801e363a63bc00f18ed46c6007927aa1f7003c87d40bb801e02ea584c00f1611040600781008b2b003c2ca506d801e41b232ec00f0cb9429e00790a68b37003c2cd501b801e406a727c00f1c9d2f0e0078bc283af003c0eb4143801e050a5a6c00f16990676007819c93cb003c4f24e21801e3882342c00f0d093eb60078fac8c13003c3044b99801e2e62234c00f08d10c36007830c9307003c4c148d7801e235a300c00f0c014256007909496e3003c5b851af801e475a7e9c00f1fa546b600794408d47003c3514bad801e2eb28a6c00f22993c1e0078f06a34f003c9d54f09801e3c2243bc00f10ed45de0079176a34b003ca47519f801e49428b2c00f22c942a600790a89bb3003c6ec519b801e4a323f7c00f0fdd20de00788368dbb003c36e43d5801e0f5242ac00f10a9463e00792229207003c481518d801e)) (q (ReplayFast.packedGroup 6 0x3bfc1188d3c97370f0455a802b1bc90ed66678cc3045e32a2172c2bf05ca0ed2596c035022523e65968b9f17362e8c30c88f8992b355c34a8d5c8763102c70b40bd876202f420b4c9389ee49ac977815d28d131ee07e8fea98d3011c021817893ab1234244844f13a9316e241848700d5307e6bc8d6b0482307a62ccc93045e327260fcd6d1af1300e0bc926b00763dfa5dccd7717712ece01b8112976309e42f0437389ee0dcc5d8437b9f2a0dec1168bb2980338a4689823f1d252f267598f23044e397a5e1cd5b1e4608fc72f4bb999ae33541138cda9767089c67f4bb19efe05fa5d6ce2f1b352dde0428ec696d7344c69382211a792c961108d2e964708bc6af4b1f9a26089c67b437b86f6346a121ccdd04852c6600c800b01512c5e01c804102891e2e76b91131a6d0d7e1a1835f0f0a1e2c826907525324122587c4ab1b963c12041c05b01052c260be947902fd2c1e52d8f9d14ed2bee21b916490f714ac43d41138c32044a577d3e9162d2b7e21b8fb4930b06dc74347a58a421e92483c6511309215e0da89068d4706dc42b4565861215922fbc1b90c9e14b227ec04307fa02a2262cbf117590f960ba83e486ef0b8c5bb418d867206320ebc1b503ad06c635086a280b3129426282dd21360ddc0d88058875f17dc1d744c5a126131427e45f1867217c2560c5190366149c2f18bfa956f03c455b8221045e301255bcbf7044a30ea556c31706323af248dc28506bd1e9628e851104ee3f2227fd29f0c6e147a1d3c91b196102b635e9159015e02b21a6c5f91f0502b61a6914b1022402440790970f6619e435e811709fe0b848ba915922021e948588659015a0e9a53fd4390041278e2958edc93ab01ac010498d82e24c7a41ecfed0bca144c41e498b877a0f0c653822719312616192902a92ff0ce419b8a4b0856291a4bbc977175e2ee411d8bb292ef25dc1198241180925de61d823717ed23fe47f80f1187608ac5d9496f87ea0e34854496382861742478cbc717921b445e2472589b613644788725186924964928cd301a63592492c0cd234121ee8338bd28f4b043c258909f22291e3e3c787a510f631ea3c7c0cb0f1d020e8b889250105256608280f70041252e4ac8963129632524b1c2370476325a4acccb5193a08cc662494b848232ba493c2331cb5246e1198c98922b24546748239200924566748de1047e36ca485c5450bc5242607b8105210d0ebe1d7858d2331241e0468065004123e6015811291e3316462b84e491b7300460184e4915b11fc7cc487b81aa31a242bc567236520be14382f1055d207e5298a4f0006268a40cc31122f5205e82986978d2e46b2401c6510d9d1f968298ac08fbf0ef477147c9826610e42128b068f4b03340638c6e8f1f035466c4741887204ca38fc431160d1b6e31486f88d7f1b6435f8aac8db310e421d808a8d7f1afc36394d508862a7a363c475208d1afe0458a9d29aa11d235cd053210115d6221843f139511d62218431154d118e3c287871f2e41348149039122911668bf8132885b3ecc2a785e2884313bc7fd441181c200821b7c4a922190da6298890886c30d841b48edb04423a9a1b4c23b1aa90d867878e99044a3b2a190c21d02ca2792187c5511f990be66248b650472304217bcf3b1dcd0b4631f86410b461c1a14ac5770a5908467658d4504463a620b4c7070375044e29a83bd0aba53b2067d021102d03161088113124e056414a80cf131a022c21c896f09ee0b444a593e70d923dac386867d18e642048b98f5d091a04940b491771ab2029c062880285a30a54089892701162564168833b06c2041a168c43912de09b42758295207e500c32a849f094e25fc231896284230a540898927019e2634417834f03460844155c15922da49aa14ac113124e033c4c683370672252c3ef89588423178480090d10dfa3c9a089c113011506b60b882ae8227044c067898d035a252c108898b08ea0aaa108c6c1066e055ca0f80031fb640443dd8e010c8e195432d877d068e08444bf81070642042486141ad869e033c4c6901513164344a0f800309ee1ef49d690c70b0e4fe44bf4113830a033c4c689590352493c35f867d08ce25fc089894b085e51644bb41139e921ef481487bb0efa3e5c0ab833d066a1b6c81386c10fc6044c94340cf819e0a544a540cf819e25641638927068a06b44358106835b0b1c49381ad05930bcc84642c78116033c4ac82c7024e041c1368f40858f0a544a59173017e0aae2178976852b022c0678959067e0a544bf84670526262a14ac0cf12b20cfc35c8f48819f20bc14a81d9019e249a0ecc4f70555033e14a80cf02be13dc045807702fe4eb40ec8c5b12fd033e14a808b09d6252c06784f7105e0aae0d1815925ae4b340bd80a5058d0a56981808a83b3437c36681ad105e0bcc14a906703b241aa14ac1ad05e60a1c34082b300820a520d6c0ff08a2262ca1481ad0116139c00190d109ee48ac4a58507218e1ef40719370835b262c80f80ff811603fc4bf81ad1ea6277a0d6c6df035a1c0c58f8003249e2ac417b836e835b13ac34082ff097a047c47c80fd106648ac2ba8a7881ff1b7c27a81ad023e471c5b580ff280e154c32a878f05e20aac35e84eb059221ec14986d906722af2164c07d0aea40d20d6c4eb0dbe04242338703131606b44ac924f124e) (q (ReplayFast.packedGroup 6 0xe84244848b0446282c93382f9089506663a1844907da3dc42ab81b3089a1224245827504460664505926711ae2fac2bb419987da074413a82230ed212343fb804b0aae06cc226844f08fe1cac0488021072201e40cc85a50d46303438b86d1180a2e0459e890f025e03120e8c27503a123c65b1824518c1074624583ed0e86012c2248f7103661364226844f0912133411181d1041a01e40108091080e499c46b82f98aee18a417c41d187da1da4245848d0e860a8416a82ad0b4a282c60688f103a2173c3688e77020d07460e88c048e87122423f81e503c60f4a0ccc3ed08924cbc1548557089a0ab450582a30b4a07d411186a30e2e1d0c0cc8c048e8708ec0e8472b8e562d443a14a0b8912112423f83ed165e088c2c9844a844711240788ab70742088a3b4cbf31836112411d8769074230923b4cc1b04722d520e8c3ed04d6012c2ab81b3089a113c245847f184a305c55b872b16c2024401081d1072216940f286a3178e243c3b4419987da1724025855703661134227848b08fe2adc3958b4f012200840e883910b4a07943518a0b033230225bbc17117292d465b0823b169d1cae5a8872b17ed2d4611c824518092c7e117822d16c12b0e26e84cd02f9260614d86b48e372d5c3688b628e2f22b461d8bf711f6310430b80c48e231c346318c4904763042284c0f10447088c5ab8221169d088e116822317ed0fb6244847f079a07ec1e5439d83ea1ada1b1cb1f045a300213ccd191c5a08fc66e402d8bc209e4016427f847233d2028c3ed1f7500b6028802d0b7602142f185510a8a15341b581a704fe4d4c98d427f8b76178c2a8854d0a8a0adc87f81b7041e001c10b803b004109ee0e78f6480a3014413d931f04f601441b3891480a34a84016c27b17624a7c02882a904f62ec494f855117122ec413d929f00a20ab415183631a2209fc01685e1037e18445b58d0f0aa2451467e839d1f3e13d423780850cd2341434785a3164a157429a857f1e9a1f34636875103c6142467f439d8bc200b413d8bb1253e0144156936505460d8c68881791f524cdc0dd870119f62f6418a8ce1272231b2016c02d0bc10dd646591eb15d900b65d8827b03760d8c5d8805104f64a7c15682a304720aa43e98d1104fe367406c802d0e023a045bb8315057611441ba436384fe2ec413d8d1501a639fa13fcbb104f64a7c02882ad26ca0a8c0bc8fa9266e0d8c1ce871b0442339456180d90376150467e85e119f62f64380863305760c6c6708b2504fe04bc2ae871718e21d5c0f1936919fd0e761b18bb104f64a7c02882a31a4a178413d8bb1253e014415683631a523ea499b8d09253e0aa418c82ad02f215448a285e316ee16d427a94e519c231b401e93911f3d0d8e13d8bb1253e01441568179045a088c6d183631dae23640168ec10bc21c041518b77073a114406c82bb06360dd6388827e80a301442f041138aba158c76781e51cd101465d8827b253e0dd47b8805119e606ec01886330c5226045a882391d3a044c7504b5180623a140898e88930300c411682231da6044c767439d99c63aec1118e8e85cf458411682231d9d014613d8bb100a206ec1ce817302d62ec413d929f054e2dac150871b16a21544473834f0c6618a467d8b2519fa178c15d82e7169e3eca028cbb100a10e765d8827b02f2340c13d8bb116a24a7c1ba8f71073a04cc0518b6b0bc22e844c084391635260634a81bb0c662c92491c97d1246000c4c04d199ebe08b466e4729a0aa1ca40744d179a2e08a41168d989a2f367c11f8d969a131c040dd4cf399e6088c11c8e9a9a0f0c546884c9d993a443a3e9c239045a39f238dcd111a710b9e34a871b0fa60b9a67fccff1a0d341667982211a3133f667e8d1e964b346c5928d489a070d9c0dd4cff9a1208846854cfd9a6608846a64cfb842232746954cf78a4e178a66ecf5f1a2e089c67d4b45977a2efc27243ed969e08cc5a2411387da044a66ac23319f9302e7fc8d05045a089c6814be797ce302c1108c428903326c1138ca884f70c0413d85e0863f122c2488cd884f709ec13a831f25422dba18fd0e50c5209d413d831f19a909ee2a685e30b6a16ec13d827508ca0c7e021919d04cd09ee2a685e3063e50d422485b70b7216ec2f0827b27664edc0f7431f8b6e16e42f0870119ae12040f7831e89031204248921099af11fc2459210993b08e41108d1688cb337466b8c9d219609d494f8cd51fea0ff429086330dfe150423293ad02e20c9c05280a717760a340108483090a33a60ed857688cb4a7c7fa83fd07fe148428e851b043e2dd43678fd91d5e11940b680a7231a120c242857700ca017c5984cdda19632743808cd50a9a09d410f929f16ea19a45bb864d07fe3abc1808fea99af09d48658c9d19aa087c5ba8cd70a9a337466fc5e309ea3eca66ec10919b9335e13a90cb193a335410f929f16ea134c2718eaf19ae33762a685d70bee0c041574cd7a53e05b40284c9d84ea4a7c8658cd50bc20ff48ae85b7193a150410f8b751d5e335c98b84650e06121437c4cd7a196335413a929f043e2dd42a68cd9060a05b41b543e98c4a18641f48cd71da5336664e8ddc99af089c7214cd584ea4a7c1808b6e99a707341314c9d87fe1782433c0a7014a00821b9c86706e52c7e58f8d3c9933232c8b38aec9787187c30c8bc29747) (ReplayFast.packedGroup 6 0x9d402881811f6e4e34082917710c209d41b28b0b005a49ac1b38b5f000d2d867d283251fb12d7e1b2802d09ee2d7a430c8611bf52d7e1b28e7508ca2c2e27184d709ba134c191938c8a4b0a74863817d1fda148c29246219e8e2c2c39b8499254d0d961b2862096b71b24607462184ea2dbc238461b9db2186c31086171e61186e30d8f2e852b122422682948d8f3edc216441d892e12349d1841c88eb1b1c23a808a96af43bc8314b5584ee18fa30dc61b1e652d4e0af84f71c412d4614e91e6969f2d3c6af823b1aa12d3e11e82391e4d2d2613b82510dca1c325a0c16517e226141964b3f8d023ec259ec0910bca303c0f74b3ba29a46ba3c0c4850f01237e04a808d11bd1a5e2a690530a06457434b938c967315347d285410d712cce02d805f04c2435c13442d98fde0b62188c4bd06224412597c5b70d9d09e613c8f5e965706cc0db8bfa963f3bc4554844115192c5e052926a958713dc86d4905a36224140104aab9b9e31f237bc6fb0ded0fae6c383eb1b052a668d88f8a946f05645b84a0d97921c9411782411c65282e05380a503ad278e6e08c590482089c65549d5953202bc4da49bf9ae22a72487c0cb018e31d41208c6a91f706dc98648f98bfe02fc20d48f7808a3f4a478c22f0da23ae2474d3651f5d1f7619c8aaa8f9313fc9864791836e086435c414182820ada3bac15f21161ae23b4c2411ae6032c64f47439b16032c665472b8372278a2f6c453026515f62ae842f087e15f42f647259c822f2238dc23f16c90d8e1b190028e2f3e048d447118e221c5c11882451d251c5e689822f17451c4674a8d3f045a3bfa225c44b171626fc1a38a0c88972e2c529443da1f23a341a38c84882b094471a43f197da0fbc1178eb087df309c7a286951e7d0e760f8839c87db08047bb43919d9a32bc76788711cd101460288fbb047208fc5d743878b8216d45fd4319861201f20a2c2f1011a2c5c0a282f980b6008216ac4dd00ba3dfa0e8d09525d1053603a8020813b09d40f982d503e2053416a82f903ea010c0d981710632027411780f1049a024412789d4813b0b5417c817103ea074404e81f1089206647d38c53184a315c59e8b81078204bc4af4319813a07c422481991f4e30c459a88fb186a0f044af42f985aa074456182ad05420be418c83ed0c8d0b5622481991f4e02740e884d9099a102409983ef16be0fac5b041d183a218d4245848909b218ac20a809d089206647d381b3089a13340ef85771f5a1f220e8c1d103e20b540fa8c2285ab07c460d81f3166611240cc8fa71842027426c848907822a3c56b833314b20fc420a90dc83a30b540f9809d089206647d3839103a210f40978b7d07820e1c547879103be0b743a88c8b11ed10f60f881f3115a0274224819912fa257c21e80c483a30b540e881f30aa211240cc8fa716722cac01a85e11f9a1c341f38b3f0d1e1f721c8c1f3072207d459d439183e207cc16a88ad013a11240fa8b7f186a04bc19c895485ab07440f8848b08fe0ab40fa86b50e19074604e81f10892122c246839103a230a415681f503be0a846328c5d17960b5460c8695057a28da1c8c1f1091611fc1ce41d183e207cc456809d089206647d38b83168231540e883bf12bd027613a809c83a330a40978b40813b112c0e8855103e2027426e84cd07221c440be81d103be010c0f881f3013a22b422481991f4e06cc22781a9214a27548b185e08e231134224863719ae19a21c8c39103e20274226844f05660a640f8848b03be123416b444b813a1d921c8c1d10aa206cc2268489091607d40ef83f10aee0e4429643f189ba136c128832c8723137458a81d0813b074402382a1013a05c417c81f503be15440cc8275072212242f085e30c6e45f44bf8c48872307cc0d980a513aa095c1f381f3089206647d388f8813b07440ef804703e606cc1f8809d04ae122c0e881df091a06cc023839107e203c40f882a105aa136c37c844b04ea1374227848d235e0e0a225c4890916123423f8c2d045a2d6a04ec4dd09b202721f8c1df03ea1224245844b04a215da1c8c4dd09b63e4a0e8c1d105420e4204ec09d13a90e4626e84cd030211240cc8fa703a20a8c3c18391045e0fb4078439183a211240cc8fa705420a8c3ba41d187e2305c266839109ba30ec0e880f1030209345e381f1184a0ab447882bd04a2093c62f8b6d0ac601540e487530ece3f1c18a8c4c87e30e441f8824d03a203c21f8c1f30e86122c24681f105aa1364266844903323e9c1c8840909ba1c4438b872b055a0af438d824518622cd41f88a1107823f54392474387221d92395cb55048a306a38bcc15048a2d4a388cbc5048a2d221c8c2f907da03c41c882ad063208bc5bb4319891611fc0f881f50d6a0fb40788449182e30ec6308319067209d480e439187da03c40fa81f1089206647d381f3115a1c446298c251702305c62b8b3d078204bc1c8831912811c46117839087db010c0d9824d0122093c0f989d4872307d40f8844903323e9c245848d183630c460a8c3503e6077c7a58b3511f60b545e283c1057a24ba17cc4dd09b60caa0ccc19903ee07e44744199833207d40f988e883a32c7c61d823116ad06663a183ed009611247b881b309b2113c26681d1044606641068079080e0244010419983a206642d385a50e2107463a183ed0892)))) (q (q (ReplayFast.packedGroup 6 0x179c78e8f4f0a6e15741e192ce83b704bc6d481711c0d027e04f810d91d63b4204fc5e706e233140ed826b013e361c7288c39187a07f40f482011dfe3d3c7398f1d1d92015429b85ab0b6633ac7058e9f049212b43498695077a0eec0db8fed0ec21e747928f1704ee057c08682c10aa61c6408343718196361a0edcd871a96076c0618cc483b711c4100851f08e209347288f1d0a6e352c01781da83db0edc5c641db983a39ca0ecc1ed1ce504ae3a48f2481bf47e443b40ad815a0db4153898d06e102b601683270b7647e40d880e30b92509c1b382b10aa2499c41b8611102e2f940b881d91f5e069c06f86bb14ea0dfc095892303b6277458e8a33015a2c6a0edc077224627848068998825729d45c98fc109de115c3d08587209a1ef4283812b164e428451e41b18a9a0ab40d89145253e16ec8ae81db089a0f941528be517ba3e0c7d743e5889a0ab40d8929f0b7615342f18051168e451427b85bb22ba15341f291ad162d113615681b1253e16ec2a685e303b6118422f931f01bf037c805840287cb16ec8ae854d271a2c5c84286fb17b9076e15681b1253e16ec2a685e309ee457498f8051168e45141f286fb0d422c5c10b865f11ae076c4ac43e58b7615342f184f7229e1c1c3268696836306c415683e50bc245745ba821f07ee16dc8db4427889a087c0db85bb0a5906c60d882ad07ca084a0d8c2ad07ca2dd410f85210362109a290c5b70b7246da213c2ad07ca087c5ba86330a9a178c1fb8427236e19348a744278d5646dc326847d0a5906c602085211fea15640d88171084d156628e854d229d0f960db85bb0a9a13142f183f707fe0f9459c863307fa3fb4020816f02e2467ca138707229206c435484272152123c9b983cb0e2d109e28e81db05210f961f2851d0bf237cc8a743e582e20244156814310a9076e0ed81dc870f07bc6334321977a089c62441419b2224a46ef400b84ee2c8c5b6838707ca2c8c0058bfb116625dc0a0870702be02445ad85d10bfa1e442cc855880172fec591809107ca05041c3870716b625dc4598b2b167a179421391b7056a4cc4009800b231a2c620a0cb2304ee2fec048897711662cac3a18039281a13dc0a08b331efe3efa0a0c27717f62c8c01c809116560f9410c864104ba0c846dd8171028206a23a1c27717f6190412e87430ed239841198eee87cb0f9413a847087cb0f9441281712765209618082b687cb0d9c9d7942686cf0d9ca13438784ee168c322870104ee2c8c5fd85a30c7e17fc32286fb16ee05c415a890717f6024412d838704ba25dc4598b2b07ca029c190882503512dde13b8dba8483398c1208f4296df2cf46dd4b6d82ea36ea591c27708e118e631c87768d4b00043528eb7048a348a352c22d16450a6614c852303f607d4471821d012a1e3a14cc2b3037e168c2d381f503661e2c3528b6503023e7c0ad947705312d9627b88ca85f300e404682f896c7188c6f74b5f96b24254974852c94c7298c7694b4f8a32149c2ed8b2a964b12148f64b17843a51242f28fe8954b2a942158a8e898b15347d1420f841a073c10781c11f06131258acbd30a591e2e5a7878a8ebf07d43af4ac18a06139243ac33710f921860db8ac090ab2e1c8db8b85171e08cc5ca437380ea0dca3a4ced5047a353a396c58d0e051c3e11c8c748bef08ec1228c6e8adb08ec1178d9c8a4b088465544f39b4208846d244918766187c67343b38c4644221b2ce8b06ca3a8c89a8e8286cb3dcc11d82211d690b9e1738b2485130734144431f863e0d9411c822d1b8d0d963968de0863f1c3c6764295852a381c6f4823919e10a5614a82451cf50a566f0823d19dd0a467bf8b1712b107560ea80df02da509a144d3910419077631986290766235a0eac205005a0a8c15081d510aa081401680df0602075414480430aa200440ee41d5840a037c01683f707fe0c0415082a30aa209d40be81a303aa0c7c14885230b6a16dc2dd8b150df223d440a82990e06438c00986b526aa0992148c2051f8a0756102802d01be02940218551037209d431986290bae07541b28491091e4ba446b828f05223e9438e885704cd07562eb848b089e113414a802103aa235a1b2c205054200b406f83ff02fa0fdc0dc8b6103de19443d288d684230d94108446580963bdc43a8fa700f2169c7794365993a33ea06fc20506ca012c01683f905420a6c2a881b904ea20b488881811f3e51a406f81dd053214543148cd283bb0a2c0ee94770bae1a04344870286cb081415081610059081613a8365000e4a7c23885bb161600b42a6915d0bee1c045ee84f30e91001e1b284650a4a05b4003802d0a9a0fdc2dd8fa50bba17dc19284cb0e02234c5ee40078a4a05d40d381a306ce05b4232809106ca193c13a88b312ee2cf41928205014e438c14691770ada4cfc02f8269000e151c351456d840a029c13a88b30a4a11944bb8b3d064a0a348bb83672441081613a89770a4a22cc2328b3d04320d9c1b2940d10c2151c2fb856d04092186292827512ee22cc2328b3d06ce5012292c27506ca11946dd864f04ea00b42a683ff161605f4821914e86cb11941b2802d04ea14941928c0f120e194441686ed1be24c62292c365161600b427b852503020374430452586ca00b427b827516be14941b54b5f86ce4eba430c4cb06ca2c2c2dd802d09ee) (ReplayFast.packedGroup 6 0x9d42ac818f09960bb20c7c1a304ea06b404584750a420c142ac85e50866063c29a821b02e2122c1598bef102a11849d48b3c84370b3c0d6808b08ea063c29a81a304ea1484182855909da2fbc10d8681037e31da167c2cf035a022c23a818f0a6a068c13a85591fda3d9412c84ed22722fba167c1ad011611d40c785350866068c13a8521060a15642e0825b1fda13b45f783b10aba0b3a276c4610a1612b20c7c1ad011611d40c785208867068c13a81ad011611d429083050ab206dc2768fed0866170491c8bef06da1a9c30d44ed85460ab40d1808b0a421e2c29a86a709da104c30d44ed8346096c86b82cf105a2fbc276850b08c1157615082988ab309d42ac83670dd11566374928911c62fec23a81ad0116509c0b8817506c214d45f7853780861c0c3408c77003a47f229ac6fd0a433b942ac4475835a022c29a81b308ea09d43748367284e069c0e086050c0614842ac447584ea4c440d6808b0a6e11d42acc5cf005d11d61b3827517ea509c0d3853503661a3c0d687031ec60b8423a81c10c0514dea1385e50d1e06b47f685c10b8603cc3814535899644cc13a82ed284d14be1178eb8835b09dc0d693108a433d8c23a82e107cb0f9411782211d8906b60d6827506ce509c37f8701034e068c5f7836108c23d8c19b8a83150227e45cb89aa8a17091411c8eda895b3514695823b1aa511d619b89f885db11c44bb8b3c835b09dc176941d06da11d42388205035911d6176847505174fa40e0900f03960a2c63c446188c200ba23ac2ed0bca2f94a0e912f08ea0cdc87484f70916101a23ac5e505da4de4a0e912f005e1754230848b08ea23cc532448b808602440eb8c77059e28ec245809e88eb179423a88f313a511d61a588f315fd118646c8c2f185a08f459e8d4488bf34e411e8eba88bb08ec72244579dae496c6a8444d9f8a16dc18786fd0df21e0498b4413a01e2fba1f2ce7d04763a521eac1811f3e138403c876a87930de44fd8106870f132c1c343bb82ca0cb21ccc3df29010dce1ec80cb17710dc626b8b5d16890c8619080f086ab057486642c1a56e06d442b83d485032da49df424983720ad20e3c2130b76071c48541dba63e084c2dd81c703b6096c2f185450c85076e2dd940d12f2178a0e3d31f04263e941fb93bb07fe17642eb81b7038d07265858b60838f4bd40af90a8831306241df8cad044232e20c4cee304423ab20a6d0850e0d0436334914f177503d62fe827717f62cac07a84df0b8a1be482985990c7d03d62fe827716462fec5bb809116b603ce281886d0df1033607a814c816303cc9ed40899a1608c4733405585fe445a017c0551da209c40178f2300aa3b440668d8701aa331404481f704ba2fea044ceff00aa3b4470380d31a9605c479380cd1b0e2cac06a8cc505f2016c044802f1e4630ec61f8f0f06aa02c43168f1d0bfe4d5438b913d04ba097c1db8bfb1ce60afc2b087310eb61edc2c282a306c902c623a841303de1bb4384408980aa3b44595802f1e4609c4044825d17f6238c0468e07034605b40b88f2706ce035477f8f0f198a078c17c933f1ce617fc15f9143020d0226086805584ea0154662802f1e46095c1b84055805e3c8c0e38f27005e3c8c1288e9f03b639cc61c8c3d03fa095c0f982011e1e3bfc6c38e511e3a0afc02a80890a6e15840e487590eb61c9c3db82490862110405887150b06062474186990d261ea43fd86d684ab056c01042499e3a14dc7398eff1e1e0afc0178f231c1637b408383bd0d1e3a0c9f482cf1e2e3c942a9864f15f21c120edc02f04aa3c8a0e3c6311e4d00be01781c703be076a0e3ce73038e076e768802f0bce034c06680d504da352c6c38cc503f603b431f86be838f071c662802f01a2032c6a58d871c0e05c41278da903e23a7c0138eff03b304bc03941c783e600ba0a4c535038d03b601e81b3011a0f5c07694d5267e068c8b540eda326069c1b9409f83de0c9459e4033808a4672017c1db198a00bc0fe81db198a00bc0ec809f03b6331401785e71da211c430e8bfb0406394478e853716560be401c88df00b630ec61f839923260edc0548f7f07ce535427b8fbf038e4cfc78b919b227a0c942e8402f813e076c6628eff00b6394461d8c3f005e36a40198249012a03b4140915503563c9429785431e2e0f24997803f232e117422d9087023208042b4814908e205b44b14281813e09647398e510e8e1d4416040ed849239440178da90066027c0ed8cc500b6179c78e8f4f0a6e1574896874b0e9e0adc39787b70b020edc1de8f17007e154c1cf9197210e114409680d701d90926728802f1b5200cc03e809f03b633142f3851f00720be406b82811e3a3d3c29b855d225a1d2c3a782b70e5e1edc2c083b7077a464c78b812d0aa60e7c22880ec805f3bfc0ed8cc504923c741dd87470502076c662803b013e016c12c90871ce6035c06e8ef5057a0bac3a9802f0ece142a1ddc2491e3a076c662809f1dfe39443a8828104b239cc160c1c51e1d0a061008bfa8493027c0ed8cc51ca215e429b855d0c3200bc3a787b70afe160474182491e4900be02d8e51035600bc6a5817112122f6a124c3b7077a2e3478b41db81aa3b4404f8249049e394404f82531ce600a474f851f00e6076c0ff8efe80e74db43ac87230b66014c039842b08820a02124ce510052)) (q (ReplayFast.packedGroup 6 0x1b74396412b9f06073c13040ad8d922f6493e8219036607041478af90d7100b601681d724fa001a016c36704ea06cc003802d02d6070419390cf1536170c0568be5212a3f149b282ad15f63f7477b8409119502b6003802d219e02b41569110815b070400381b302d63e0c381858d0c22156c01684d509b6433c41b831305f6509c1b382750566038c09b94e5015a2fd40e7820d00da04ac09e802f047212b46868d3b192a35741618138827b08ec11e845f1a9e12b46858fc71f424da2095cbf5230a04f40958245035904ae298845f1cd204ac7e386950eda1edc622413d805e401c75f8eed1db60aec09cc6d3127628f4862899e826f04f409c81370ae506b669a8d310da234a20b5c0071f5e00b614d80070546075c0b582a102be539495f818109ee00b47b882111ac209146d78f451e72114c0d642119e5a3c6c6d5863d0bd9075e0b582a30542001c13a81d511c60c8ca7281811f5213dc7b888b9035b1d0422c416b8542396413a81d5000e238c19181bf03820c941468701000e06042378b650b4e12e4a1f917681e308dc01740eb88e22fec4bb88b316dd001e13a830106da075c1809427000e06cc075802d03aa05ac7d28171056615040d6847f091203c40cc877b061a513c1108aad085106b6a13817102da3e940d1802d09ee06b487183b0835b154426a85b719b21bfc455416b82d60c04075802d0c52175c14481d503ae001c0d694691eca02540f1878e835b1c04a1381a31a22084418a8413201e0dd415d87d316d505ae14480eb03aa075c1809427034e001c0df81b3005a13dc933870305160844233816b07aa06b2144c0eb03aa075c18094270346069c00381bf036600b427b86fd0dfe499c1458d11042205740b58f7f062a33845998c6c83af0c04a138007037e06cc075802d09ee075c00081d50dfa1bfc1878fc524ce45a428a85b70b7203cc145816b1efe0acc3d6844d0fe20a220ebc0010602509c00381bf01d615440d9802d09ee07540eb882d056651a42a083490d1e1c04353829909ee0f9c1fe816d060a37745bc8c4118623f0c61a43498a8220b4a3483e70e061dec2eb863328920bb41fe83f703de0c165bd8be7186e2cb461942ed89ee0a661448f9e83af509c00380eb005a13dc0b8816b05161c040eb428b9f8a499c2db85b911ce142427241d7a84e05c400380eb005a1c0c2eb86290faa078c38e41ad89ee4b5c1a78c6d1a0e3d8c05b891e800f06b413a929f000e084a0d6c27501d600b4a34882d036206b41b381d5056106b60758fa504ea4c7a0c7c3fd099605c47f3852881d709d40d6818f0516509c0d381a302da05d40eb809121ae0c1459e923b05da22cc5fc802f18864ad462583490c2e2bcc1f38299020e03ac5c889ea860b11244bb8199008620f495a42ed835a075ca1381a3034e0a2c0c78b3d05da0cdc1a442ed91664ad40d181a7180e0cdc138830483af06b4a13817103ae0b96176802f1b3e08946d141d7835a2fec0218301284e068c0d3828b031e0b9401786e906c20d241b586c10b9e175406284ab169619540758c85014a0d2c37989eb1722041c0eb8aee86972fec59586fd13d20b841b2810703ca1fbca2840eb834e0314001834b01d62c0437e8b0286d73a4c1128ec0869343e42e78305818a03ac4d642e586020f9407181ad05ca04bc19b81ad06020dac0ba81a706c20db45fd828b19c21bf429b90f112590b961b5817502da2adc5fd840703c6098c130808d07ae4d8c99f85bd0c1a22ac871428b860206b49889427000e1c040d381a302e20c1414583e505ca0bb40978349080f101c2928cb4880f08bc11d8ca285db15b427942e5866e3382145d311060a0d840d6942702e2068c0d387010dfe001c180818f05ca3b046d18349195e04bc45f8ce100060a2c176891c8693078c13182610bfe4d22172c02f035a0c049889427000e068c1828171044a3a4c6cf82e504c2078c4ba42e586c20d3c17285ff04c6079431f42e5811a4d5499f8349009e0194652862d1cce04bc1728e9c8763099c1a4d33b26a90c160d69311000e010c37f818f0122435c95a84c9284e05d40b685e50122303c1a7883d11a602dc21789da8533509c9d48460835b06b41b382750f15086e2fb8cb4835b09d43c594270346238c27685e508e22cac10d9037031e07040df81ad05320d24301900f03961c0c15182a108161a447cf8011166608342d288f31f4e0c121a4c18f206e086c13a84710f16238ca1384ed03460a640d68bf506921bfc062810705c227a45038a848693238c2f28bf509d60d2467084ab06ea0b8485e8a8886eb27f4001899086930cdc01785d505da0d1c1a58407132d0d1e522800313410bb61a4834713da43f449542998e021bf40628299020e2e444f58a07150d0a66807923903960a8414c41ad84ea1e2ca1381a311c613b4238821b09ee05cc0d687010dfa0bb491c81cb05330a641d842ed820e10f45c8802f066e2a1a0d6c2750f16509c0b98471038206fc23784f509ee13440d19037031e0c1417686550cd2192c1ba86ff035a1be21bac4f514ea13dc89b8439026627cc5359051134d0c16238900f05460bb645c8740859f06fc0e0846f1ee204247cf421b84ea184447185e5035a23cc1ba41ad91c6179412e88f3193103a607493971b7d001ea13817106ce001c157418fa84e) (q (ReplayFast.packedGroup 6 0x9cc570806324ae2b144b0835901fa285c34482f1072a445c505936484e7001c54883350d8201bc4e48157067a091c57188c7058a1fa4045827306ba2bd43c28a170efa0c7413e8b42858b001c03789c915220cd419e81a91c0101be1238ae310de001c1898a9100de404c3d182c515c101be50b800712c22a4416e833b066a21fc037878715c240a42338ad725264a1c39c865501c6114c1848efd1f4e0ada123c0070662091c5708a910f46211c4e44247800e0cc4548908310261e341b2824713910d960038a91067e1b7c189901306c90cc600386c315220cfc4b08331110a2b82198c961066227241d890d3142d0ec60038a910d861d12198c00706622a420a2d4390342430462880fd02890dde003837712c22b8c0c281a9021e09b41a28339031a378413b808a86ef2b8c1bb94ab15c10dde07e8ae3068a22dc4358a1686eb0a1c179906508e623a410b895886db015421789c8842310bc02a4069842201a44e380070cb627241a889cf0d1e507c44987bd132a40a41cd90e1134901a610889c906a2273c281844906da501c25b865511262654344811f143201a414f911686db08444e4882b12410d461498447138e042419f834306a226944ca865529050846003868f01b21c1c7a98211118a258457182e30d7a0d6c19f834314b6285c41180b301720db415d8ad686db049c4638159212252ec5b88ac313622b121adc00712c20b8c258914b1446203c4098ad702121ecc3c684f5174a48a41ad86550da246ac79a421181b23d4c1b682930422259a1b6c0d91ea60dbc1b3836d067e0dc61a183510caa001c27a815902121a442b58ba5090e01146fb801d06e227c4440943916750dc68fc8e651fa50dbe32d836d06a20a4a1b6c82b12cd0d4625484eb06de0d4495943679056257a1b2cad715c6296c19a90ba81b33d4c06c436186c20cd44f887f314b10d861b08a1520f227c21b0c2df06c2415c52c436185be1f02162ca5b142e1f9c56b40d981b221bc162434f800e1c34000434b808a2cea162ca17105624ba077c8271e0903661a5896100de296c00388a1118e23140ac868f051e422c5ea93cd057614b4242939f15ad01be0038961022212c446488c50ce60b7c19a8bb5067628b41bb873915ae1e143c486550cb2195c07184f50ede1ecc84b8ba5114e0b1434f8649235601bc2b080d9005e03bc2e587b086970b7c413941e830717540174055959e060c2338007159a060c1a58a57151a01544e2833904da4e947a9895d05ba412c5094183800e2b4c5468055138a22ec0c18acd1ea60aec4ae4183800e2b4c2548a8d22461f143c68055138a404c0c1895c8697001c5468055138a056445e833506962b4c2548add2246195432d87c5159a1e3408484f5202615ac8348ba514260114a1c8b708697001c5468055138a1e8c4ae912b21a6284a02ac007151a015452b924f06962b4a02ac007151a0d3c56a8055249e2b4a1a7c00714522a321a5c00709d622f4546834b24561ebc4ae8ad50fd209cc568434b959e001c54690711f2e1eec7a4834a80ab4484568834f12ba0154003867d0d922a34a2e911b169209bc1afc3391d950156003867d0d922a341a0945d0dca284c12d8054869f001c546834f068249f41438a12869f44845688007021e0634546434b88ce2b3204bc1590a0a465404b882286930b741af4347822e12ac16e93b8864732bc1df8ecc861b00e401e8470827304e4182c2b50d560aba180c0070d921c1c09542fb8ca2193415a42ed8612473215dc3390ba50216042854d19be3b1a158d0670d610a662388fed17f50a2e27b8180851305644f242759efe1042130c15f1f09091600388dd08722ffa11ec67d1c6d08de19c9056845b12ac08788a28423234478242058a3233da0ebce9b00e639c20eac4870932429a0d6c007068a0754593806315fe06b4a3f41d5867a0d14844800703aa06140d4924f02be0d141a08a4520ca0a1c0d690cf161107560ea83450682075c0c28077068e0bc49d841d7800e1a0a0eac33d068a0d044ff8a89023e000c07e82f123ca462a0d6c339000e06b403b81b18e0e38320d6c00728fa212a0d3c12f00a62e6a0d1c1a3253e131423841a3800e451415682a9037e068c0d388e3061e1c3435382ec834f001c0d18555228a1c3438486a11c464a9c4c141a38aaa06ec7d1878a82d7140c47686f11f66414a09ec4d109c605fa09cc1b1056104ae0ed80f0800f001c72c8205284e0d9c13a812a81e3449c09c80f11cad04e622e93d6826f0c841b884e482570abc1588171036211c2076c6b10d6e19fc83340ad97da0fbc613852f0d2a0fc2016c22d1d11001e72c8007005a010c13a81b3038202b420683d702562f62056c15f2116509c0d381a3106e0704056802d06ce09d40d980a5027219541518faf0d963e0c09b81cf041e03b42a0860b027903b60768268827b1aec99f82690bce17e43818467027a022c062810700ee12ac4f591230cf2436209ec6bb22820dfc09e85cf09de1b543fd8805209a41d43d38f4908aa11b42529191131104f6221871e827300b4052815f2116509c0b881a3038202b4021836704ea06cc15981d5051e0a342968021026e073c10782f900f209a42fc860b0e06449423281390b9e04f486e844115ad04f677086251e7a3cdc2298dac8273022c03b8574826f) (ReplayFast.packedGroup 6 0x1540ab817b27a2217a02ac145139e05140e98ae708722b2c217918300a901de03b817b04de06c403b80830d9205ec0af826f00de10e456484f70772084203bc17b00de074c13989cb058a01dca4c8246858b074c563817b050b17840c1c3390305091e0e9814515ce057c364806f08722b1c217824684e7074c0bd814515ce01bc39b8f6704da068408382730189020e041817a84e70b74782833921e901d682291f30e7601d20e9c44300dd01d603a8f7e8363020c0d8414582f60ce400381d30dbe1c240a28e0c83a709dc0bd81d3028a0ce46f041d384da05ea0e8c2c9020d06162338ad882cf0cd4000414582f609b40a281850592059a0c2c14508ce05ec03781d1030a12ac1a48a150d7a0ce442e418582ce06140bd8f41125d06160c2817a83a3059c0a2817b00de0614233808315b2031446684a50692041c1ba82f320d6282c300416782f601bc0e98167067e2f020b3c1d302f6074403781a1028a25040b390d313e1074e19c817a83a305ec03781d102f601bc4d2833f03a6271c24f84e71089074e233814483a30ce4261417f800e06a20a2c17b028a05ec03786df0362297c19f817f139a06844b2826d095628d20bfc17b0dbe06c452f806f02ae24f20bdc00704e62a5c037817f09ea13dc5478a8b1e921ef4814817b10722a520bdc00700de09cc54b817f09ea389c275817b03a2291c82790d314010746003817b0f4625440378273152e05fc27a8a8f1e921eec82687bf088a13dc5458e27099e1af427c904b140219e4088879f084a11e402a417f800e01bc1398a970d7a05ec0ac84f9113605fc0d089510956448c3dd87bf209a1ecc0e98a8f088a0a148838679022242b452386e10f3e2a5484585e707460b1432f866320ce1b740e842c5800e0c240ac908b03aa37dc05980b912b22e9473282b7008646ba142c00702f6056444d8a0128720a140828b70850b001ca1c81d3151e05ec0bf81a102b2226c5d282850caa196c54a82f3056e010c5b84285800e01bc0bd817f034225442558285209644dc5234285800e01bc1398a9709d61af40bd817f0342254425591230f7a40a436a85c90f7e1ecc3dd904d152a1c1c3379179241e1a6c2f383311525074e003806f04e62a5c0bd817f0342254425591230f7e1ecc3de90290f76413435e84eb1136119c0848a950e0e2e9433791790bce0a145009439104602341628655241e1b5434d81d315250cc62bc863a858b11ac83e8045090a51dc0104285800e05ec0bf81a102122e942338a9500de09cc54b89510956448c3df87b309d6226c3eb8f551462291c32a84871cca23dc235417f800e05ec0ac889b02fe466c0be427382f6056400b80071f0201ba0bdc00700de128c003806f050a05ec13986c902be13dc1dc8f8082f7001c54b828502be26cc03782c509ee01dc0be80e30662001c142815f136601bc03b84f702fa038c0bd889b08ce49741488a8f12a241447be8a0105b62cfa198c00700de2a5462393ad151d0b1600384a300dd0a1600389b300de291c142937f152d0a1600389b3148e01bc13985fd0dee2a54467941f0f763e5c8da8a0122061344271817d189e038c6238a8e84e7001c7bc806e834b0cdc0174185828a01bc0d284e7093e3d243dd904d1ea64e141398995030a020c92e88d484e7051436f909d036106960a281a520261e8c56d41a582be01bc0d2946b208201dc42082850ae90696139806e830b27349308a1a828b01bc0a2924f06a201ba0a2c06f088606140d2806f088e12a41a882c514b20d9c460833f028a0d82162c06f09d6404c149920506e10696037826f13961af4034844715b2404c0629335034a041a142c15f138e0db46ec946a810751f40378285010644844b3905f143904d609a80d5068d020e037828508ce020c1628a2913290b1633c834306624af2041c06f058a020a198d2f9093e257a162c34317565282041c06f050a057c431892f09d63c143de87c520521e3413b8339100210e47fd82db1422195427b85a3041e19dc0418df6850b02d43f487a3050a273c92e843915950a163d1846704e63d243dd87c5209a1e349c294a9132909ce4e3925d0e8109be003827300d21a3c142870704de01bc7a98277017e17fc1b791f91bee43ec33a8367090e133c97e812a850b0a141398330850b001c347827300de01a49e68495298610e44e1426f84de06c40378351036209ce927806e84df06c4037924f139d06c60378ae9036228a44e641b195d201bc19c81b112ca059c50d90e704de001c383908e84df0b6c93441b1800e06840d8406f800e2a4416289c90676285c1a0827312c209bc570806f050a143a19dc007152201bc52d82c5139243b41bb42c5800e01bc52d82c5030a09bc5708a910663057c18ec01700d10b16003818504de2b8454882c5142e43ac03442c5800e2b8c5488343000e2b8c139826f15c22a44383835a84e709cc7a989c884e7001c1378ae1152201bc52d83770d920e541368339207a285c56b879b0cb61fd2137c007152201bc52d826f06ee27247a9896115c61af41398745142d09ce003826f00de296c548837720962722137c007152201bc52d85030d9219f4a2e91192496420412e927d1692022c19c826f0b9e2fdc6bd802f0bc207240638d28848f13dc871805480df001c03789c902ae2a441238ae3066a))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c23a84831c0111d626484748aa70bbc9fe4541879e372400b45378b1a14b20b1c1b3036e081471a41218242058a29ac7e11fde15ea297c021037e4efa294c24f04a2489a27dd43909f501e603c80168a4b51d413b83048a43041401c81788a1f19542cd420f8612168c107450b82b2141436493e711a617142268485273e414a279c305000113b61848ab287530ea400b43c985fe047c34584bd0d1247020e9c5cf03a5034e12e8257253d031e57580c701a635f2003c0070791133e0038b488997001c55244c5800e37e2225c0070895130e0038b1e896f001c4ea44ad800e26fa251c0072291122e003881e8907001c4bf42d1800e0b420c5c007031505a6003816888f3001c35f4475800e38421c1c007070511ce003898e88db001c5eb446b800e4072230c0072069117e003884a88bb001c7ff4457800e230a22ac00721c1108e0038422872b001c1ca4153800e054a229c00728fd113600393cc887b001c9ca4433800e22ba214c007113d104e00388a88823001c551440b800e26d2204c0071541101e0038a0287e7001c54f43f1800e2a721f7c00711390f960038aa887ab001c52543b9800e28121d8c007154d0dde0038a4c86eb001c4aa4371800e2aba1b7c0070e190db6003895286cf001c4ad4365800e255a1b0c00714a50d7600389ee86b7001c524434d800e24fa1a3c007149d0cee003887c8663001c3834305800e1c2213fc0070e1509ee00389ba84df001c4de4203800e268a0edc007157906a60038ab8829b001c5584139800e2afa08ec007157503d60038a548133001c5284083800e2822028c1fb04060adc2d1820303f63e3415740198032134c26e84d709c609dc07a83fd00a2047494f405181ea175c2a7809900a2168c77b8083212a0d1c314866520ce3e9c1d58fd703c615da028c00701ea0ff413b80510032138c26b84dd09a605a408ec15f271903d600c86ef011f001c00c808f04ee01440af816d190e435c1684099836606dc04c80f5000e06cc0db81b900a2006427184e109ae137428f8e350e0e46dc18240f587fa18dc986405184ee014404ccb2b07fa4512028c0510bae03d400380510bde175c00c84e309c2171c09c809909921b7c308804b1f4e056c0ac8f7f009e07342af810112fe06a40178e091e42370a080c11d020104e60af801880a301442ec85570aa6002a028c5fd0032414c27186f88033001c13783310a9e175c1fc81db0c6e18a48a28019063a04e40a6870700a21e9209ccef706760d1a028c6c90dd619747b240198662153c2eb81db04de18dc8a2805109fe18dc00c8301064a04e200cc0070c6618a431b946926a60064477827f04f6053213fc63702730c2409c41db8662076c13f831d800e09cc41f8fb684ff0cc40ed826f0639076e198827f04ee076a1a4c007067221d213fc33107f2153c13783491f4e4d3400385a50366175c80d82770c8646b40b4825d1ede0d34003864302d209742eb944904fe115c3ee842f1dc909fe6a1827f17d90d466808fd6869309bc084936486770ab40c04331866209bc13b878a8663001c13787cb066220fc139804b0aae06cc27b818111e60e6407b810905420a9c156895920fe0f747e880790b4a2c94a0086530e0e3d64674852c866309bc591431d863a2d9c5df823f18950c761f9831c80a32d1c23880511f6d0c763bb83f91f6e2d1438d8c48858b12e458241c78c66071a137c26f07fa0fec16281b30aae0c74198833b1f06421413b800709aa136c16885bd28920d1c38386e8868f168c1848ade867717e42c683fd16a90cc6003809116b6050c13b85f905a10c761628557036609bc18e8091181e050c365858d039e2d64680431d858a3bdc2ab81b304de0ff413b831d000e16340a686e8863b001c13b82c51dee155c0d9826f07fa191431f85f902990b1613783fd0016154c13b800b0c9a2cac5fd8091181e050c1808b590b1218fa137c3fd07ea01141fd88f504de1224227844904e623fc0db8091001600848ef807925d509ce22481991f4d09be1fa83fb09ca091e003883e84233f7c00b41d3867200ba0d8c64d10f105ee1e78016828b14640d9872a81db38641de8e1481070c2407640818102005a03bc16520c101be96f801680d30f6c8f5801680ab2be40e0931a802f01bc0e98159028a020c02a807702f60ca400b806914bd0366179890280df05ec02a814503a601bc0d8912b01b20ca44378a1a81b301540e980d902f506c60e9815903620514041805502f60ca400b806912c9074e0d88083124201dc4d2814500aa05ec19a806f095644ac56e89950caa16544e6865b138e13d40d88083124205ec02a814506da01bc03b89a509560cd456e8655111217240848f9b0906530c58880f483630514041805500ee05ec3ff806f1ea626944e684a9066a06c44e38e31280d06c602a806f028a1ffc0418f53139a12a403b89a502f60cd483c414580aa05140e9817b0106272c0ac831d15c905160bd806f03a601dc52e8145020e06c489580c48363074c04187a31395051602a808303a621bc4e5408380aa01dc0e9817b0106297419e806f249e505457280c5028a041c0c2c11f24e9051604181d302f601bc9278ae500ee29740ab833d20b60612041c17b0106220c037408380de01dc440817b00aa493c8368a5e80ab01bc0a2807714c2) (ReplayFast.packedGroup 6 0x34c050805302ba00c40118087004a009c04480c3049a09442a18d751afe36046c493c10389034e050805302ba00c401180270112030c05181ff03ce35d44388d84814305740188053010e030c5dc405382ba03cc08080310046021c0128027049e094c0698c0b04f2014c11481131d364db42a193c080a7028c05080251c9a38ac71285b300a621c49b6837d0ea61d5c3ac81ff0eba1e4c3bc872306c6085415f831b1c8e07341db807105d21a3c2d441cd870a36fc29f8d99054a39520aec02702ba336c1298031010e33e4685805302ba336c0118d470a8600940698d4d0ac63da20aec0231a8e021c67c854301e604040188025004e057400b83c11a9215140f58d0b183a3f346a6415d804e00c40118d47010e33e42a180f3004a0edc0ae81eb1a16515c1c283e720e630746a6415d81e600c40118087004a04046a38cf91a92150c0d5874d0f2e517c55a40f38062021c013851f049e03ca080c087011e009c01186390a81023e01180270c6a1502043c023010e1502044c0c3049e360a043c1f5004d00c66388031194a021c1ec80231982009c05181f503be07c46618ca1197a15846e78c7d04ae331c65f85b3057e1cc43a9875d0f26085452082a1054632047dc8cc88063008c6608c710062009c1278c7d006609441268cc7194207d45f48c9680671504011c08f004e008c01781010a3e3a940ef81f104ee02243888033055a0a8c6b387291d1e08c469c4101811e009c1278aab01e7032c0688cda811f023c00b802701ab09dc220843f0115023e01382770002023c06a809109910356047802704ee000406a8023005e0dbc279868f0b4e1b7c3768bad0c262832047c08f004e03cc1278c89019635a2079c023202d023e011808f07ea03541fd802704ee00040b6810104a203cc182410191fe2b0427940d581aa155c01381f5036609dc019834f1dee197c7eb84f3210a2be437240d58002009c13b8fa7006619941b7408f804e023c7b8846704ee0d3a047c045233a103401189e300e7032c60f4033800200cc1b7404f805e3d3c128861f175900ce01381f103ea3bdc000836f1fc613ca011c023089203542a785e11cba3f342ee83f907160e5c2d585b7002e00cc36f85030d8e0e640ad8f7f1532013c0e6808f020201ca047ccc7194211043dc4073802e01c4418403381aa13ca011c0d5011e153c0198fa7073e008c0248fa3002e009c1ec83c31f9a0dec0ff8c0b03d60d8c074811300e604bc68b8ce48227399c1148d0a80e701cc0688d1481d3366471581d91c4900ce01980e902b6057406a838f022606cc7e88283069d044e074815d02be51a426b84dd0a9e0354000838f011e39741b783051efe0b1433e8fe106e503a62a780d507f20004089808f004e3e8c074411389b613542a940e9887a0c745868fb681ab09dc013408f87fa00ce01382770bc1009e01387d500660e84224860707fa01142f08861011e169417a408f8a9e11bc24783ad1efe10b2033c3d1002d00ce2a080270a8a00cc01387d5011e03545fc8bf700ce3782047c0270faa2cd459b8c8900cf05b466c4033804e18cc50f40278faa25d41758171005e00cc4a58bfb01aa09746d18e391da60964013853d1cd201969e0936c80671f54175816d02ea05c401983b7005e2cac0cc824700ce082417280d5004e39fc03281f903ca3b041b58e6900a601cc0748dbf1da60a8c39085bd1daa1e4c8c7850d0362174476640658faa0bac0ba897507ae091c033802f041203540b88033033205b41db8b2b0a8212441c685d100ca16f404781e10ae206c4296408f9d9e39a43d5836880cb150401782eb0faa25d41eb824700ce082406a8ecf0a62023c2488e7f0b5e05c401983b729aa3b4c3e78113120239a43e6806503c21ed49aa836b0bd6068416342eb991203546f0406780661f544ba83d704ba05b412c802f08ea13dc0cc8b2b00ce086419181f905d6169457b906b020d0c8e2a0835112dd0bae13685a508f100ce00b802f0066089422087d512ea03542158b35166e252c29d8ca51912097466382590b5a328465f85631f1e1f6c38982eb26d20b0c65e8cbb03f2027c1fa8540806711044ba87d5064610fc019801901150dae017820905ca04bc1b5455389c63772074cda31d7603a4760406781223efc59e80668a7700bc4a58225256a3292291ce9d07823a6a270ce69044a399a104ccaf044a329207cc2770a8225d43ea8045011a082427e81b30aae18fc2708fab1ee212cc1e98ef3092e0eb40ad80f901c2469c3278b5889c300642a0420984ee0822269c6e50609132e6e681711b3d0aa615482b689932d6c18244838c661cca23ac6230c2a3b4a166d05306610046008808d02410aa616682b482df380c1de8e0482833b3c1de8ecc80cf31a459584d309ba135c27084e302ba056c0af90d7120a47cc03381f9055205bc0bc9181003205046f18271081f0f941c8c42f011505060a08deb16e60312154c2a902df05bc14a42a998d2134c26e84d709c2138c0bc84012301019e0ae8c6902be135c5958f7f039a13840ad90d7120a056427184dd09a608341538179041a0c2415482a70aa608742d585230a36013c86b8b2b23020f9c207806708ea1214346907d0dbe0f4c2418fa7072214ec138826d0896132c434865b0f723ca2207c40f18b646ec2414475a54e)) (q (ReplayFast.packedGroup 6 0x8fe1c78016847b0f1400b42398b4a005a11bc5a1002d01fe03f8016846b164c00b42338b16005a118c38d002d08be2cb80168457167c00b42298b1e005a10ec4b3002d086e1d6801682630eac00b410f8972005a038c1b50cb9009e045826f067201c4013810720be09ba038c0710189009e01380c5021e01c61818000804f009c00b812d021e03fc0458071095643b44d6850f15b9009e096802713be119c038410f84de03fc19a90ed135901c613780ff02fe0dbc7f98e0d066a26b2013c071076e09bc096885101fe43b44d6847b066a27a40bf8c891f9e148401340e785e61af41a2810f06720744a50806d0f12118c84b86550262038c073421580da074619c802281ff022c07f84ab22461eec826821504360744427885313d627449c28f871359074610d8215011603fc0e8924f035a2ca44898911067214e210dc215011603fc25591230f760744137813903b605349f98003275a118210ac08b01fe12ac89187bd0b0e1eec0e8821504de04e40ed818b27e64fd400184f72192118210ac08b01fe12ac89187c50f1a074410a81ad294108560e8821d011503fe06281d10116086c114821513d627a407f8c7f05250856062808b09d6493c594922b150a497410a4229818a086c0e8808b04de04e40ed80ff21a9086e04584eb03a23d243de8587043609bc09c81db031648ac9fa800309ee432404c421b83a2022c10d821d93d6111c4f4421b8116127c275924f035a2ca485592bd245619ac083897b15090746182808b043608744f581d102ce26b20e8c46713be3d243dd904d270a0742113c33916950876045821b08ce08745148b20843b022c10d8f490f8a1e3410e92e7020d0876045821b1e921f143c682c908c2528210dc139011613ac233814d04de414491581070592026210ac6d91601048e09194ba841f18441b742098b4e005a0c2c5f50bde419c2ca400786de001c2198379060a022c25e830b01fa061411e8098830b119c0a6843324660f24083400786f20c14003836f016b0b6c0458185020e12f433e80fd1066082400b820f01fa16c423380b50fee169c24b811912664efc297882d1ee1083e05a8e228413045c1a088a4800f0dbc104808b060a001c18584bd016a03f411e4209830a0c12003c00706f21f8c233823714f1038624c849701c107ae1d9802e83cf4b34043c087167900d601a838883cb339c0178ecf044a3a720f0c107018a0b7417081da833307ec24481991012105c00b81e104da130a0f0c4dd09b62ff41de88da83b31364139840083af085c5f88020839b16ec04a908717e208720c4c189004507161de83c3194d06ae75583bf195104be1e78017025e0ef41e18cb0825f0f3c097801682bb0f3c00b802302ba06ac1df8cb30466326a0d5c9271dbd05761e78017077a0f0c1d38022819b05740668cd51a5905766a38e4d046a3b3206ec03b00be3ebc06e9176825f32cc1df8ede81a7034c01141138a9614da080c2331b6d03e66dc82331bcd03ce71f83bd0282347471e40f1891a36c201bc023006e03c41df8e5b044e3aaa078c481004500de4c58022806707d40f9802300660ed401b83bf045e3aaa074c333004503861288c2a81a7086c2fb870e819b08e411f8e3c819704ac950878a8187455c1a4408986720222050c4bb002d023e19b836081130cdc1a3407ba0ce425458a4073a7223dfa032cbfb253e16dc2dc851b0a26109c1c3405396c63872005c07312ee11c4123807b01fa03ac0af882f1b7605d4029800b01120c0403285d1090a12648e3814b247e0a7c93e408980f603f4075805300e613b2029cb2b00a603c41b78423061608f203dc0eb165611c45fd807b010e0564039821901120c94143828f011e014c005820f0c1201940e78d20811f18840ba853481132fec2388091165601ec04389b912b20abc15a927d094603c2043c1590122029c043407397f611c40488b2b061a03ac0af807300f6021e8a68b41235e466c19280e080f705fc6dd407381d62fec2388091165600aa032c44d066203c2029c30501e100de66783bf1e6d00ce1e183bd199a08bc6534031803225aa015c07b019900a62739152804f1fbc93a402592b23e7a011c0870066009c01182510c5e00944f1825700e500962a28fcc8047008c013824d0051008e0118029004e009407c8091000213242678304804700a4011802703d600ac6608c97198e328401b8543049e0282015c02703d600a40118277049e00c401785bb0a8a177c1f380cb1ade00ac6c440318b92032c6b78d8907d600ae6c188731ae900a6011802b0062023c0298cc71e32150c01485e107ce0192029c02b0046014c04485408143307463e40898046330401b8543004e07fc0f58cbd194206ac3a38751038a32fa029c031011e00ac01180270a82014c0ff81eb0bc20f9c0148089025e075c014854300cb0efc4e040538062008c2a0802b004a009c02981eb0046150404780270bc20f9c43980011bf610f45e28fe71b85014e6d381711c0500c601580250046009c01789e30e4a08ac0148e9b0062014c74e8523120235042654053983e00bc29e872503d630746b14031805200bc29e825300ca358a015ce530046393464b8025004e150401580cb1ade094c0ff8db51c9205c4074402582ba00c40298087004a030c6b740899dfa3c044398e6c804b) (q (ReplayFast.packedGroup 6 0xd0c7a9894f103625344818086803f002401a802905be0b7416d801f0f46206c4a3849f0886001c481808a803f22544a681a11c1a1cec00f833081174af44a74035801200a4045803505be29ec27589a9068210bc2218a6d000e17fc3ff85a31e2229f4786884301f614cc2d6857c8117002422182dd0116247c0bf83411c01022e003800905b63d2424f84e70f7a161c3e182b901161fa41c1940281170024273849f05be0ae422594028053002401488870886415c9d28007068609ac817889680530024014808b20be251a045c00904da4e9201ac009128e42d44d4402980123d4c2218007005226a492784c114f61fa453e40298572002424f90571e9249fc1c187bf0ffe1ecc4c989ae8013002404587e114de02d40458f5312920d1c0628a8111160aec0048347111a222c0628a81005227e416f867301163d4c4a4811101ae00d453287e114de037c32a82151fe1037e20f8b0681af0d1c01489f9018a2a0416f80e302121dca01ac3e704ee12c40ac882d158609b404482bb00322cec76690f70d3a035c29f8034811700a44fc8347018a2a0416f89ab01160c1c13680891d823c0c13b836e818b00a44fc8009111a0d1c06289ab20da0d0408b818d000d031600487e1065229bc05ac431000d00a600493c3016a0024344888d068e434c93a91290112008c142817f090e04a4290815b14ca00a496540b5950200241a380b513564f0c04540b590de002204cc277000d022e0bf800480b30ea413c4009801225241a3805915020b8c13680890662423c0454059868e00244a48a830d7a016405a8d95013102d6136834680b300244a4846714ee12945418347135605fc02c89f904da0c2404480e71c1a3784243852481170d1c4fc884d0115026686989f8801302644d5811b034222340138c510e7613dc00480a881332a0c35e80991502114c1a3826d011252847a0846313f2195434088190d66168c182409988a60d1c23b8a82812b04c413c408b85ba246a043c443000d004608783a9002d001e0038011011602640d080c5010e001c0938011016a056406f826d09ee060404c8095060a0ce40e88c491dae07cc177819f049e063c71a40df81be1b6447040df8116004400380990342031478287c50f1a037c08382dd1001037e0458011000e0564a1c8b7103a210fc03f40b5816a02640b88095060a06cc47d40b581ee041404c80e3000e06840628159011600445878b71020d026604a8305296e004204ac00710de022c0038f53018a0044043d05f020d00460088094804f05640d090448023022c0438449029a113c0038159004e026421980b50caa196c0ed8011158620b419b80211892008c3c1805f060a119418482808023022c01380990d82021c224814d093e136426680e300220dfc19b8b9510ca05c48e440b5893e44da043c087012b009c04c85e108ba0692043c00702b2021c05a800702b210cc04a82b513c9025600380bf081d021e27b800702b2009c04c84330a0a021c6288181018a022c071810909560534008837f066e3efc8e58888810f13dc0ac8505010e029405380950339009e21980070a0a037c81d8f53011603142558027027203fc0ed818b0d7a507c3de807720ca136c09a814d010e1e5209ac5050212079ca7240ff81be412c00340df81be009c18240df804e04e408380df000e059404580ff0866422c83b8309220a01ea07fc679000e121c24e84b5097a043c891814d018a1eec2228111033e0e9405f83e481bf062c0ed80270272041c003808b0952507c3df8f530f6603140f09229215a10fc32a814d04a615aa05ac1051585009e364800727ce059421987e1211614a41f280270cfa31cc0cf8f5d090e049421283f310ce068c8534027800e0dbc0a74007804e03fc04580b5000e0dbc0ed941f0f761efc7cb87b302ce041c33991b5026a0264239844d01be1ff4242939f0299059e05a800706de03fc1c8901907c904d604580b5000e076ca0f87bb1f2e009c8da809924ba062a081c3a9082d001e07f867d016a022c0138103013204d40838007140e031209ac0ff016a19f4081809907220f94306802702ae022c2758ec302ce137c06292d10f763e5c47292748207022c05a80ff28b210bc1f240078116009c05a80ff000e446404c92330206053205ac0ff016a04d40039119004e022c07f80b5026a001c217924f25e62c4a09ac0b5004e03fc062813506820bac22a8106826b009c04580b501fe43b409a810685d703140458f0501fe02d40bf87c50f1a1b2488c945d099e20049da94a0816b009c045924f01fe02d41a0833d020e2244542868902ce05fc17e8fb103a20a142908a67045b00a48c6416781fe001c41d40b5845a001c0b3822d000e009c045924f01fe2a1418580b506723c0a116c08b004e08b406242d5866e008a027c04f03d5077600a81dc8523140420e4187921e008a04ac095030d044e0d9811281f303e4702415b89ae0b52058c15b016109061208f2a805304141484011893e00a2004c00900210a161f3828485d313dc1cc42e5a2ae1dd2170c67b10f50b268fc8fca858f26141dd41d9899a076215fc5a305d903668ad80d8856b02941aa42a596a246e214fc165065509260d9824885270edc25f4283876e0e7a00bc3d3002d09e61e5801684e70f3400b426f8726005a129c38b002d) (ReplayFast.packedGroup 6 0x3c625e80f103e60fb48b78e3481e33c248df4037806e05ea050c131002d027e003848911fe0ff4220827880cf024412781b700ce00e4144817f01aa0202033c14f012205c41278277014202a4022814b02fe14146fb80f1090e125c03381ff0232027c1574067800e1104033414b829e09340a583070415052e04880a1015201148e3817102ea4e0c0db81ff238a22b408c814d09aa170c60786cb013e1b743d641198142093c128841b0135028613b8007012205c4127824d036e05440ff80a7051205fc8e293d9004204640a5844101410546126814f0416024412781b7014e0a24183817e829f02440b8824f049a09dc0db809d03e607d40f8804301520a240b6814f09aa137c04f817f238a4f6c9ec8866829f024402181b7051202a4003814d07ea11040bd414d82ea05b447a81ef0926052c0bf4135890e125c13c4129825204d209cc435087e0fc2094cba9174e383409c80070882110c044815f029a13dc935814f255e0ff470c81290c32094470f414f82a20944819414d8bc21dfc70e413984ee04d60298dee825305ec0f98dbc8203086c02e801681ff0c2419840f58d920cc2076c645000d035e12e809480a7014c07680ff18ce24546dd85bb07fa0244080825d0252035c0ae807900fe03d2094c3a9289d040607f8dbb18ce24540db8053166201e403f810081ff03b402981b301fe04a418f804307fa04d4011817b0442082411c836f1bb504d603c822c825306cc9338239003205ec03c803d0202249401881cc820302447d281d7004203dca2540ff836603b40298295190e010c07f825d166201e4138800709ee463400c84010542402a07fc0ff012a03e611c800681db014c07680f9052a4ad464340f980a603b49508551063e178c02185b50b7209b4054808d08320912076cc67122a36ec04885bb0bc2178c11c854f216e0572029c05301da319c6dd85bb0bc2178c2cc810081db014c07682950252010c0e0838081db014c9508551063e010c1c080ed044204d2076cdd1077a0efc6e981fb1905014e07c81b301da0a546438091025200642ab800701fe014c86b836f1c460c12094c129047604d60b781fb004504a65f08e1303f60efc64740ed81f204a40768c93063d04a62a880071f460c3c30e8e090442375a076c0f90086091c1fe8551036604a40b780ed044218a409a8dd11f4a1e44a3e81551c1e0d4c21f84c4826b0ef41df8c8d173e374c0fb81e303923e946fe8dc51bea41ac1ab82bd087e020a094c1fb0c6632441df8e1481f3319c48a8dbb0b760ff406b80f88203153c07cc0f902de0ef408040ff96e637ac3118e1a81eb3c1c06040e7850e000a06bc1c71bf5025617b863f000d00d60cb8027864e000a00fc237000d00261148094800703fc001801f026a0024894802706b629ac13683391782434c06b4027826a0064001801f0b460bf434080e7021e09e48b1817b092e086c03f93d514fd007e09a801f06ba074419c826d004e03fc4f9885b0006006400484ab09d6448c23383090dea1ef44fb9029120627fc1c189f502b2195413b93d3176e19dc07b91ae801b006c00681b3036e0814054851e803f007c01a80f50cf204d40018009004e12ac89185a30f7613e4088846706ee11143d483a301ce043c21c835b003209e2073c43f001100d609a83290007009c0018129006a03fc53440b78752492201ac009006a10fc0738007016e1d8c001882b004d04d6073800682530b8c0778008800700d4094800310de080a05bc3a92985000e1b080350252039c0038009283e1ef42c38003016e04d42fd842f07a904d609a873d02f904d6271919482530024013836102520d7201ac0e7000e00d419885f081b313d40848180806b0d8407a866f004e12c40a980e7000e002419884eb22461eec3de87bf209a40a43d991790bce04d4245813906ba049ca1c8df7006a11ac1e34035887e13d4084833b043a00d406c80bb06b610941ea4139804e04a625891230f7e1ecc27590ad087e26740948376826b03d4013833b026a056482c82ab189e0d741ad882106ed04d601380091c1a03d425891230f7641348bc85e70f7a161c33792f9070602dc13b81791bde072c89c823b04c60234a348e1c82531954085c21d0d2103661298bba816f038c9fa810906ed021e1ed8102809b13bc8d14035a5b2042c3fc92fd04de0132013c00901b200d40134075887e0282013c0d903a20cec013843906b613dc03a4027804e080c245843906b602dc3ff8086822b3dc48598754820f001c11b8058804f009c21c835a804f13dc01340d981b225341a6801f125a50e407f894309ee002440d8107249e247c0ac8823030203ee17c81d081b30d3400f892d001203ec003881b08ce251c24f80d9129e06142ca8b9d0caa1aec11340d98012119c4a3834d01b23d243dd891f01fe250c37381150bce02ac49a894481b300242338947069a3d243de902901f6001c00f892d01b2253c093815905e650e440d81d10672108432a811b976e46ba083c00901c60424623894681ff10e400440fb8c224b0400440e78886002206fc15902fd035e9cc8a6a818b12f444c40b58752106c045c5ff000d007e19c8009003e10fc10e846702121a445dd865504a6022c21c8a688117224c0044035887e0202014c2bf000d007e004802905b60b7416f8035003e)))) (q (q (ReplayFast.packedGroup 6 0x6ae2f98006834f168c003416582ca000a0d2c5f9000d068e2fa8006833b1634003419b8c22183a0cbc641000d06562ec8006831f1664003418d8c6a001a0c5c633000d0616196800282fb0cbc001415f82be000a0bbc28f000505ce308830482df0a3400140b185f2016c05881ae82db06cc1508f8482cf09fc98641638a3e05760198bda82b7173c0d24155860a1ba20a8c5030d9207ba0a5c4e1005d00d60878034827b37ec8ec817a805b00b467e4047804604bc1108046820b0b1408241258fbe3ba2066c0cd077a4c72004c10f001104161b781288203190c00340f18466001a063c643018d03862a785490129037e2a784490742038202bc0570005036685c80df01b10386224929b0ec9028611a80a081b7298c312861d1e3d032634086890661031e7758006814b18a40634071a12a0b32023c04702f501261308002808f07140d54035800e0dbc7754001814a125c00080350006011c0138a9b082d009e0ac8047033605cc01381b7014a049409380db091a14144778f9112b1011e05f8000806b000405f8313000200d401381b72336011c12892e0808f06dc2388047179900d601381b7233600040528497017e00d40248071019218a420d407180762f32024c0a5092e000401380bf006a06dc8cd92670fc20c1498f403584a23dd4a344027806a029408280011ef645340d9802709fe0c140d9851f09fe149c28c8001014a176c0ac84f707b649ac0ca8290804f0004052812501e2466c7bd89588003009c13b800115d900d60b8919b037200d2013c0270002029424681590a0a01240b88041233605dc16085270a5647e49968263169e17f43674049804e000447185e1004e4a7c47185510002029424681590a0a01240b98fbc80934a7c47180a5093204f4156867703761b6c0b44027814a049448481b7233600040138049019617843c540278002009c024c27715d9009e0ac819b02e606dc8cd8001014a04942468f530a0a1e3c01d81af004e11c4241842d0269009e01d8f53014a04940d7919b03f60b3c09a4001814a049409380db091a141400081b9055606544ac82e911de0ad200dc2170005000600d80a5024a03c4000802712b2085c0a540278202009a00dc0a50932125c246848702b214140a8819b02e2006c8a880e100922d3417482b50b86006418286ed04d24764238855700e103868b1815902a2066c00d9151014a04944ac401b82b205440cd80a502e213dc24c848d090e141413b836f060a49f40aa801b05d20ad42e186c50dba03843cc908482ab049424681590a0a3efc4ac81538366397428f4151814a065415581b70069053e1278257015b302c30c837a814b3d1c6fb810501ee02b407b81051e8e05c46fb80a51bee093c0a78df70a3e3974852414f836642920a6c4d306dd04de11b8010823303d4195410d888209ca080c1011d5103c60dc81b723f2000c51780f102030c5c18a8e9081e306e40db91f900063aa451740ad84ee02968a890a4811f51f4001406f80a63782035d09d0005019e45b8002806709dc019836f002900ce0b8801502ea05b40338565011e1a9c354806f0d521a84353856508ce091c18c80a5013a07cc02182a3006601aa052c565063209dc0038305009e027e2218e23011101be123863700dd023e0b8856508ce0c24123801502ea05b403382b7013a010c04786371bb9023e0fa81f30066043c00bd023002d00ce141803280df37742f0809d013d01ae0218101002e05ec24b8f71014a09d201bc039136e06ba00ac17502da05c4033806b011e029c05680f1064238d41fe83f70a9a06f409b84d50c9a3774334810d0c6a01bc5ef8037035e07a400a811881e3019c0b8816d02ea01ac04780a5015a06cc04e81df03ea155412380f109fa0fdc6ee8fd9037a193408681199a023eb2078c06702e205b40ba806b011e02b415181f1013a00cc123817100320fd400381ef0882193403787ac815b0f9c07881f303be07d40f8814d184e02b40a78019000e110c08c414f804623c46d78f3919a23cfc0d38e78829b03c40e08247013a09dc6ee40f1864238d41fe83f7235604dc26a80f10c6a4aba078ce35006e07f47f5408f80d605b40b88067011e0c8471a87d101e20adc8f781fd074200da078c2470109023e0b1806b02ea05b40b88067013a07cc0fa81f10086008c05480f1011e0a8c2aa8f8502970cdc001408f8382023c1238092811f008c8428f830362000c59780e9015a023a078c04303e6008c0f881f500d605c403385110ab63fd407880ad1baa23c46d78f3919a23cfc97f8f4481e3147428880f10cd104660e881a881e33fd428881f503e600cc1c0845b014100ce0fa81f3006605ea035c17502da05c4033831900d603c40f981f503e2010c7f280a902fe023408c913b220904663af855505460c647c2811881e30c641908e350fa23fd412383091f660ac2035c067029603c405380a502e2019c2c883110cfe05fc8a6806b1c6a45a41fe80370c5607a468083ec80d719fc2c880a7014a07cc0ef81f10ebe0e7448c82a31a0209d412b806a8297052c2aa875e8297167471a83fd23f607f401b40f182ea05b40b8806701e2136c26a8f83023238d46ee82fb11ad046600181f305a903c6053817502da05c403380f102fe141408c809d03e21d7c0f783dd1c9d04661908fd91c69) (q (ReplayFast.packedGroup 6 0xd6016815a806300b48a08f150062056c0c24031805a09c4013812f2312450404a8b2b00260244183803105e60082018c027025e01840188ee90c3e3bba016c01304e2009c17583fd07ee04bc016820b0076018405e844104f200c4242803504420d8201dc01304e2009c1fe812f007200b404882fb0042110401685bb0026082c1fe82eb004e00ec13c8031090a00d4110825d010e066a01dc013004e113c016820b0b760bac24783a903920bdc0cd8173018d00b60098271004e0ff4097803907fe0bec175802d042603cc5ba821f1c7e0fa4018821b07520d84376809304aa3f62018c02704f2043c107402d802609c401383fd025e00e41fb83ff05f60c441878247026e01cc538401384e2009c0188013253e0b9c1878619005a036a009c031088213dc0098027051a0d142dd854f027a0a5c4b58161040a0374103403189ee45144798471080a238c22083df0096034c03c8024802709c4013803100264a7c173830f0c3234cc0fb80d1196d004e27b80310882009c1a285bb0a9e04f414b916312d6058409a813f00764094102804100260ad40bf404189ee4514012403188e2238c0fb80d2804f00c401381f903fe002a018c027006206340fc81c6806300c4013816d02e607fc0fc82128063009c01880410d5a083a020c0310a8a0bf427b8545008200c401381ff00b501060f3815f060605aa018c545004e06e40c6818b03c2071c0fb8023018600c418b40278082009c10082d480830124020802700b709c476b805788860222024c057008201242a2816d05420bf4132806480af010403e804902da0bec02d805680fb140c0b9405b88fe122411185091012043202bc049008215141ad82fd09ee009c14182e902b2015c220806880af030402d82d48093009c0ad8041804e13dc04c80310316006420083dd053207ec16a4031813200c40cb878b03560c143744031813200640e39163051e07ec0c480f8804f010401380490062062c0e6800b09ee006420083dd0226054c168403189ee04ac02b824700620ab4131817e806307842a581b302be00c202bc12b0a9600643748401032e1a8c0bb900a8083012404c402782ca01240ae8027036601f421b823903da450404c81c6804f01040b381650a0a012404c8057032e0784013803187fe0fdc0ce8260804f0594018829f004e0a2a02bc04902ce010404c818b001600640c5850503b2069c16881e91fce015a020c54b0a8e15142a490ff056e45042028041058d059e02481d70ace06e45958167230e080a0b3c04903ae07340b3854b0255059e0eb81b902cd07a6198807104290576024822f01e207a404c8a390406057415c41e9845e03c40eb81b91656080c0b3cb2b056205760bb829e82a705dc17b4049809206dc22081e9046a08ac296820302ee0c92069c27101a61e3c068825d1a62185469940498092054c0ae854505820bac0b3850911ce0d4a0b3c441009208240fa832302cd057628f81f511c50126220830d02ba2adc5958bfb0a96091c11a804902ee0d4a0aec1f502b90d8e011833907610c362a282fb05d6080c186416d8a8a0d12001c16d00050d8630890be82cf18440b341558c2205520a8c151000500d63088034827b184409e41058c2204120ccc6110add04de3088198800f04dc00341538c22054a189cbe3000d02de05b8006829b18440a640dd81ba000a164c2c9000503d607a800282330464001422f845e001a089c113000d00c6018800680f701ec0014089862602221aec8b1000d0d6e30887c686af142c00143558a6a000a1a9cb5300050d4649c8002814b029400340cb8196001a1a7c4ed000d01561898054805700ac001429986260a6200cc019000d04ae095800680a30144003407780ee000a0eac1d500050d367f7800286932d7c00343478776000a0e3c1c7000d03ae18980ea83bb077400343458c223e8a1a1c3131f7d0cee5a08002865f1e44001429f853e000a196c7c9000d0cae39b8002865323e4003432791d2000a192cfaf00050c8ea2e800285cb0b9400143218626200a18ec7a5000d0c6e417800286330ebc00341238246000a18bc7e500050b861708002862b13fc003430f8c220c3a188c6111f890c365ec800285a30b4400343078626435a182c3131fd90c0e8ab80028603399400140e5800e039400142fd8c223f3217dc6111cb90bde93e8002801f003c00142f5a07a000a163c2c700050bce5f8800285df41b400342eda116000a175c61122d10b362f480028583184428a42bf8d0a001a15ecfad000d0ae60018b99000d0ad6234800285632d6400342af8cee001a156d2ef00050aae5e98002854318446fd42978c2223f2148d1d1000d0a3e1899468851b184493342878006448400342858652001a141c611255d0a069f3800284ff000ca5f800684ef1ffc003427380064954003426f800e467c0014263903a000a130d0a90005095e8be800684a747e4001424da18e000a11dd103000d08e69e28002846f3a5c0014233862648ea114c44d0005089e9d680028443446c00142199ffa000a10bd0e700050856840800284170c4c7d2420586261792101cf83000507c6366800283df0a5c00141e98432000a0f3c6c9000507862eb800683bf1bec00341db8c6e001a0ebc62f000d07363168006838b18a400341b98c4e001a0d8c5fd000d) (ReplayFast.packedGroup 6 0x8c21c8003068200dca0384670caa115c19c902c806f000c08b8341116a04ca011c037004609dc003826d0872000c4ec8f41132d00de0118277000e03f40338037000603f403380c508ce13a413683330dea129c040403780060cfc21c89d88047008c254803b280e1954003913f05ea00da01dc003004612a400384e90a0e1f143c6803f10b20b6c022803b000e0ccc07480fd023e0b4c02087ac808b31ec04c80ea80830a8c0fd8bed0192078c16b403f81fa00fc08f82f1063608dc1699258807f000c01184a9000e13a428387c50f1a00ee001880108720b7c4cb4023800610e44eb401180061cd2003c02304f6003c13b801108be020c0038277023a470c40688112012119c1b8880f0ee2161c33c811701fa0c2c01d8655056609f416581c3032202ac05783b10132022c134403b800609dc08e83f10942004c7ab83b0800f000c13b811d23862034408900908ce0dc42c3811707e23dc407e830b022a0adc01f86550942064400380af076100460018023001e0fc401d8011007b10941d8403b800604e2019c50100b20ea411780f104ae0afc0194011897a004201bc15f00370bb40018099004a0cc40958043267202a400d86e88047000c011802b8872102a011c099006e00ec21c8003082209dc19b86c1095a10247ed802300565034323403b800600dc04c815f0872104413b827304520c8c25681190056503415240378872000c275922b006e101c57880ab096e10fc05a403783960b32017c003005e00d41b2402f82fe0264017403588720db2019d25f0a590046001811f0752140400f801300221a0417f8f61007e126c257403183a2000c01b402f867201ba016c003019606ea015c003052a0c7c9508914801f003c13d4027854e0a6c1934025800605a419880ca8033071c005400f8006003c1f84013821e041a007c06303510026001809908e24a7c2dd85e3031e038406640038012026400780190066004c17d800300f201fc1164019801e002400181f30132009c0a7808700260b0417d82eb00f201fc0fe801906f6186460582fd037a0d842a782c9026a51d402a4019801e002400181f30132009c0a7801305f601e403f83450a9e04d42df800f0012000c04c801305f601e4040817f1805004e004800303e6026401380131b1a147c1288bc28027003c004800303e60264013804f00f201fc2218089002638d4164817280270024019800f000601e403f81b70122008407b918c8007003c0048099004e05ec1188003002600641288345004a02440a1814d0482185430c8f3e804b002404c800f004e05ec1188019068a093c001818704850066001800f004e05ec11880090132058c1fe82fd0159004e001800f004e05ec11f82310012026417580a1039e0b14680820f0829000e007802702f608fc1188009013200640198003020a0282001c00f00120064019802702f60fec00982310046026402b815f0006093200cc0090132006417582c1001e009c0bd8247001202740d9823100460264221808906a50066009800f004e05ec0d982310046002404c86a5041e027c0b94013801e00241278087013210c42218362801f0354004c0130032009c8b1802d025e00bc0048141024a0cdc007806100be009404a81a50026006427b802f004e00b4004812502820cdc8b1812f001e018402f802508020f7426c800b00560704038402b848e01740e0852d00f600ac155866105250096013819503c2071403881dd0aee0b840bb82f70661003e0af800f12b22b0c0d74009805e004c00c802722c60094018819503c20a3c01a8101065e0cc4004807a806b0094009801922c600c4147815f03c20654017802d09ee09740e281a5014a304c1fb82608063009401780130032009c016812f012a03b48c485c1006206c41988035001500960098019004e00b4097802f09ee009404a80ed080246245fd83dd006200d40d88330806b009c09a9163021e09e424a806112b2419c4c082748063068c0048330804b004c00c8027026a00bc016812f22c613dc0f08031007a091c0f18079004a25644338f7f07ee09d42278fd902de010419081310d0e068c2bb4031802607840ca802f005a13dc00c802707ce04ac5ba821f1c7e0c540e283f700620cdc0af8fd904c2002407a40319d9a38e45d98ed2805f004c00c8027005a0f9c0da81b3036e04ac71f8bcf01e611f407f80c302923b32016c01304da00b40d98b2b082604ac0e2843f085e01a4214402d84da13dc0098019004e00b40bd8541066e057c137843f006100b601a8081005a05fc029402d805a00d4009801922c601fc144402d806a004c03c801922c601fc010844f1efe00b427b80c10a0a00ec19b8343005e00040b083f7214a113c0ac850509ee000418e804122bd00be0098019004e0f9c04a81e5005e097c112814b02923a6a020ca7109ca0af4362832080774294227850509ee004c00c800102c2457c0f7803b06a20c7415e403b804e137c1fb80d7068d00d621f802d04da00c621583b0805b004c00c916309ee0f6c189802d08060af40538291017a022c0588f7f0ca2202a016c013011601a2009c4410b9e00d4013802d012a004c0488307006201140af825d010e096c1fa83fb165607ac1388c07180a39ac76d835109ca10c475f819905860b6419c83b8806b00b401a832302a9))) (q (ReplayFast.packedGroup 6 0x19cc41a806d06fe05ea006c2af00060564002800107e2067c05f803c8017042400180051f3604e410e40018002000c00281388003000c00280010016091421c80b709be00341ca8406801b000c000800b000a10e42048007095613ac28387bf0f6642b40858132801719f40ef810f003e1aba000c007095613ac28387bb0002000c0028245087202d42088407017e40c42054001800e04b4000817f00160cc47068337011d00060058001049202647b69439055228dc02180248017043c00f8e16800b0014003812d013209b4005817f044e0ccc6f0400b800609b4003812d000a0364233809909ea11240ac8c4f00160cc41aa81b1046603a41338039016602a2005c247003a006a004c10f005100160018005000e002416e800b001a2bf458d8011141e2c9a008c003000e2bf416e8099036200440f382e504da0ce40c183250a9e1534760829d27a500460018afd000e0b74403400d8012417c003400b8012001c82f828500060024003800d04d6145c57f833900150036004800705ba09b419c83091d8100260048011050a000c18481a70cda001c096800d04da074419c80991bc205fc0ac80151e0a12ac21c94030f7a289c19f902913ea000417686550602075408d401580060ce413681d11442060c48684250282004c5154011800600240028a3d08722892004c33904da026400480c91dad0026003812d01320022005c1830146076c6a880151c1900266f08f6d02fd00160e88003000a01b400382e300121b0423d89b10265001600382e301de000c003812d02fe0014347884905761162004c003000e0b8c3478011002e0cc414080990046002c00c81c50b7608542f18485092a153c00482788047000c01392a117e9005e00880990059004600b8011000e0b8c3478159048e09b4011828102fa0cc400d8dff053636f200dc175002a006c6088fb30dd1008e001809b003a0cc4195834d02a1007600180910152010c04c812a8023000c34781f101ea007400880a90122006a00ec0012895005e001868f002e003407a812902e2004418080bb1799006e001801502564ce437440178fc21a3c1988129067600460df80150255001e00e801100ea000c00e8035003a13ac018801700461b7c0038159240a006a018c003002e007421c89708023001c0008033002200dc3df87b3002e29d40188579004600ec0e8837506ce196c923403b806601440184033800600c400384f5202603649cf934b25b20e0411e801d000e0ca401940378006005c53a907b003900c600b80230dbe0cc4008801d00620d7401940318006005c00e800702b21414018803701be153c04285e30d2216ec7b883a1065900de21f817a8067000c21c842f12d1005e04c8003002e451401881a7000e1e3c05c8309069e083412c82cf008d00c6001801d000e10e421f842f010225a4017c3a90651005e001802f034e119c01893ef026a005c01c8003000e02a40468df6806300bc00b80790612001c08781a7055e1ad424a8279000610dc01c84671ee2045487f817105f2048200bc309005e043c0d38017000600bc0d3846727de05ea017c43f0039008e001801d005e008c01a402f800e3d4c001802f003a10e44b9402f803a10e4001801d000e0a144b8941f0f8a1e340178a2d10de24c2017c003003a507c3e2878d04fe24c416f8800803b008c00e802f050a2622017c003004600bc49b896d008a0d92017c01d21a6001a00ec03309ea00c401780231052001c0ac803713120cc401f8217000200745dd81230696060201bc00309ea11242828689012e208c7f0800126ca007496c8a7e8067000c0038031024e00bc011898712da0d94414897d0cb600dc1cd88050f4e3e240c9837f0066447201bc00702b200c40008123042e008c1b2882900ee03ec9b240318006008c4b684f1130e24dc339846d005e0d94003800100622ed44be8f9b0caa2d5c43f40318006001c0118987126e19cc236896d06ca20a4018898906ae25f432d80370ff900c60018023130e11b44b68a0f06c900be011898706ca1214017821d12fa00c449b846d0ce61ff45da87eb045241349c289888063001c0ac800100620604243819f00460d94414943901f500c6011802f043a25f424e898709a200c4001802312da0d940038077274208ec4c440318006008c32d896d06ca00ec49b402f800e0564011829309ea00bc0c0803106c900fe0118365066a223a017c02302120a4a011cf53000d004607e8003000e051c0d08179007246748604007800600bc0038023002209dc01f806b0082274c4f3899b008b1af45e84041802200fc0358277000e000c22f826d0672010435e8a730ce22882020c00308be52843c390290f0a3e5c57f8a3f254a131c898403f8006119c336830b04ee03f400386c100820cf401f867115fd010600186c1000e09dc4e989e7067e19c201fc335049649e43fd911e8023000c003803f13a62bf40208157066a0d64008809927860cc439f4041800600fc57e89d3000e09b419c8a4315fe086417a801108b20d0409d403f886a001c04081d080774ae401bd4850fd9008e01780370046001c21c88830006493c13b8219144a0d0404c826d06bd00de0178023000e00dc21c8003035a1b8c22b4037800600bc01b8023000e119c21c81331e921f143c685cd00d652a45134037800e) (q (ReplayFast.packedGroup 4 0x89a002c00300120034002802b0012001c25580010caa44dc00180090e82000c1298009000e12ac89187bf0f6604b4006817f0002195400287d901c6512c19280e70016101c856905108120394208400d8022000c007800d0012001414384390821003e001800d08ce00243a0800300020014004800d09d6001c25585070f7a0044184865f0cc6003c0d385870f76056427c84450f86002c20381110cf21ea417683a30691004600380090956000432a9136801f434c006c003001a11440048007000219543ec80e3028a3d243df87b3019e0dfc0028139048a10e42048f5501f2101c0bd943900f201fc05d802107c6040a006c003000a091400181590a0a001c00484ab00021954002800b07de102409986670cc213ac28387bf0f663d5420383190a5a0f84469913703e1002e21c80098006001400580090489002e0018005086a0fc2004c005001200bc0074009800a119c1b8800b0d7a002408e400b800600141f885d50002195421a8007094a01341bf801300790026001800507e210d400440018006001400084130016003c13d82ef023a00340418af1015602bc1d881390169003600180050002002c00781390421002e00180050002104c1f88159001a06a421a80f909f6000c002800107e2002c1b88435000e04b4041846d122e) (ReplayFast.packedGroup 1 0x1000a001c001400188760002001c00307e1001e2218000800b000c000946503a5000600380010caa00242559137000a001c096800d02fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35804 : (runProg 6 (evenMask 217) (s35804,get4 s35804 0) p35804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h62 h64 h78 h84 h87 h90 h94 h95 h112 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1034 84),Z5663,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1990 u104 104),Z6474,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2827,(R (R (R Z7362 u16 16) u94 94) u95 95),Z2827,Z2827⟩⟩,⟨⟨(R u84 Z187 84),Z4518,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1276 u26 26),(R Z5744 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2227 107),(R Z6755 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),(R Z7570 u95 95),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u90 Z499 90),Z4690,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5832,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6942,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3308,(R Z7738 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5044,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1742,Z6218,Z1742,Z1742⟩,⟨(R Z2651 u20 20),(R (R Z7137 u94 94) u95 95),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1097 22),(R Z5682 u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u40 Z2051 40),Z6542,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2853,Z7398,Z2853,Z2853⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z4564,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u90 Z1341 90),Z5765,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2244 43),(R Z6797 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3079,(R Z7602 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u107 Z551 107),Z4928,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1491,Z5859,Z1491,Z1491⟩,⟨(R u113 Z2514 113),Z6969,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R (R Z7790 u64 64) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z804 78),Z5257,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1782,(R Z6280 u16 16),Z1782,Z1782⟩,⟨Z2671,Z7223,Z2671,Z2671⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4218,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1113 22),Z5702,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z6590 u94 94),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R Z2890 u104 104),Z7430,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z348 u72 72),Z4598,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1368,Z5787,Z1368,Z1368⟩,⟨(R u45 Z2300 45),(R Z6849 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7643 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z608,Z5003,Z608,Z608⟩,⟨Z1578,(R Z6026 u64 64),Z1578,Z1578⟩,⟨(R u49 Z2531 49),Z6999,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R Z7847 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5276,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1853,Z6350,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7308 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4476,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5724,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2201,Z6694,Z2201,Z2201⟩,⟨(R u90 Z2982 90),(R Z7485 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z455,Z4634,Z455,Z455⟩,⟨Z1423,(R Z5808 u112 112),Z1423,Z1423⟩,⟨(R u109 Z2326 109),Z6904,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),Z7669,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z5024 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6086,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7036 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩,⟨⟨(R u84 Z1017 84),Z5300,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1930 109),Z6430,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7334 u16 16) u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1038 84),(R Z5667 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1994,Z6482,Z1994,Z1994⟩,⟨(R u87 Z2831 87),(R (R Z7367 u16 16) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4532,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1283 90),Z5751,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2232 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z7575,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4696 u112 112),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5839,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u49 Z2490 49),Z6947,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7768 u64 64),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z741,(R Z5050 u112 112),Z741,Z741⟩,⟨Z1756,(R Z6240 u16 16),Z1756,Z1756⟩,⟨Z2659,(R Z7142 u94 94),Z2659,Z2659⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4102 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1101 22),Z5687,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u40 Z2055 40),(R Z6566 u64 64),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2868,Z7413,Z2868,Z2868⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4570 u112 112),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1348 90),Z5770,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2248 43),Z6813,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3090,(R (R Z7611 u64 64) u95 95),Z3090,Z3090⟩⟩,⟨⟨(R u107 Z558 107),Z4934,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5870,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u113 Z2518 113),(R Z6973 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R Z7794 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z5262,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u107 Z1815 107),(R (R Z6292 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2675,(R Z7261 u94 94),Z2675,Z2675⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4233 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1119 22),Z5709,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2916,(R Z7444 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u8 Z359 8),(R Z4603 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1385,Z5793,Z1385,Z1385⟩,⟨(R u45 Z2312 45),(R Z6854 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),(R Z7651 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z614,(R Z5007 u112 112),Z614,Z614⟩,⟨Z1585,Z6046,Z1585,Z1585⟩,⟨(R u113 Z2551 113),(R Z7004 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩,⟨⟨(R Z960 u20 20),(R Z5280 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1879,Z6394,Z1879,Z1879⟩,⟨Z2734,(R Z7321 u16 16),Z2734,Z2734⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5729,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2205,Z6713,Z2205,Z2205⟩,⟨(R Z2993 u126 126),(R Z7503 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4652,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5815,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 Z2331 45),(R Z6917 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7681 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z664 109),Z5029,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1671,Z6118,Z1671,Z1671⟩,⟨(R u113 Z2603 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨(R u84 Z1021 84),Z5307,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1949,Z6442,Z1949,Z1949⟩,⟨Z2795,(R Z7339 u16 16),Z2795,Z2795⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5672,Z1042,Z1042⟩,⟨Z2008,(R Z6490 u64 64),Z2008,Z2008⟩,⟨Z2840,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z226 65),Z4538,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1290 90),(R Z5756 u112 112),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2236 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3056,(R Z7587 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u43 Z522 43),Z4709,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 Z1459 84),(R Z5846 u112 112),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u113 Z2506 113),Z6960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,(R (R Z7773 u94 94) u95 95),Z3318,Z3318⟩⟩,⟨⟨(R Z749 u16 16),Z5247,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,(R Z6248 u16 16),Z1771,Z1771⟩,⟨(R u84 Z2663 84),(R Z7176 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1105 22),Z5692,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z6574 u94 94),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2875,Z7419,Z2875,Z2875⟩⟩,⟨⟨(R Z326 u23 23),Z4578,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5775,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2252 43),Z6822,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3100,(R Z7626 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z587 u16 16),Z4994,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1518 u95 95),Z5978,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u49 Z2523 49),Z6978,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,(R Z7809 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5267,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z6304,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2693 49),(R Z7294 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4238,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1178 87),Z5713,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2155,(R (R Z6628 u64 64) u95 95),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z7457 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4618,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z1408 u95 95),Z5798,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2316 109),(R Z6880 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3176 62),(R Z7656 u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z618,Z5012,Z618,Z618⟩,⟨Z1626,Z6056,Z1626,Z1626⟩,⟨(R u113 Z2555 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3498⟩,⟨⟨(R u84 Z970 84),Z5286,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1887,Z6406,Z1887,Z1887⟩,⟨(R u22 Z2750 22),(R Z7325 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3795⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4496 u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5734,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u43 Z2216 43),(R Z6722 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3007 43),(R Z7532 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4662,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5822,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6928 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3258,(R Z7686 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z708 78),Z5033,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1675 u94 94) u95 95),Z6178,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u113 Z2614 113),Z7078,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩,⟨⟨(R u84 Z1026 84),Z5654,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1962,Z6450,Z1962,Z1962⟩,⟨Z2816,(R (R Z7344 u16 16) u94 94),Z2816,Z2816⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4077,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1083 87),Z5676,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2046 u104 104),(R Z6530 u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u40 Z2846 40),(R (R Z7391 u16 16) u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z237 65),Z4552,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1306,Z5761,Z1306,Z1306⟩,⟨(R u107 Z2240 107),Z6786,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3072,(R (R Z7597 u94 94) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u107 Z542 107),Z4726,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,(R Z5853 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2510 113),Z6964,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z7779 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z773 u95 95),Z5252,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1778,(R (R Z6264 u16 16) u95 95),Z1778,Z1778⟩,⟨(R u84 Z2667 84),(R Z7193 u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1109 22),Z5697,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z6585 u94 94),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2884,(R Z7425 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u87 Z343 87),Z4592,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1360,(R Z5780 u112 112),Z1360,Z1360⟩,⟨(R u107 Z2276 107),(R Z6828 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3104,(R Z7632 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z602,Z4998,Z602,Z602⟩,⟨(R u62 (R u22 Z1534 22) 62),Z6002,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u49 Z2527 49),(R Z6983 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,(R Z7829 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5271,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,Z6334,Z1840,Z1840⟩,⟨(R u113 Z2713 113),(R Z7302 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4252,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),Z5719,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2178,Z6676,Z2178,Z2178⟩,⟨(R u62 Z2957 62),(R Z7464 u95 95),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4626,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1412 u95 95),Z5803,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2322 109),Z6889,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7662 u95 95),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5017,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1647 u64 64),(R Z6068 u94 94),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2574,(R Z7030 u64 64),Z2574,Z2574⟩,Z3505⟩,⟨⟨(R u87 Z980 87),Z5291,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 Z1892 45),(R Z6418 u95 95),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2772,(R Z7330 u16 16),Z2772,Z2772⟩,Z3818⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4510,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1236 87),Z5739,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2222 43),(R Z6732 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z7563 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z492 78),Z4678,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1446,Z5827,Z1446,Z1446⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6937 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3263 u95 95),(R (R Z7711 u64 64) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5039,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6198 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z7103,Z2628,Z2628⟩,Z3585⟩,⟨⟨(R u84 Z1030 84),(R Z5658 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1986,(R Z6460 u94 94),Z1986,Z1986⟩,⟨(R u87 Z2820 87),(R (R Z7353 u16 16) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1035 84),Z5664,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1991 u104 104),Z6476,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u87 Z2828 87),(R (R Z7363 u16 16) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z189 u72 72),Z4526,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1278 u26 26),(R Z5746 u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2228 107),(R Z6766 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z7571,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u90 Z501 90),Z4692,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1451 90),Z5834,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6943,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3311 u112 112) u126 126),(R (R Z7740 u64 64) u94 94),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5046,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1749,(R Z6230 u64 64),Z1749,Z1749⟩,⟨(R Z2652 u20 20),(R Z7138 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z4096,Z35,Z35⟩,⟨(R u22 Z1098 22),Z5683,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u40 Z2052 40),Z6550,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2856 40),Z7399,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4566,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1342 90),Z5767,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2245 43),Z6806,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3080,(R Z7603 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z554 107),Z4931,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1509,(R Z5863 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2515 113),(R Z6970 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R Z7791 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z806 78),Z5258,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1784,(R Z6282 u16 16),Z1784,Z1784⟩,⟨(R u84 Z2672 84),(R Z7229 u94 94),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1114 22),Z5704,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z6592 u94 94),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R Z2891 u104 104),Z7431,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u8 Z354 8),Z4600,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1371,Z5790,Z1371,Z1371⟩,⟨(R u45 Z2301 45),(R Z6851 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),Z7645,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z610,Z5004,Z610,Z610⟩,⟨Z1579,(R Z6040 u16 16),Z1579,Z1579⟩,⟨(R u49 Z2532 49),(R Z7000 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z7850 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z936,Z5277,Z936,Z936⟩,⟨(R u40 Z1856 40),Z6354,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u113 Z2725 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4478,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5726,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2202,(R Z6698 u64 64),Z2202,Z2202⟩,⟨(R u90 Z2987 90),(R Z7487 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨Z1432,(R Z5810 u112 112),Z1432,Z1432⟩,⟨(R u109 Z2327 109),Z6905,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R Z7672 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z5025,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1668,Z6094,Z1668,Z1668⟩,⟨(R u49 Z2588 49),(R Z7055 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3531⟩,⟨⟨(R u84 Z1018 84),(R Z5303 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1931 109),Z6434,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7335 u16 16) u95 95),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1039 84),Z5668,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1995 u104 104),Z6484,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u87 Z2832 87),(R (R Z7368 u16 16) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4533 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1284 90),Z5753,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2233 107),(R (R Z6771 u16 16) u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z7576,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4700 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1455 90),Z5840,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2492 49),(R Z6950 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3315 u112 112),(R (R Z7769 u94 94) u95 95),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R Z746 u16 16),Z5051,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,(R Z6242 u16 16),Z1768,Z1768⟩,⟨Z2660,(R (R Z7144 u64 64) u94 94),Z2660,Z2660⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4103 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1102 22),(R Z5688 u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z6568 u64 64),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2870,(R Z7414 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z300,(R Z4571 u112 112),Z300,Z300⟩,⟨(R u90 Z1349 90),Z5771,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2249 43),Z6814,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3091,Z7613,Z3091,Z3091⟩⟩,⟨⟨Z559,Z4936,Z559,Z559⟩,⟨(R (R Z1515 u94 94) u95 95),Z5962,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u113 Z2519 113),(R Z6974 u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R (R Z7795 u64 64) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5263 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),Z6298,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,(R (R Z7264 u64 64) u94 94),Z2681,Z2681⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4234 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1120 22),Z5710,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6600 u64 64) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7453 u94 94) u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4604 u112 112),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1386,Z5795,Z1386,Z1386⟩,⟨(R u109 Z2313 109),(R (R Z6855 u64 64) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3150 109),(R (R Z7652 u94 94) u95 95),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,Z5008,Z615,Z615⟩,⟨Z1588,Z6050,Z1588,Z1588⟩,⟨(R u113 Z2552 113),(R Z7005 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z5281,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1884 u104 104),(R Z6398 u64 64),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z7322 u16 16),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,Z3774⟩⟩,⟨⟨⟨Z139,Z4490,Z139,Z139⟩,⟨Z1201,Z5731,Z1201,Z1201⟩,⟨Z2206,Z6716,Z2206,Z2206⟩,⟨Z2999,Z7508,Z2999,Z2999⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4656 u112 112),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R (R Z1439 u20 20) u26 26),Z5817,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6919 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3238,Z7682,Z3238,Z3238⟩⟩,⟨⟨(R u78 Z698 78),Z5030,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1672 u94 94) u95 95),Z6120,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2604 113),(R (R Z7060 u16 16) u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨(R u84 Z1022 84),Z5309,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u40 Z1955 40),Z6444,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2809 u23 23),(R Z7340 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1051 22),Z5673,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2038,(R Z6492 u64 64),Z2038,Z2038⟩,⟨Z2841,(R Z7379 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),Z4540,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,Z5757,Z1292,Z1292⟩,⟨(R u107 Z2237 107),Z6780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3061,(R Z7588 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u43 Z525 43),Z4711,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1466,Z5847,Z1466,Z1466⟩,⟨(R u113 Z2507 113),Z6961,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3322,(R (R (R Z7775 u64 64) u94 94) u95 95),Z3322,Z3322⟩⟩,⟨⟨Z750,Z5248,Z750,Z750⟩,⟨Z1772,(R Z6256 u16 16),Z1772,Z1772⟩,⟨(R u84 Z2664 84),(R (R Z7179 u16 16) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4112,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1106 22),(R Z5693 u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u40 Z2060 40),(R Z6576 u94 94),(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨Z2877,Z7420,Z2877,Z2877⟩⟩,⟨⟨(R u87 Z340 87),Z4580,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5776,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2270 107),Z6824,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3101,Z7627,Z3101,Z3101⟩⟩,⟨⟨(R Z588 u16 16),Z4995,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u22 Z1521 22),Z5990,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u49 Z2524 49),Z6979,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7812 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5268,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1830 107),(R Z6314 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2694 49),(R Z7295 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4239,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1180 87),Z5714,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2175,Z6638,Z2175,Z2175⟩,⟨Z2942,(R Z7458 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4620,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1409 u95 95),Z5799,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2317 109),(R Z6885 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 Z3177 62),(R Z7657 u94 94),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨(R u45 Z631 45),Z5013,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1627,Z6058,Z1627,Z1627⟩,⟨(R u113 Z2556 113),(R Z7012 u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3500⟩,⟨⟨(R u84 Z971 84),(R Z5287 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1888 u104 104),Z6410,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z7327 u16 16),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩,Z3797⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4498,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u8 Z1221 8),Z5735,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2217 43),Z6724,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3009 43),(R Z7535 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z486 78),Z4664,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),(R Z5823 u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2360 109),Z6933,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u95 95),(R Z7687 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z710 78),Z5035,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1677 u94 94),Z6182,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2616 113),(R Z7081 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3578⟩,⟨⟨(R u84 Z1027 84),Z5655,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1975,Z6454,Z1975,Z1975⟩,⟨(R u87 Z2817 87),(R (R Z7345 u16 16) u95 95),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4078,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1084 87),Z5677,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R Z2047 u104 104),(R Z6534 u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2847,(R Z7392 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z239 65),Z4554,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1335 90),Z5762,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2241 107),Z6788,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3073 u64 64),(R Z7598 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4728,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,(R Z5854 u112 112),Z1477,Z1477⟩,⟨(R u113 Z2511 113),Z6966,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,(R (R Z7781 u64 64) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z774 u95 95),(R Z5253 u112 112),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1779,(R Z6266 u16 16),Z1779,Z1779⟩,⟨Z2668,(R Z7206 u94 94),Z2668,Z2668⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4208,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1110 22),(R Z5698 u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z6586 u94 94),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R Z2887 u104 104),(R Z7426 u95 95),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z344,Z4593,Z344,Z344⟩,⟨Z1361,(R Z5782 u112 112),Z1361,Z1361⟩,⟨(R u107 Z2277 107),(R Z6830 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3105,(R Z7634 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z603,Z4999,Z603,Z603⟩,⟨Z1573,Z6010,Z1573,Z1573⟩,⟨(R u49 Z2528 49),Z6988,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3437,Z7843,Z3437,Z3437⟩⟩,⟨⟨Z883,(R Z5272 u112 112),Z883,Z883⟩,⟨(R u40 Z1843 40),Z6336,(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨(R u113 Z2714 113),(R Z7303 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4470,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),(R Z5720 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2195,Z6682,Z2195,Z2195⟩,⟨(R u62 Z2958 62),Z7469,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4627,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5804,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R Z6892 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7663 u95 95),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5018,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6070 u95 95),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2575,Z7031,Z2575,Z2575⟩,Z3506⟩,⟨⟨(R u87 Z981 87),(R Z5293 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1918 109),(R Z6420 u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2781 u126 126),(R (R Z7331 u16 16) u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3821⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4512,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1245 84),Z5740,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2224 43),Z6736,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),Z7567,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z496 78),Z4680,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1447 84),(R Z5828 u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6938 u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3295,(R (R Z7733 u94 94) u95 95),Z3295,Z3295⟩⟩,⟨⟨(R u78 Z719 78),Z5041,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6200 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2645,(R Z7109 u94 94),Z2645,Z2645⟩,Z3586⟩,⟨⟨(R u84 Z1031 84),Z5659,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1987,(R Z6464 u95 95),Z1987,Z1987⟩,⟨Z2821,(R (R Z7354 u16 16) u95 95),Z2821,Z2821⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1036 84),Z5665,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1992 u104 104),Z6478,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u87 Z2829 87),(R (R Z7365 u16 16) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z194,Z4528,Z194,Z194⟩,⟨(R Z1279 u26 26),Z5747,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2229 107),(R Z6767 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),Z7573,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4693 u112 112),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1452 90),Z5836,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6945 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3312 u126 126),(R (R Z7747 u64 64) u95 95),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨Z724,(R Z5047 u112 112),Z724,Z724⟩,⟨Z1754,(R Z6234 u16 16),Z1754,Z1754⟩,⟨(R Z2653 u20 20),(R Z7140 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1099 22),Z5684,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u40 (R u8 Z2053 8) 40),Z6554,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R u40 Z2859 40),(R Z7402 u94 94),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u78 Z282 78),Z4568,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1343 90),Z5768,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2246 43),(R Z6809 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3083,(R (R Z7604 u64 64) u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u107 Z556 107),(R Z4932 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1510,(R Z5865 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2516 113),Z6971,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,(R Z7792 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z809,Z5259,Z809,Z809⟩,⟨(R u43 Z1789 43),(R Z6288 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2673 84),Z7234,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1115 22),Z5706,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6594 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2892 u104 104),(R Z7433 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4601 u112 112),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1383,(R Z5791 u112 112),Z1383,Z1383⟩,⟨(R u45 Z2308 45),(R Z6852 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3143 109),Z7648,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z612,Z5005,Z612,Z612⟩,⟨Z1582,Z6042,Z1582,Z1582⟩,⟨(R u113 Z2549 113),(R (R Z7001 u94 94) u95 95),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,(R Z7851 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5278,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1866,(R Z6366 u94 94),Z1866,Z1866⟩,⟨(R u113 Z2726 113),(R Z7315 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4482,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1197 87),(R Z5727 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2203,(R Z6710 u64 64),Z2203,Z2203⟩,⟨(R u90 Z2988 90),Z7489,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z463,Z4646,Z463,Z463⟩,⟨(R (R Z1434 u20 20) u26 26),Z5811,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 Z2328 109),(R Z6908 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),Z7678,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z5026,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1669,(R Z6098 u64 64),Z1669,Z1669⟩,⟨(R u49 Z2591 49),(R Z7056 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3553⟩,⟨⟨(R u84 Z1019 84),(R Z5304 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1939,Z6436,Z1939,Z1939⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7336 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1040 84),Z5669,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u40 Z2003 40),Z6486,(R u40 Z2003 40),(R u40 Z2003 40)⟩,⟨(R u87 Z2833 87),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4534 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1286 90),Z5754,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2234 107),(R Z6774 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3047,(R Z7577 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z512,(R Z4706 u112 112),Z512,Z512⟩,⟨(R u84 Z1457 84),Z5842,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u49 Z2496 49),Z6955,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3316 u112 112) u126 126),(R (R Z7771 u94 94) u95 95),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z5053,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,(R Z6244 u16 16),Z1769,Z1769⟩,⟨(R u84 Z2661 84),(R (R Z7151 u64 64) u95 95),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4104 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1103 22),Z5689,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u40 Z2057 40),(R (R Z6570 u94 94) u95 95),(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2871,(R Z7415 u95 95),Z2871,Z2871⟩⟩,⟨⟨(R u8 Z305 8),(R Z4572 u112 112),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1353 90),Z5773,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2250 43),(R Z6817 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3096,(R Z7617 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z565,Z4991,Z565,Z565⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5966 u16 16),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),Z6975,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3415,(R (R Z7796 u64 64) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5264,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),Z6300,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z7283,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩,⟨⟨⟨Z87,(R Z4236 u112 112),Z87,Z87⟩,⟨(R u87 Z1175 87),Z5711,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6614 u95 95),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7454 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4606,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1390,Z5796,Z1390,Z1390⟩,⟨(R u109 Z2314 109),Z6865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),(R Z7653 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z616,Z5009,Z616,Z616⟩,⟨Z1591,Z6052,Z1591,Z1591⟩,⟨(R u113 Z2553 113),(R Z7006 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5282,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1885 u104 104),Z6402,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u62 Z2748 62),(R (R Z7323 u16 16) u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3793⟩⟩,⟨⟨⟨Z141,Z4492,Z141,Z141⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5732,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u43 Z2213 43),Z6718,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3002 43),(R Z7522 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z483 u26 26),Z4658,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),(R Z5818 u112 112),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2334 45),(R Z6920 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3239,Z7683,Z3239,Z3239⟩⟩,⟨⟨(R u78 Z699 78),(R Z5031 u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1673 u94 94) u95 95),Z6154,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2605 113),Z7069,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨(R u84 Z1023 84),Z5311,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u40 Z1956 40),(R Z6446 u64 64),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2810 u23 23),(R Z7341 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1068 u23 23),Z5674,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2043 u104 104),(R Z6498 u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u40 Z2843 40),(R (R Z7382 u16 16) u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4542,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,Z5758,Z1293,Z1293⟩,⟨(R u107 Z2238 107),Z6781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,Z7593,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z530 43),Z4712,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1467,Z5849,Z1467,Z1467⟩,⟨(R u113 Z2508 113),(R Z6962 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R Z7777 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z755,Z5249,Z755,Z755⟩,⟨Z1774,(R (R Z6258 u16 16) u94 94),Z1774,Z1774⟩,⟨Z2665,(R (R Z7187 u16 16) u64 64),Z2665,Z2665⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1107 22),Z5694,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u40 (R u8 Z2062 8) 40),(R Z6582 u94 94),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨Z2879,(R Z7422 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z341,Z4586,Z341,Z341⟩,⟨(R (R u90 Z1358 90) u94 94),Z5778,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2271 107),Z6825,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,Z7628,Z3102,Z3102⟩⟩,⟨⟨(R Z590 u16 16),Z4996,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 Z1523 62),(R Z5994 u94 94),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2525 49),Z6980,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3432,(R (R Z7814 u64 64) u95 95),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5269,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,(R Z6316 u94 94),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4240,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1181 87),Z5716,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2176,(R Z6650 u64 64),Z2176,Z2176⟩,⟨Z2946,(R Z7459 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4624,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1410,Z5801,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6886,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7658 u94 94),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z5015,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1630,Z6062,Z1630,Z1630⟩,⟨(R u113 Z2557 113),Z7018,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3501⟩,⟨⟨(R u84 Z972 84),Z5288,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1889 u104 104),(R Z6414 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7328 u16 16),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4500,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5737,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u43 Z2218 43),Z6727,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3011 43),(R Z7537 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u90 Z488 90),Z4672,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1444 84),Z5824,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6934,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3261 u95 95),(R Z7701 u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u78 Z712 78),(R Z5037 u112 112),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6184,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7086 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3581⟩,⟨⟨(R u84 Z1028 84),Z5656,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1976,Z6456,Z1976,Z1976⟩,⟨Z2818,(R Z7348 u16 16),Z2818,Z2818⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4079,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1093 u86 86),Z5679,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2048,(R Z6536 u94 94),Z2048,Z2048⟩,⟨(R u40 Z2850 40),(R (R Z7394 u16 16) u64 64),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z244,Z4558,Z244,Z244⟩,⟨(R u90 Z1336 90),(R Z5763 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2242,Z6789,Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R Z7600 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4925,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,(R Z5856 u112 112),Z1489,Z1489⟩,⟨(R u113 Z2512 113),Z6967,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z7787 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z775 u95 95),Z5254,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1780,(R Z6268 u16 16),Z1780,Z1780⟩,⟨(R u84 Z2669 84),Z7215,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4214,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1111 22),(R Z5699 u112 112),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u40 Z2066 40),(R Z6587 u94 94),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2888,Z7427,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z345 87),Z4594,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1362,Z5783,Z1362,Z1362⟩,⟨(R u107 Z2278 107),(R Z6839 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7635 u95 95),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z604,Z5001,Z604,Z604⟩,⟨Z1575,Z6014,Z1575,Z1575⟩,⟨(R u49 Z2529 49),(R Z6992 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7844,Z3460,Z3460⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5273,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u40 Z1849 40),(R Z6346 u64 64),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u113 Z2718 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1190 87),Z5721,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2198,(R Z6686 u64 64),Z2198,Z2198⟩,⟨(R Z2970 u26 26),Z7479,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4628,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z5806,Z1419,Z1419⟩,⟨(R u109 Z2324 109),Z6897,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7664 u95 95),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5022,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6072 u95 95),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z7032,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3519⟩,⟨⟨Z982,(R Z5298 u112 112),Z982,Z982⟩,⟨(R u109 Z1924 109),Z6422,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7332 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3823⟩⟩,⟨⟨⟨Z182,Z4514,Z182,Z182⟩,⟨Z1254,Z5742,Z1254,Z1254⟩,⟨(R u43 Z2225 43),(R Z6739 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3031 107),Z7568,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4682,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1448 84),(R Z5829 u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6939,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3297,(R Z7734 u94 94),Z3297,Z3297⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5042 u112 112),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6206,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2649,(R Z7117 u64 64),Z2649,Z2649⟩,Z3589⟩,⟨⟨(R u84 Z1032 84),Z5660,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1988,Z6466,Z1988,Z1988⟩,⟨(R u87 Z2822 87),(R Z7357 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1037 84),Z5666,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1993 u104 104),Z6480,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2830,(R (R Z7366 u16 16) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z200 1),Z4530,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1281 90),Z5749,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2230 107),(R Z6769 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),Z7574,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4694 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5838 u112 112),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6946,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3313 u112 112) u126 126),(R Z7765 u64 64),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨Z736,(R Z5048 u112 112),Z736,Z736⟩,⟨Z1755,(R Z6236 u16 16),Z1755,Z1755⟩,⟨(R Z2654 u20 20),(R Z7141 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4101 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1100 22),Z5686,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u40 Z2054 40),(R Z6565 u64 64),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2867,Z7411,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z291 78),(R Z4569 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1347 90),(R Z5769 u112 112),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2247 43),Z6811,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3089,(R Z7608 u95 95),Z3089,Z3089⟩⟩,⟨⟨(R u107 Z557 107),Z4933,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5867 u112 112),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u113 Z2517 113),Z6972,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3388,(R (R Z7793 u64 64) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z815 78),Z5260,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1807,(R (R Z6290 u16 16) u64 64),Z1807,Z1807⟩,⟨(R u84 Z2674 84),(R Z7258 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1116 22),Z5708,(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6596 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7435 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4602 u112 112),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1384,Z5792,Z1384,Z1384⟩,⟨(R u45 Z2311 45),(R Z6853 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),Z7650,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z613,Z5006,Z613,Z613⟩,⟨Z1584,Z6044,Z1584,Z1584⟩,⟨(R u113 Z2550 113),(R Z7002 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5279,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1867,Z6386,Z1867,Z1867⟩,⟨Z2731,(R Z7320 u16 16),Z2731,Z2731⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4484,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5728,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2204,(R Z6712 u64 64),Z2204,Z2204⟩,⟨(R u90 Z2992 90),(R Z7492 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z474,Z4648,Z474,Z474⟩,⟨(R (R Z1435 u20 20) u26 26),Z5813,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 Z2330 45),Z6913,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),Z7679,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z5028,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1670,(R Z6100 u64 64),Z1670,Z1670⟩,⟨(R u113 Z2602 113),(R Z7058 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3555⟩,⟨⟨(R u84 Z1020 84),(R Z5306 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1943,Z6440,Z1943,Z1943⟩,⟨Z2787,(R Z7338 u16 16),Z2787,Z2787⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1041 84),Z5671,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u40 Z2006 40),Z6488,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2834,(R (R Z7370 u16 16) u95 95),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z225 65),(R Z4536 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1287 90),Z5755,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2235 107),(R Z6775 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,(R Z7579 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z519 43),(R Z4708 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1458,(R Z5843 u112 112),Z1458,Z1458⟩,⟨(R u49 Z2505 49),Z6959,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R Z7772 u94 94) u95 95),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),Z5055,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,(R Z6246 u16 16),Z1770,Z1770⟩,⟨Z2662,(R Z7175 u16 16),Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4106,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1104 22),Z5690,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R (R Z6572 u94 94) u95 95),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2873,Z7418,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z309 8),Z4574,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5774 u112 112),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2251 43),(R Z6820 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3099,Z7623,Z3099,Z3099⟩⟩,⟨⟨Z579,Z4993,Z579,Z579⟩,⟨(R Z1517 u94 94),Z5974,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2522,Z6977,Z2522,Z2522⟩,⟨Z3417,(R Z7808 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5265,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z6302,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z7289 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3724⟩⟩,⟨⟨⟨Z88,Z4237,Z88,Z88⟩,⟨(R u87 Z1177 87),(R Z5712 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6616 u95 95),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7456 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4612,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1407 u95 95),(R Z5797 u112 112),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2315 109),Z6874,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3153 u126 126),(R Z7655 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z617,Z5011,Z617,Z617⟩,⟨Z1625,Z6054,Z1625,Z1625⟩,⟨(R u113 Z2554 113),(R Z7007 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5284,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1886 u104 104),Z6404,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R Z7324 u16 16) u95 95),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z3794⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4494 u112 112),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u22 Z1216 22),(R Z5733 u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2214 43),Z6719,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),(R (R Z7531 u94 94) u95 95),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4660,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5819,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6923 u16 16) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3248,(R Z7684 u64 64),Z3248,Z3248⟩⟩,⟨⟨(R u78 Z702 78),Z5032,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z6172 u16 16),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2612 113),(R Z7073 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩,⟨⟨(R u84 Z1025 84),Z5653,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1959 40),(R Z6448 u64 64),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2815,(R (R Z7342 u16 16) u64 64),Z2815,Z2815⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1082 87),(R Z5675 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2044 u104 104),Z6518,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2844,(R Z7388 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z233 65),Z4550,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,Z5760,Z1299,Z1299⟩,⟨(R u107 Z2239 107),(R Z6784 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3068,(R Z7596 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u43 Z531 43),Z4720,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1468,Z5851,Z1468,Z1468⟩,⟨(R u113 Z2509 113),(R Z6963 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z7778 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z772,Z5250,Z772,Z772⟩,⟨Z1775,(R (R Z6260 u16 16) u94 94),Z1775,Z1775⟩,⟨Z2666,Z7189,Z2666,Z2666⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1108 22),Z5695,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u40 Z2063 40),(R Z6584 u94 94),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨Z2881,Z7424,Z2881,Z2881⟩⟩,⟨⟨(R u87 Z342 87),Z4588,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5779 u112 112),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2272 107),Z6826,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3103,(R Z7629 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z592,(R Z4997 u112 112),Z592,Z592⟩,⟨(R u62 (R u22 Z1528 22) 62),(R Z5996 u94 94),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u49 Z2526 49),(R Z6981 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3433,Z7823,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5270,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R Z6320 u95 95),Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R Z7300 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4244,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1184 87),Z5718,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2177,Z6674,Z2177,Z2177⟩,⟨(R u62 Z2947 62),(R (R Z7460 u64 64) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z406,Z4625,Z406,Z406⟩,⟨(R Z1411 u95 95),(R Z5802 u112 112),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2321 109),Z6888,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7659 u64 64) u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5016 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1636,(R Z6066 u94 94),Z1636,Z1636⟩,⟨(R u113 Z2558 113),Z7027,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3503⟩,⟨⟨(R u87 Z979 87),Z5289,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1890,(R Z6416 u94 94),Z1890,Z1890⟩,⟨Z2763,(R Z7329 u16 16),Z2763,Z2763⟩,Z3800⟩⟩,⟨⟨⟨Z176,Z4504,Z176,Z176⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z5738 u112 112),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u43 Z2221 43),(R Z6730 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R (R Z7538 u64 64) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4676 u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1445,Z5825,Z1445,Z1445⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6936,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3262 u95 95),(R (R Z7704 u64 64) u94 94),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u78 Z715 78),Z5038,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6188,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2626,(R Z7098 u94 94),Z2626,Z2626⟩,Z3582⟩,⟨⟨(R u84 Z1029 84),Z5657,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1979,(R Z6458 u94 94),Z1979,Z1979⟩,⟨Z2819,(R (R Z7352 u16 16) u64 64),Z2819,Z2819⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1096 22),Z5681,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u40 Z2050 40),(R Z6540 u95 95),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2852 40),(R (R Z7396 u16 16) u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z247,Z4562,Z247,Z247⟩,⟨(R u90 Z1337 90),Z5764,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2243 43),(R Z6792 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3077 u64 64),(R Z7601 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4926,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,Z5857,Z1490,Z1490⟩,⟨(R u113 Z2513 113),Z6968,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7788 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z776 u95 95),Z5255,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1781,(R Z6274 u16 16),Z1781,Z1781⟩,⟨(R u84 Z2670 84),(R Z7218 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1112 22),(R Z5701 u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z6588 u94 94),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R Z2889 u104 104),Z7429,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u87 Z346 87),Z4596,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1365,Z5785,Z1365,Z1365⟩,⟨(R Z2294 u112 112),(R (R Z6848 u94 94) u95 95),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7639,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z605,Z5002,Z605,Z605⟩,⟨Z1576,Z6018,Z1576,Z1576⟩,⟨(R u49 Z2530 49),Z6997,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,(R Z7845 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5274,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u40 Z1850 40),(R Z6348 u64 64),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u113 Z2719 113),(R Z7307 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4474,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1193 87),Z5722,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2200,Z6690,Z2200,Z2200⟩,⟨(R u90 Z2976 90),Z7483,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4632 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,(R Z5807 u112 112),Z1420,Z1420⟩,⟨(R u109 Z2325 109),(R Z6900 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7668,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5023,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6074,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R Z7033 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3521⟩,⟨⟨(R u84 Z1016 84),Z5299,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z1925 109),Z6424,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2783 u86 86),(R Z7333 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4516,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1275 u26 26),(R Z5743 u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2226 107),(R Z6747 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),(R Z7569 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z498 78),Z4684,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,(R Z5831 u112 112),Z1449,Z1449⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6941,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3299,(R Z7737 u94 94),Z3299,Z3299⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5043,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1731,Z6214,Z1731,Z1731⟩,⟨(R Z2650 u20 20),(R Z7128 u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3591⟩,⟨⟨(R u84 Z1033 84),Z5662,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1989,Z6468,Z1989,Z1989⟩,⟨(R u87 Z2823 87),(R (R Z7361 u16 16) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35804 ok35804)
