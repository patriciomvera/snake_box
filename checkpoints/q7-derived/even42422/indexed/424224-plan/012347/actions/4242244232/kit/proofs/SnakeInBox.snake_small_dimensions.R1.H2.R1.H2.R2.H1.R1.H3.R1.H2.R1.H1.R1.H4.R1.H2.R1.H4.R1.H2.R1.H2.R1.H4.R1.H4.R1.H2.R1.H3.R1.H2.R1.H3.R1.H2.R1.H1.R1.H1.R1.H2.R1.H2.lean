import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29541 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 209257) (lf 3589) (lf 3589)) (node (lf 46484105) (lf 16515789258796) (lf 46484105) (lf 46484105)) (node (lf 29180138181) (lf 11700575672328) (lf 29180138181) (lf 29180138181)) (node (lf 16806894157) (lf 6697969839011860) (lf 16806894157) (lf 16806894157))) (node (node (lf 40178311) (lf 24470405174) (lf 40178311) (lf 40178311)) (node (lf 8468585999) (lf 26876088372) (lf 8468585999) (lf 8468585999)) (node (lf 13040392777) (lf 8316999112361992) (lf 13040392777) (lf 13040392777)) (node (lf 32408969392) (lf 16380510395452) (lf 32408969392) (lf 32408969392))) (node (node (lf 28097979023) (lf 19352545296) (lf 28097979023) (lf 28097979023)) (node (lf 93751) (lf 14183088299080) (lf 93751) (lf 93751)) (node (lf 114327) (lf 14316489167884) (lf 114327) (lf 114327)) (node (lf 32825953) (lf 8597241167111206) (lf 32825953) (lf 32825953))) (node (node (lf 19382926058506) (lf 14039206893592) (lf 19382926058506) (lf 19382926058506)) (node (lf 8470158879) (lf 15350788818964) (lf 8470158879) (lf 8470158879)) (node (lf 118501) (lf 6626913094231054) (lf 118501) (lf 118501)) (node (lf 197939) (lf 8317004481071152) (lf 197939) (lf 197939)))) (node (node (node (lf 83595) (lf 201607) (lf 83595) (lf 83595)) (node (lf 10492233332311050) (lf 14591647066156) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 105037) (lf 11291504691208) (lf 105037) (lf 105037)) (node (lf 16524545476780) (lf 12254120535076) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 27156618379) (lf 34134096960) (lf 27156618379) (lf 27156618379)) (node (lf 15179472429) (lf 14592978747446) (lf 15179472429) (lf 15179472429)) (node (lf 32401365705) (lf 11427307333644) (lf 32401365705) (lf 32401365705)) (node (lf 32946899156) (lf 6696735035905060) (lf 32946899156) (lf 32946899156))) (node (node (lf 76309) (lf 8458287431325712) (lf 76309) (lf 76309)) (node (lf 8668436978558102) (lf 17482160601164) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 56988313) (lf 13492926047244) (lf 56988313) (lf 56988313)) (node (lf 200969) (lf 8315629286219818) (lf 200969) (lf 200969))) (node (node (lf 21650812559) (lf 21223201822) (lf 21650812559) (lf 21650812559)) (node (lf 17070649) (lf 15348108648484) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 12116141563924) (lf 117349) (lf 117349)) (node (lf 215361) (lf 8598067411450930) (lf 215361) (lf 215361)))) (node (node (node (lf 39129733) (lf 26213899294) (lf 39129733) (lf 39129733)) (node (lf 8200149541) (lf 28476211246) (lf 8200149541) (lf 8200149541)) (node (lf 15146256012484) (lf 6626362533106696) (lf 15146256012484) (lf 15146256012484)) (node (lf 32409243343) (lf 12254925841450) (lf 32409243343) (lf 32409243343))) (node (node (lf 10615537167) (lf 16521179750484) (lf 10615537167) (lf 10615537167)) (node (lf 7395894803) (lf 14183076237376) (lf 7395894803) (lf 7395894803)) (node (lf 109141) (lf 23932724236) (lf 109141) (lf 109141)) (node (lf 64612536) (lf 6626916047021092) (lf 64612536) (lf 64612536))) (node (node (lf 40185491) (lf 11840167893016) (lf 40185491) (lf 40185491)) (node (lf 50166443) (lf 17486992439408) (lf 50166443) (lf 50166443)) (node (lf 128733) (lf 16243326221324) (lf 128733) (lf 128733)) (node (lf 211225) (lf 8597928898754602) (lf 211225) (lf 211225))) (node (node (lf 84643) (lf 8458289310373918) (lf 84643) (lf 84643)) (node (lf 28642218693) (lf 14527771484202) (lf 28642218693) (lf 28642218693)) (node (lf 118375) (lf 11289885689876) (lf 118375) (lf 118375)) (node (lf 210255) (lf 8386824543696952) (lf 210255) (lf 210255)))) (node (node (node (lf 43851399) (lf 26217594924) (lf 43851399) (lf 43851399)) (node (lf 31856089765) (lf 34124382254) (lf 31856089765) (lf 31856089765)) (node (lf 32132404879) (lf 12250347758600) (lf 32132404879) (lf 32132404879)) (node (lf 29679153) (lf 16241460828208) (lf 29679153) (lf 29679153))) (node (node (lf 6581132813) (lf 8947295231422480) (lf 6581132813) (lf 6581132813)) (node (lf 8201201173) (lf 17482429013056) (lf 8201201173) (lf 8201201173)) (node (lf 8600133718083732) (lf 13491046991884) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807942717) (lf 8597928093448228) (lf 16807942717) (lf 16807942717))) (node (node (lf 9857679021583368) (lf 7190139271932952) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16794286637) (lf 29976715276) (lf 16794286637) (lf 16794286637)) (node (lf 49759) (lf 16376747580430) (lf 49759) (lf 49759)) (node (lf 204069) (lf 6697698719199280) (lf 204069) (lf 204069))) (node (node (lf 10347922430116870) (lf 23117978668) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 60661447) (lf 16795918460976) (lf 60661447) (lf 60661447)) (node (lf 120427) (lf 6697145205284884) (lf 120427) (lf 120427)) (node (lf 213345) (lf 8598481070491708) (lf 213345) (lf 213345))))) (node (node (node (node (lf 34311) (lf 197999) (lf 34311) (lf 34311)) (node (lf 24742284452) (lf 7472853885685804) (lf 24742284452) (lf 24742284452)) (node (lf 14870436743304) (lf 12937530972168) (lf 14870436743304) (lf 14870436743304)) (node (lf 16805829165) (lf 8316450967156756) (lf 16805829165) (lf 16805829165))) (node (node (lf 52761221) (lf 27431573568) (lf 52761221) (lf 52761221)) (node (lf 6319525391) (lf 27674057780) (lf 6319525391) (lf 6319525391)) (node (lf 13040392721) (lf 8599298724896776) (lf 13040392721) (lf 13040392721)) (node (lf 30729779) (lf 14319999819844) (lf 30729779) (lf 30729779))) (node (node (lf 12116140825736) (lf 13763241607184) (lf 12116140825736) (lf 12116140825736)) (node (lf 8470160935) (lf 16519547371592) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 12255702310924) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 197891) (lf 7331290957248550) (lf 197891) (lf 197891))) (node (node (lf 58030741) (lf 14588962711576) (lf 58030741) (lf 58030741)) (node (lf 50163359) (lf 28363014180) (lf 50163359) (lf 50163359)) (node (lf 117411) (lf 8316175283941390) (lf 117411) (lf 117411)) (node (lf 219445) (lf 8601228238968880) (lf 219445) (lf 219445)))) (node (node (node (lf 6836920372497540) (lf 215423) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 16103487915146) (lf 16515792429100) (lf 16103487915146) (lf 16103487915146)) (node (lf 14651005453) (lf 12940772145160) (lf 14651005453) (lf 14651005453)) (node (lf 16524543891628) (lf 13491071125540) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9432437527680004) (lf 14595423774792) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 8737020433) (lf 17479207780406) (lf 8737020433) (lf 8737020433)) (node (lf 16520780028104) (lf 12664262633484) (lf 16520780028104) (lf 16520780028104)) (node (lf 126707) (lf 8315216164049956) (lf 126707) (lf 126707))) (node (node (lf 11422413333) (lf 14587881629712) (lf 11422413333) (lf 11422413333)) (node (lf 8739122741) (lf 27681407054) (lf 8739122741) (lf 8739122741)) (node (lf 63069) (lf 12943973445644) (lf 63069) (lf 63069)) (node (lf 198925) (lf 8315766725174314) (lf 198925) (lf 198925))) (node (node (lf 15277240429710) (lf 21223204894) (lf 15277240429710) (lf 15277240429710)) (node (lf 35395) (lf 29973598244) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 14315164835860) (lf 27576869) (lf 27576869)) (node (lf 198981) (lf 8387373494208562) (lf 198981) (lf 198981)))) (node (node (node (lf 51718789) (lf 14044987168798) (lf 51718789) (lf 51718789)) (node (lf 14645748269) (lf 34124365870) (lf 14645748269) (lf 14645748269)) (node (lf 16247379040964) (lf 8385581150655496) (lf 16247379040964) (lf 16247379040964)) (node (lf 17487022118118) (lf 13491876431914) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 21378702983) (lf 51181664) (lf 21378702983) (lf 21378702983)) (node (lf 10774259140945442) (lf 26876088384) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 6128983214411523092) (lf 27959271436) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64073912) (lf 8597240898675748) (lf 64073912) (lf 64073912))) (node (node (lf 41758355) (lf 13764315339800) (lf 41758355) (lf 41758355)) (node (lf 65895083) (lf 15348101308424) (lf 65895083) (lf 65895083)) (node (lf 128715) (lf 16799258171404) (lf 128715) (lf 128715)) (node (lf 218393) (lf 8317828309491754) (lf 218393) (lf 218393))) (node (node (lf 84517) (lf 14589760677918) (lf 84517) (lf 84517)) (node (lf 8036632798268098) (lf 16383600024618) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64872167) (lf 6274245542300692) (lf 64872167) (lf 64872167)) (node (lf 221519) (lf 8317830188539960) (lf 221519) (lf 221519)))) (node (node (node (lf 70153) (lf 27431573550) (lf 70153) (lf 70153)) (node (lf 8316454742348964) (lf 14043220831284) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 8389164252632206) (lf 7331012052807688) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29678129) (lf 12943194355762) (lf 29678129) (lf 29678129))) (node (node (lf 10884489743) (lf 8947707548285968) (lf 10884489743) (lf 10884489743)) (node (lf 15717393941) (lf 17483234322496) (lf 15717393941) (lf 15717393941)) (node (lf 36375) (lf 16789594458124) (lf 36375) (lf 36375)) (node (lf 34291441343) (lf 8599302482993188) (lf 34291441343) (lf 34291441343))) (node (node (lf 21649238665) (lf 14039194304536) (lf 21649238665) (lf 21649238665)) (node (lf 21732014455348) (lf 29979867148) (lf 21732014455348) (lf 21732014455348)) (node (lf 114383) (lf 8314800894396430) (lf 114383) (lf 114383)) (node (lf 200999) (lf 7331292299425840) (lf 200999) (lf 200999))) (node (node (lf 5299825684776764422) (lf 23110641708) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 102985) (lf 15349724510264) (lf 102985) (lf 102985)) (node (lf 62773995) (lf 8315626333429780) (lf 62773995) (lf 62773995)) (node (lf 220075) (lf 16243057807420) (lf 220075) (lf 220075))))) (node (node (node (node (lf 75397) (lf 199029) (lf 75397) (lf 75397)) (node (lf 24742283400) (lf 14041883908140) (lf 24742283400) (lf 24742283400)) (node (lf 20748875) (lf 6202225919532040) (lf 20748875) (lf 20748875)) (node (lf 32408721101) (lf 8317000722974740) (lf 32408721101) (lf 32408721101))) (node (node (lf 7047339141565572) (lf 42778688) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14910510607) (lf 32241664052) (lf 14910510607) (lf 14910510607)) (node (lf 15187874321) (lf 11289062546444) (lf 15187874321) (lf 15187874321)) (node (lf 65922739) (lf 31717382248) (lf 65922739) (lf 65922739))) (node (node (lf 7330465535302792) (lf 16512031162384) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 24878343831) (lf 17481623730248) (lf 24878343831) (lf 24878343831)) (node (lf 23374361) (lf 13492657610764) (lf 23374361) (lf 23374361)) (node (lf 201987) (lf 8597928361883686) (lf 201987) (lf 201987))) (node (node (lf 57768096) (lf 16513108074520) (lf 57768096) (lf 57768096)) (node (lf 34141465758) (lf 29976772656) (lf 34141465758) (lf 34141465758)) (node (lf 118435) (lf 7331287736023054) (lf 118435) (lf 118435)) (node (lf 219447) (lf 8597655094587442) (lf 219447) (lf 219447)))) (node (node (node (lf 9703941) (lf 21915301904) (lf 9703941) (lf 9703941)) (node (lf 6588487181) (lf 25192494) (lf 6588487181) (lf 6588487181)) (node (lf 28105348805) (lf 6203737748031496) (lf 28105348805) (lf 28105348805)) (node (lf 17075330639) (lf 16789606033444) (lf 17075330639) (lf 17075330639))) (node (node (lf 9434640309031940) (lf 14183643782220) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 10703752285149200) (lf 14592981903414) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 16520779501712) (lf 14313536366604) (lf 16520779501712) (lf 16520779501712)) (node (lf 66973427) (lf 6626778608066596) (lf 66973427) (lf 66973427))) (node (node (lf 40184453) (lf 17474107523088) (lf 40184453) (lf 40184453)) (node (lf 10981929802819608) (lf 16521157984340) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 42523) (lf 16242520911884) (lf 42523) (lf 42523)) (node (lf 197903) (lf 12667228024874) (lf 197903) (lf 197903))) (node (node (lf 42286745) (lf 14177439088670) (lf 42286745) (lf 42286745)) (node (lf 104131) (lf 14525086070822) (lf 104131) (lf 104131)) (node (lf 30722597) (lf 5992633124538388) (lf 30722597) (lf 30722597)) (node (lf 209221) (lf 16241715630130) (lf 209221) (lf 209221)))) (node (node (node (lf 3936775) (lf 26213939230) (lf 3936775) (lf 3936775)) (node (lf 14641547789) (lf 27412961326) (lf 14641547789) (lf 14641547789)) (node (lf 6020121941324106766) (lf 6697143594672136) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17486886587598) (lf 16378094476330) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10877042234502) (lf 32263436400) (lf 10877042234502) (lf 10877042234502)) (node (lf 63794867) (lf 27405621312) (lf 63794867) (lf 63794867)) (node (lf 32941386437) (lf 32791128076) (lf 32941386437) (lf 32941386437)) (node (lf 130811) (lf 8316178236731428) (lf 130811) (lf 130811))) (node (node (lf 48049799) (lf 17475181239320) (lf 48049799) (lf 48049799)) (node (lf 25550742698) (lf 28358748172) (lf 25550742698) (lf 25550742698)) (node (lf 25475661) (lf 6624851509913614) (lf 25475661) (lf 25475661)) (node (lf 213279) (lf 6626917657633840) (lf 213279) (lf 213279))) (node (node (lf 10280714512909316) (lf 17475986571294) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8036632797480068) (lf 14525088692272) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60657319) (lf 6204151675507732) (lf 60657319) (lf 60657319)) (node (lf 217429) (lf 7331431348993084) (lf 217429) (lf 217429)))) (node (node (node (lf 9290325648739332) (lf 51181614) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 16243075668644) (lf 27400372276) (lf 16243075668644) (lf 16243075668644)) (node (lf 13040393805) (lf 7331286930716680) (lf 13040393805) (lf 13040393805)) (node (lf 29663793) (lf 13081438616632) (lf 29663793) (lf 29663793))) (node (node (lf 10884489737) (lf 11839109879824) (lf 10884489737) (lf 10884489737)) (node (lf 7664323093) (lf 32244817984) (lf 7664323093) (lf 7664323093)) (node (lf 111303) (lf 12941557517324) (lf 111303) (lf 111303)) (node (lf 17557083503806) (lf 6485629070234662) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 24872563337) (lf 16513104904216) (lf 24872563337) (lf 24872563337)) (node (lf 96941) (lf 15346492262414) (lf 96941) (lf 96941)) (node (lf 25473617) (lf 6204150870201358) (lf 25473617) (lf 25473617)) (node (lf 197931) (lf 8597929704060976) (lf 197931) (lf 197931))) (node (node (lf 15829951136902) (lf 7190141956287532) (lf 15829951136902) (lf 15829951136902)) (node (lf 14112033289) (lf 15349993995324) (lf 14112033289) (lf 14112033289)) (node (lf 65920747) (lf 6697282644239380) (lf 65920747) (lf 65920747)) (node (lf 202083) (lf 8601229849581628) (lf 202083) (lf 202083))))) (node (node (node (node (lf 75399) (lf 203659) (lf 75399) (lf 75399)) (node (lf 10488109895271434) (lf 14179322862636) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 61710027) (lf 6202638236395528) (lf 61710027) (lf 61710027)) (node (lf 32408717997) (lf 8601224480872468) (lf 32408717997) (lf 32408717997))) (node (node (lf 11279883) (lf 32538659) (lf 11279883) (lf 11279883)) (node (lf 14914706959) (lf 34124396596) (lf 14914706959) (lf 14914706959)) (node (lf 28105874065) (lf 14312731057164) (lf 28105874065) (lf 28105874065)) (node (lf 6705727163172169780) (lf 6204153822991396) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 4938833749578622995) (lf 13763247902736) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 25683650199) (lf 16520084242508) (lf 25683650199) (lf 25683650199)) (node (lf 56994505) (lf 16378886643724) (lf 56994505) (lf 56994505)) (node (lf 208131) (lf 6626779413372970) (lf 208131) (lf 208131))) (node (node (lf 10069198377858070) (lf 7189452882466846) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8740696625) (lf 15346766466084) (lf 8740696625) (lf 8740696625)) (node (lf 124611) (lf 8597925140658190) (lf 124611) (lf 124611)) (node (lf 199997) (lf 12943179675698) (lf 199997) (lf 199997)))) (node (node (node (lf 18094597) (lf 13770107686936) (lf 18094597) (lf 18094597)) (node (lf 14641550885) (lf 24460160046) (lf 14641550885) (lf 14641550885)) (node (lf 31864494789) (lf 7329775102217224) (lf 31864494789) (lf 31864494789)) (node (lf 6597710796861000750) (lf 13079022697510) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 10611335695) (lf 27691630670) (lf 10611335695) (lf 10611335695)) (node (lf 63267501) (lf 17479207796790) (lf 63267501) (lf 63267501)) (node (lf 109267) (lf 22053668876) (lf 109267) (lf 109267)) (node (lf 64868023) (lf 12116666900516) (lf 64868023) (lf 64868023))) (node (node (lf 77335) (lf 7047752515075096) (lf 77335) (lf 77335)) (node (lf 94903) (lf 17483234342996) (lf 94903) (lf 94903)) (node (lf 6237280849675981850) (lf 25260226572) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 210195) (lf 7331291494119466) (lf 210195) (lf 210195))) (node (node (lf 18979) (lf 21238939678) (lf 18979) (lf 18979)) (node (lf 11428727301) (lf 14524550246442) (lf 11428727301) (lf 11428727301)) (node (lf 62245541) (lf 6625951826855956) (lf 62245541) (lf 62245541)) (node (lf 216393) (lf 6909080904955960) (lf 216393) (lf 216393)))) (node (node (node (lf 39654023) (lf 26217578540) (lf 39654023) (lf 39654023)) (node (lf 31856089771) (lf 16521157978158) (lf 31856089771) (lf 31856089771)) (node (lf 28105873095) (lf 8385993467518984) (lf 28105873095) (lf 28105873095)) (node (lf 15195757105) (lf 12942925920304) (lf 15195757105) (lf 15195757105))) (node (node (lf 14177456430726) (lf 10464704606224) (lf 14177456430726) (lf 14177456430726)) (node (lf 7664330277) (lf 14596199980096) (lf 7664330277) (lf 7664330277)) (node (lf 8600134121530564) (lf 12254091692044) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32828013) (lf 7331290688813092) (lf 32828013) (lf 32828013))) (node (node (lf 9855475836790792) (lf 16513104898072) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 33604330666) (lf 29973563404) (lf 33604330666) (lf 33604330666)) (node (lf 32815693) (lf 12116139991054) (lf 32815693) (lf 32815693)) (node (lf 220447) (lf 12255716467760) (lf 220447) (lf 220447))) (node (node (lf 60119717) (lf 12530044394540) (lf 60119717) (lf 60119717)) (node (lf 5876288089845695494) (lf 29976743984) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12674084653025352) (lf 8315214016566292) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 217431) (lf 7331843665856572) (lf 217431) (lf 217431)))) (node (node (node (lf 9293625259201028) (lf 27431573556) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 14911036971) (lf 32241647668) (lf 14911036971) (lf 14911036971)) (node (lf 15187877449) (lf 8597924335351816) (lf 15187877449) (lf 15187877449)) (node (lf 32408707761) (lf 13494292351036) (lf 32408707761) (lf 32408707761))) (node (node (lf 21647138441) (lf 19359882256) (lf 21647138441) (lf 21647138441)) (node (lf 15719492133) (lf 8458294947518536) (lf 15719492133) (lf 15719492133)) (node (lf 126675) (lf 12667215434764) (lf 126675) (lf 126675)) (node (lf 33356353) (lf 6697147621204006) (lf 33356353) (lf 33356353))) (node (node (lf 7612489329617032) (lf 13764321644568) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17062723127) (lf 14522665423892) (lf 17062723127) (lf 17062723127)) (node (lf 54887) (lf 6697144399978510) (lf 54887) (lf 54887)) (node (lf 198961) (lf 8386960908909616) (lf 198961) (lf 198961))) (node (node (lf 48587431) (lf 14041878659116) (lf 48587431) (lf 48587431)) (node (lf 5912387943877871624) (lf 9776422983688) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61707947) (lf 8597238751192084) (lf 61707947) (lf 61707947)) (node (lf 199017) (lf 8601232533936208) (lf 199017) (lf 199017)))))) (node (node (node (node (node (lf 5637) (lf 199021) (lf 5637) (lf 5637)) (node (lf 48581257) (lf 23117987884) (lf 48581257) (lf 48581257)) (node (lf 28104297097) (lf 12112894105608) (lf 28104297097) (lf 28104297097)) (node (lf 16806894125) (lf 6909076073117716) (lf 16806894125) (lf 16806894125))) (node (node (lf 52761223) (lf 26220216374) (lf 52761223) (lf 52761223)) (node (lf 14914708015) (lf 14595931543604) (lf 14914708015) (lf 14914708015)) (node (lf 15187876425) (lf 14311932076040) (lf 15187876425) (lf 15187876425)) (node (lf 32408445104) (lf 16792827258940) (lf 32408445104) (lf 32408445104))) (node (node (lf 23798817417) (lf 16512031156240) (lf 23798817417) (lf 23798817417)) (node (lf 7664854567) (lf 14595397822536) (lf 7664854567) (lf 7664854567)) (node (lf 126663) (lf 22844298252) (lf 126663) (lf 126663)) (node (lf 32825921) (lf 8316178505166886) (lf 32825921) (lf 32825921))) (node (node (lf 49627797) (lf 14176638508056) (lf 49627797) (lf 49627797)) (node (lf 17062194735) (lf 29969403924) (lf 17062194735) (lf 17062194735)) (node (lf 120549) (lf 12251153064974) (lf 120549) (lf 120549)) (node (lf 199987) (lf 8317829114798128) (lf 199987) (lf 199987)))) (node (node (node (lf 99979) (lf 213919) (lf 99979) (lf 99979)) (node (lf 45438603) (lf 16515789275180) (lf 45438603) (lf 45438603)) (node (lf 14649955909) (lf 11703821554696) (lf 14649955909) (lf 14649955909)) (node (lf 8460567284127916) (lf 12666437398564) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 10339228171) (lf 34142485568) (lf 10339228171) (lf 10339228171)) (node (lf 8737021457) (lf 24452825142) (lf 8737021457) (lf 8737021457)) (node (lf 28105347729) (lf 11702186289164) (lf 28105347729) (lf 28105347729)) (node (lf 31254071) (lf 6907841270010916) (lf 31254071) (lf 31254071))) (node (node (lf 7120103955) (lf 14038133151760) (lf 7120103955) (lf 7120103955)) (node (lf 8668024526163094) (lf 14596203128910) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111257) (lf 14317562913804) (lf 111257) (lf 111257)) (node (lf 201993) (lf 8597104265027626) (lf 201993) (lf 201993))) (node (node (lf 25677872791) (lf 21238930462) (lf 25677872791) (lf 25677872791)) (node (lf 17070641) (lf 14525085546532) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 12253580518420) (lf 28627557) (lf 28627557)) (node (lf 219457) (lf 7331842323679282) (lf 219457) (lf 219457)))) (node (node (node (lf 43324037) (lf 21918941214) (lf 43324037) (lf 43324037)) (node (lf 6588484109) (lf 25198638) (lf 6588484109) (lf 6588484109)) (node (lf 16245767640260) (lf 6696731277808648) (lf 16245767640260) (lf 16245767640260)) (node (lf 34288819919) (lf 12667242704938) (lf 34288819919) (lf 34288819919))) (node (node (lf 4866634042318787590) (lf 32255041632) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 15449483827) (lf 14595394670656) (lf 15449483827) (lf 15449483827)) (node (lf 15725791765) (lf 25274906636) (lf 15725791765) (lf 15725791765)) (node (lf 33081635000) (lf 6697284791723044) (lf 33081635000) (lf 33081635000))) (node (node (lf 41759383) (lf 11840176281624) (lf 41759383) (lf 41759383)) (node (lf 65896125) (lf 15344343197704) (lf 65896125) (lf 65896125)) (node (lf 114379) (lf 16244131530764) (lf 114379) (lf 114379)) (node (lf 213273) (lf 8316591358901290) (lf 213273) (lf 213273))) (node (node (lf 85667) (lf 14040012199966) (lf 85667) (lf 85667)) (node (lf 28641168005) (lf 28364558378) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 8314801699702804) (lf 29151847) (lf 29151847)) (node (lf 213327) (lf 8597930777802808) (lf 213327) (lf 213327)))) (node (node (node (lf 52240007) (lf 42762286) (lf 52240007) (lf 52240007)) (node (lf 31859237549) (lf 32244817966) (lf 31859237549) (lf 31859237549)) (node (lf 32132402831) (lf 8315762161771528) (lf 32132402831) (lf 32132402831)) (node (lf 29678185) (lf 16378899782704) (lf 29678185) (lf 29678185))) (node (node (lf 10876100109) (lf 10877021469712) (lf 10876100109) (lf 10876100109)) (node (lf 15719492147) (lf 28479367232) (lf 15719492147) (lf 15719492147)) (node (lf 45639) (lf 14315683858444) (lf 45639) (lf 45639)) (node (lf 130687) (lf 8316590553594916) (lf 130687) (lf 130687))) (node (node (lf 9857679021582344) (lf 12527371054104) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 16793233965) (lf 28366627852) (lf 16793233965) (lf 16793233965)) (node (lf 48719) (lf 5992632319232014) (lf 48719) (lf 48719)) (node (lf 207141) (lf 8316179847344176) (lf 207141) (lf 207141))) (node (node (lf 10351222040579618) (lf 17477865593900) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 54365831) (lf 14526162962482) (lf 54365831) (lf 54365831)) (node (lf 29153899) (lf 6908251439390740) (lf 29153899) (lf 29153899)) (node (lf 215393) (lf 14318911397948) (lf 215393) (lf 215393))))) (node (node (node (node (lf 4650039322884967428) (lf 205711) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 23665920136) (lf 13767005999148) (lf 23665920136) (lf 23665920136)) (node (lf 14871377054856) (lf 14311925749768) (lf 14871377054856) (lf 14871377054856)) (node (lf 6561611630829422636) (lf 8597925945964564) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 40182409) (lf 27691621440) (lf 40182409) (lf 40182409)) (node (lf 14910510631) (lf 27681397812) (lf 14910510631) (lf 14910510631)) (node (lf 15187876369) (lf 8601222870259720) (lf 15187876369) (lf 15187876369)) (node (lf 64875251) (lf 16244145182788) (lf 64875251) (lf 64875251))) (node (node (lf 14315164081288) (lf 14175560040464) (lf 14315164081288) (lf 14315164081288)) (node (lf 5588619561984085014) (lf 26876100680) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111193) (lf 12668020744204) (lf 111193) (lf 111193)) (node (lf 199555) (lf 12941569062950) (lf 199555) (lf 199555))) (node (node (lf 49365140) (lf 16513104920600) (lf 49365140) (lf 49365140)) (node (lf 66944695) (lf 29973626916) (lf 66944695) (lf 66944695)) (node (lf 120551) (lf 8386544028643342) (lf 120551) (lf 120551)) (node (lf 220469) (lf 6627330242932786) (lf 220469) (lf 220469)))) (node (node (node (lf 68101) (lf 217471) (lf 68101) (lf 68101)) (node (lf 88621) (lf 17477865633836) (lf 88621) (lf 88621)) (node (lf 14649952781) (lf 14315161690120) (lf 14649952781) (lf 14649952781)) (node (lf 122479) (lf 14315704852516) (lf 122479) (lf 122479))) (node (node (lf 9434636550935556) (lf 26894712904) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 15183667757) (lf 13768355516470) (lf 15183667757) (lf 15183667757)) (node (lf 14390073069712) (lf 12939141589004) (lf 14390073069712) (lf 14390073069712)) (node (lf 130807) (lf 8596691142857764) (lf 130807) (lf 130807))) (node (node (lf 9716666117399556) (lf 14587888969744) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 7664855577) (lf 17482429022286) (lf 7664855577) (lf 7664855577)) (node (lf 47643) (lf 13081412923404) (lf 47643) (lf 47643)) (node (lf 199949) (lf 6627329169190954) (lf 199949) (lf 199949))) (node (node (lf 15281267228310) (lf 21231593502) (lf 15281267228310) (lf 15281267228310)) (node (lf 36419) (lf 16246159497252) (lf 36419) (lf 36419)) (node (lf 28625477) (lf 16239310198804) (lf 28625477) (lf 28625477)) (node (lf 200005) (lf 14317569220658) (lf 200005) (lf 200005)))) (node (node (node (lf 51726981) (lf 21918957598) (lf 51726981) (lf 51726981)) (node (lf 14642600461) (lf 26868748334) (lf 14642600461) (lf 14642600461)) (node (lf 106063) (lf 6274931126460424) (lf 106063) (lf 106063)) (node (lf 16524813913294) (lf 14316510158890) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 27821153927) (lf 34134096992) (lf 27821153927) (lf 27821153927)) (node (lf 5516420680164066322) (lf 17481623703616) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32940337861) (lf 41996300) (lf 32940337861) (lf 32940337861)) (node (lf 32831091) (lf 6627328363884580) (lf 32831091) (lf 32831091))) (node (node (lf 48049811) (lf 20426284056) (lf 48049811) (lf 48049811)) (node (lf 50161323) (lf 15348369744904) (lf 50161323) (lf 50161323)) (node (lf 17209723299018) (lf 5780426573490190) (lf 17209723299018) (lf 17209723299018)) (node (lf 220441) (lf 16240641888298) (lf 220441) (lf 220441))) (node (node (lf 13569907237) (lf 14589768017950) (lf 13569907237) (lf 13569907237)) (node (lf 7473132551373956) (lf 16795916888106) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770887) (lf 6626089265810452) (lf 62770887) (lf 62770887)) (node (lf 211285) (lf 16242520936504) (lf 211285) (lf 211285)))) (node (node (node (lf 3359904263) (lf 42778670) (lf 3359904263) (lf 3359904263)) (node (lf 16241464267940) (lf 24452820020) (lf 16241464267940) (lf 16241464267940)) (node (lf 8389164117101710) (lf 8316174478635016) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29676113) (lf 14317583900722) (lf 29676113) (lf 29676113))) (node (node (lf 6581131785) (lf 11839094151184) (lf 6581131785) (lf 6581131785)) (node (lf 8202250789) (lf 32241664064) (lf 8202250789) (lf 8202250789)) (node (lf 6165082517612825622) (lf 11704602217484) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34290392767) (lf 16239836581924) (lf 34290392767) (lf 34290392767))) (node (node (lf 24872563349) (lf 14176633782296) (lf 24872563349) (lf 24872563349)) (node (lf 21732014455340) (lf 31730751500) (lf 21732014455340) (lf 21732014455340)) (node (lf 130783) (lf 6203875992292366) (lf 130783) (lf 130783)) (node (lf 202023) (lf 12942911240240) (lf 202023) (lf 202023))) (node (node (lf 60649127) (lf 16515789252652) (lf 60649127) (lf 60649127)) (node (lf 9816541705) (lf 14525359225912) (lf 9816541705) (lf 9816541705)) (node (lf 65919723) (lf 8597101312237588) (lf 65919723) (lf 65919723)) (node (lf 221537) (lf 16380497285180) (lf 221537) (lf 221537))))) (node (node (node (node (lf 83589) (lf 200053) (lf 83589) (lf 83589)) (node (lf 87595) (lf 8458291189422124) (lf 87595) (lf 87595)) (node (lf 54368971) (lf 6624438387743752) (lf 54368971) (lf 54368971)) (node (lf 32408721069) (lf 14313542688788) (lf 32408721069) (lf 32408721069))) (node (node (lf 71179) (lf 51167296) (lf 71179) (lf 71179)) (node (lf 8468057615) (lf 32555060) (lf 8468057615) (lf 8468057615)) (node (lf 15192072721) (lf 12113699413004) (lf 15192072721) (lf 15192072721)) (node (lf 8813030826419378) (lf 6274247689784356) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14317315498632) (lf 19359891472) (lf 14317315498632) (lf 14317315498632)) (node (lf 33200369331) (lf 14183625169996) (lf 33200369331) (lf 33200369331)) (node (lf 25473609) (lf 14317294477324) (lf 25473609) (lf 25473609)) (node (lf 203659) (lf 8601226896791590) (lf 203659) (lf 203659))) (node (node (lf 57768084) (lf 17475181279256) (lf 57768084) (lf 57768084)) (node (lf 8740698681) (lf 29977296946) (lf 8740698681) (lf 8740698681)) (node (lf 124651) (lf 12938347837454) (lf 124651) (lf 124651)) (node (lf 198969) (lf 6697973865543730) (lf 198969) (lf 198969)))) (node (node (node (lf 18092549) (lf 26210269200) (lf 18092549) (lf 18092549)) (node (lf 14642600491) (lf 32241641518) (lf 14642600491) (lf 14642600491)) (node (lf 31864494795) (lf 6625950216243208) (lf 31864494795) (lf 31864494795)) (node (lf 15195741743) (lf 11704633152550) (lf 15195741743) (lf 15195741743))) (node (node (lf 9434640309819908) (lf 27431583820) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 10703754299202576) (lf 14592989243446) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 43603) (lf 19891496972) (lf 43603) (lf 43603)) (node (lf 64874167) (lf 6697147352768548) (lf 64874167) (lf 64874167))) (node (node (lf 55915157) (lf 16512034332688) (lf 55915157) (lf 55915157)) (node (lf 21449081646132) (lf 28486713428) (lf 21449081646132) (lf 21449081646132)) (node (lf 63051) (lf 13081949796364) (lf 63051) (lf 63051)) (node (lf 211217) (lf 8316179042037802) (lf 211217) (lf 211217))) (node (node (lf 42286737) (lf 14589757521950) (lf 42286737) (lf 42286737)) (node (lf 100933) (lf 14523476500522) (lf 100933) (lf 100933)) (node (lf 26511909) (lf 6203739358644244) (lf 26511909) (lf 26511909)) (node (lf 206151) (lf 8390122273298482) (lf 206151) (lf 206151)))) (node (node (node (lf 10228231) (lf 23102248995) (lf 10228231) (lf 10228231)) (node (lf 14645746189) (lf 27674057774) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732878) (lf 6908249828777992) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 123505) (lf 16790411339818) (lf 123505) (lf 123505))) (node (node (lf 7258857692533894) (lf 17487010528368) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 63792787) (lf 16520084232256) (lf 63792787) (lf 63792787)) (node (lf 29718055573) (lf 11429454825484) (lf 29718055573) (lf 29718055573)) (node (lf 128755) (lf 8597653215539236) (lf 128755) (lf 128755))) (node (node (lf 6414433838244998) (lf 20417898520) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33604335794) (lf 29969360908) (lf 33604335794) (lf 33604335794)) (node (lf 32817757) (lf 8313701382760462) (lf 32817757) (lf 32817757)) (node (lf 215327) (lf 6697286402335792) (lf 215327) (lf 215327))) (node (node (lf 10280715586651140) (lf 16513913380894) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 101959) (lf 15349722413104) (lf 101959) (lf 101959)) (node (lf 16936995753126) (lf 6626364143719444) (lf 16936995753126) (lf 16936995753126)) (node (lf 221525) (lf 13081960807484) (lf 221525) (lf 221525)))) (node (node (node (lf 9293624183622660) (lf 34142485550) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 6589011495) (lf 27669332020) (lf 6589011495) (lf 6589011495)) (node (lf 15187877453) (lf 12937542531080) (lf 15187877453) (lf 15187877453)) (node (lf 32409246417) (lf 14318389207096) (lf 32409246417) (lf 32409246417))) (node (node (lf 9575649051678728) (lf 8948669620967440) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 15718443557) (lf 17486992433216) (lf 15718443557) (lf 15718443557)) (node (lf 126681) (lf 16240104983564) (lf 126681) (lf 126681)) (node (lf 17556546632894) (lf 6626366559638566) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 29173826201) (lf 20433633304) (lf 29173826201) (lf 29173826201)) (node (lf 97855) (lf 14522663851022) (lf 97855) (lf 97855)) (node (lf 12391577405141072) (lf 6626363338413070) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 199979) (lf 6909217270168624) (lf 199979) (lf 199979))) (node (node (lf 46485157) (lf 12530055408684) (lf 46485157) (lf 46485157)) (node (lf 14114132489) (lf 16247776401468) (lf 14114132489) (lf 14114132489)) (node (lf 62772939) (lf 7330601346556948) (lf 62772939) (lf 62772939)) (node (lf 204131) (lf 8601230118017086) (lf 204131) (lf 204131))))) (node (node (node (node (lf 83591) (lf 205175) (lf 83591) (lf 83591)) (node (lf 10492233332577826) (lf 14179330202668) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 54367883) (lf 6484113215203336) (lf 54367883) (lf 54367883)) (node (lf 32408705709) (lf 11429486808100) (lf 32408705709) (lf 32408705709))) (node (node (lf 44899979) (lf 42793024) (lf 44899979) (lf 44899979)) (node (lf 90673) (lf 13768341880886) (lf 90673) (lf 90673)) (node (lf 32401366729) (lf 16236883745804) (lf 32401366729) (lf 32401366729)) (node (lf 13097123361892404) (lf 6274522567693348) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 39660179) (lf 8458012553416720) (lf 39660179) (lf 39660179)) (node (lf 24608853655) (lf 27412971596) (lf 24608853655) (lf 24608853655)) (node (lf 111317) (lf 16791205077004) (lf 111317) (lf 111317)) (node (lf 209815) (lf 6697148158074922) (lf 209815) (lf 209815))) (node (node (lf 10069198377858062) (lf 11840981587998) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17071673) (lf 14522669618212) (lf 17071673) (lf 17071673)) (node (lf 124579) (lf 16236883791886) (lf 124579) (lf 124579)) (node (lf 203069) (lf 8316454993688626) (lf 203069) (lf 203069)))) (node (node (node (lf 9710085) (lf 21917384728) (lf 9710085) (lf 9710085)) (node (lf 8199099917) (lf 26862452782) (lf 8199099917) (lf 8199099917)) (node (lf 31867642573) (lf 6204150064894984) (lf 31867642573) (lf 31867642573)) (node (lf 34288819947) (lf 16240118650918) (lf 34288819947) (lf 34288819947))) (node (node (lf 10615529999) (lf 27700019278) (lf 10615529999) (lf 10615529999)) (node (lf 32392960657) (lf 16517134606390) (lf 32392960657) (lf 32392960657)) (node (lf 108227) (lf 22322105356) (lf 108227) (lf 108227)) (node (lf 64875193) (lf 8315628480913444) (lf 64875193) (lf 64875193))) (node (node (lf 8139287) (lf 7188490004479000) (lf 8139287) (lf 8139287)) (node (lf 48590489) (lf 32244818016) (lf 48590489) (lf 48590489)) (node (lf 114397) (lf 16243057784844) (lf 114397) (lf 114397)) (node (lf 199957) (lf 12942105933866) (lf 199957) (lf 199957))) (node (node (lf 20003) (lf 17475986554910) (lf 20003) (lf 20003)) (node (lf 5840188786643076100) (lf 14525087119402) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342725) (lf 6696320571557908) (lf 64342725) (lf 64342725)) (node (lf 211277) (lf 7331293373167672) (lf 211277) (lf 211277)))) (node (node (node (lf 43848327) (lf 14041878648867) (lf 43848327) (lf 43848327)) (node (lf 25412589221) (lf 28486707246) (lf 25412589221) (lf 25412589221)) (node (lf 32132931275) (lf 8597099701624840) (lf 32132931275) (lf 32132931275)) (node (lf 29679209) (lf 13080364874800) (lf 29679209) (lf 29679209))) (node (node (lf 14177456166022) (lf 10464712994832) (lf 14177456166022) (lf 14177456166022)) (node (lf 7664330261) (lf 27674057792) (lf 7664330261) (lf 7664330261)) (node (lf 7755433910044820) (lf 12666410125324) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32827965) (lf 12941300627492) (lf 32827965) (lf 32827965))) (node (node (lf 9857674860046344) (lf 20433627160) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 96829) (lf 28364526604) (lf 96829) (lf 96829)) (node (lf 58043085) (lf 12253578945550) (lf 58043085) (lf 58043085)) (node (lf 198949) (lf 8315767530480688) (lf 198949) (lf 198949))) (node (node (lf 60115589) (lf 23102250028) (lf 60115589) (lf 60115589)) (node (lf 54366919) (lf 16246162642992) (lf 54366919) (lf 54366919)) (node (lf 24753131276360) (lf 6274932737073172) (lf 24753131276360) (lf 24753131276360)) (node (lf 210267) (lf 13494277670972) (lf 210267) (lf 210267)))) (node (node (node (lf 20573393543) (lf 42778676) (lf 20573393543) (lf 20573393543)) (node (lf 8468586023) (lf 32538676) (lf 8468586023) (lf 8468586023)) (node (lf 10892382737) (lf 7331424369671176) (lf 10892382737) (lf 10892382737)) (node (lf 32408983760) (lf 14318926078012) (lf 32408983760) (lf 32408983760))) (node (node (lf 28089589385) (lf 17474107497488) (lf 28089589385) (lf 28089589385)) (node (lf 15719492117) (lf 14045649344584) (lf 15719492117) (lf 15719492117)) (node (lf 108183) (lf 12942094390284) (lf 108183) (lf 108183)) (node (lf 33350241) (lf 8315628749348902) (lf 33350241) (lf 33350241))) (node (node (lf 7612490269928584) (lf 13764328984600) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 8740691487) (lf 14523470733332) (lf 8740691487) (lf 8740691487)) (node (lf 58983) (lf 7330463102296078) (lf 58983) (lf 58983)) (node (lf 201009) (lf 8598067143015472) (lf 201009) (lf 201009))) (node (node (lf 46485129) (lf 14179318136876) (lf 46485129) (lf 46485129)) (node (lf 28104298181) (lf 10188741416968) (lf 28104298181) (lf 28104298181)) (node (lf 8812479994762410) (lf 7331013663420436) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 201065) (lf 16799258171496) (lf 201065) (lf 201065)))))) (node (node (node (node (node (lf 5639) (lf 203117) (lf 5639) (lf 5639)) (node (lf 48587401) (lf 17477865603116) (lf 48587401) (lf 48587401)) (node (lf 14871377054916) (lf 12250333583368) (lf 14871377054916) (lf 14871377054916)) (node (lf 15195216429) (lf 7331288541329428) (lf 15195216429) (lf 15195216429))) (node (node (lf 38081157) (lf 24470419510) (lf 38081157) (lf 38081157)) (node (lf 14911036943) (lf 27405621300) (lf 14911036943) (lf 14911036943)) (node (lf 10891858449) (lf 8317823746088968) (lf 10891858449) (lf 10891858449)) (node (lf 124531) (lf 16243339876414) (lf 124531) (lf 124531))) (node (node (lf 28093784713) (lf 19359885328) (lf 28093784713) (lf 28093784713)) (node (lf 8470687271) (lf 8458844703336520) (lf 8470687271) (lf 8470687271)) (node (lf 102039) (lf 16240641856524) (lf 102039) (lf 102039)) (node (lf 32817729) (lf 6697972254930982) (lf 32817729) (lf 32817729))) (node (node (lf 58016405) (lf 14176645848088) (lf 58016405) (lf 58016405)) (node (lf 17062194719) (lf 16246155302932) (lf 17062194719) (lf 17062194719)) (node (lf 124645) (lf 8315762967077902) (lf 124645) (lf 124645)) (node (lf 202035) (lf 8599304093605936) (lf 202035) (lf 202035)))) (node (node (node (lf 83603) (lf 210303) (lf 83603) (lf 83603)) (node (lf 61692587) (lf 23118004268) (lf 61692587) (lf 61692587)) (node (lf 14651005509) (lf 12116138418184) (lf 14651005509) (lf 14651005509)) (node (lf 16524545464492) (lf 12941315307556) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 10346570253) (lf 14045667956808) (lf 10346570253) (lf 10346570253)) (node (lf 15183667759) (lf 16517131436086) (lf 15183667759) (lf 15183667759)) (node (lf 32401365649) (lf 12114504722444) (lf 32401365649) (lf 32401365649)) (node (lf 33353271) (lf 7330053738222628) (lf 33353271) (lf 33353271))) (node (node (lf 11415071251) (lf 14175564766224) (lf 11415071251) (lf 11415071251)) (node (lf 8668436978551958) (lf 14596210468942) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 47699) (lf 23918044172) (lf 47699) (lf 47699)) (node (lf 206089) (lf 6908391831135274) (lf 206089) (lf 206089))) (node (node (lf 25677872783) (lf 17475986545694) (lf 25677872783) (lf 25677872783)) (node (lf 17068593) (lf 15349719267364) (lf 17068593) (lf 17068593)) (node (lf 30724709) (lf 12665897381908) (lf 30724709) (lf 30724709)) (node (lf 220481) (lf 13492935493682) (lf 220481) (lf 220481)))) (node (node (node (lf 51712645) (lf 26213908510) (lf 51712645) (lf 51712645)) (node (lf 14642600485) (lf 32241647662) (lf 14642600485) (lf 14642600485)) (node (lf 16247379040970) (lf 7330049980126216) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288293583) (lf 12942120613930) (lf 34288293583) (lf 34288293583))) (node (node (lf 21378702987) (lf 32263430240) (lf 21378702987) (lf 21378702987)) (node (lf 15449482771) (lf 26868748352) (lf 15449482771) (lf 15449482771)) (node (lf 6128983214411523140) (lf 25543343116) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33081635000) (lf 7330603494040612) (lf 33081635000) (lf 33081635000))) (node (node (lf 40185479) (lf 11840183621656) (lf 40185479) (lf 40185479)) (node (lf 49637035) (lf 14522662278152) (lf 49637035) (lf 49637035)) (node (lf 108235) (lf 16245742149644) (lf 108235) (lf 108235)) (node (lf 214297) (lf 7331841249937450) (lf 214297) (lf 214297))) (node (node (lf 87715) (lf 14177443814430) (lf 87715) (lf 87715)) (node (lf 30791801541) (lf 16246161070122) (lf 30791801541) (lf 30791801541)) (node (lf 27577895) (lf 8596276678510612) (lf 27577895) (lf 27577895)) (node (lf 215375) (lf 8598068216757304) (lf 215375) (lf 215375)))) (node (node (node (lf 43855495) (lf 51150894) (lf 43855495) (lf 43855495)) (node (lf 31859235493) (lf 34124396590) (lf 31859235493) (lf 31859235493)) (node (lf 8389164252632262) (lf 8386130906473480) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195230769) (lf 16791216646192) (lf 15195230769) (lf 15195230769))) (node (node (lf 6581132809) (lf 10877029858320) (lf 6581132809) (lf 6581132809)) (node (lf 7126927893) (lf 16521157978176) (lf 7126927893) (lf 7126927893)) (node (lf 45591) (lf 22038988812) (lf 45591) (lf 45591)) (node (lf 33349183) (lf 8598065532402724) (lf 33349183) (lf 33349183))) (node (node (lf 20574972553) (lf 12527378394136) (lf 20574972553) (lf 20574972553)) (node (lf 21723960600620) (lf 29977240588) (lf 21723960600620) (lf 21723960600620)) (node (lf 65119) (lf 6203738553337870) (lf 65119) (lf 65119)) (node (lf 208165) (lf 6697973597108272) (lf 208165) (lf 208165))) (node (node (lf 10351220965000198) (lf 23102253100) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 60657287) (lf 16246163167282) (lf 60657287) (lf 60657287)) (node (lf 28628523) (lf 7330463907602452) (lf 28628523) (lf 28628523)) (node (lf 217441) (lf 8317830725410876) (lf 217441) (lf 217441))))) (node (node (node (node (lf 69253) (lf 209263) (lf 69253) (lf 69253)) (node (lf 24739661960) (lf 13767013339180) (lf 24739661960) (lf 24739661960)) (node (lf 14871377053832) (lf 16236078438408) (lf 14871377053832) (lf 14871377053832)) (node (lf 6561189211801688108) (lf 8316588406111252) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 52765321) (lf 27700010048) (lf 52765321) (lf 52765321)) (node (lf 8468059663) (lf 28479367220) (lf 8468059663) (lf 8468059663)) (node (lf 15192072777) (lf 10189546724364) (lf 15192072777) (lf 15192072777)) (node (lf 65923827) (lf 16245755795536) (lf 65923827) (lf 65923827))) (node (node (lf 14317311564936) (lf 14587878473744) (lf 14317311564936) (lf 14317311564936)) (node (lf 25684176563) (lf 17481623715912) (lf 25684176563) (lf 25684176563)) (node (lf 25473621) (lf 12942899699724) (lf 25473621) (lf 25473621)) (node (lf 199939) (lf 8316453383075878) (lf 199939) (lf 199939))) (node (node (lf 57753748) (lf 20433649688) (lf 57753748) (lf 57753748)) (node (lf 66944671) (lf 28364587050) (lf 66944671) (lf 66944671)) (node (lf 124647) (lf 6697969033705486) (lf 124647) (lf 124647)) (node (lf 210231) (lf 7331017689952306) (lf 210231) (lf 210231)))) (node (node (node (lf 3412485) (lf 21915271184) (lf 3412485) (lf 3412485)) (node (lf 6588487205) (lf 16803886) (lf 6588487205) (lf 6588487205)) (node (lf 5984586550283113540) (lf 16239307053064) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 15195756111) (lf 22053703716) (lf 15195756111) (lf 15195756111))) (node (node (lf 4830535838627795972) (lf 26886338632) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 15179471377) (lf 14043233425462) (lf 15179471377) (lf 15179471377)) (node (lf 16520780028048) (lf 13076581066764) (lf 16520780028048) (lf 16520780028048)) (node (lf 126695) (lf 6274934884556836) (lf 126695) (lf 126695))) (node (node (lf 40184467) (lf 16512031178768) (lf 40184467) (lf 40184467)) (node (lf 8739122713) (lf 16520355831886) (lf 8739122713) (lf 8739122713)) (node (lf 48667) (lf 13493731356684) (lf 48667) (lf 48667)) (node (lf 203021) (lf 6697697913892906) (lf 203021) (lf 203021))) (node (node (lf 15281267228302) (lf 21238933534) (lf 15281267228302) (lf 15281267228302)) (node (lf 101059) (lf 16247770109988) (lf 101059) (lf 101059)) (node (lf 28625445) (lf 16789066016788) (lf 28625445) (lf 28625445)) (node (lf 202053) (lf 8317829383233586) (lf 202053) (lf 202053)))) (node (node (node (lf 13491068014725) (lf 26213924894) (lf 13491068014725) (lf 13491068014725)) (node (lf 8199096845) (lf 26876088366) (lf 8199096845) (lf 8199096845)) (node (lf 14919441935) (lf 6486037360566280) (lf 14919441935) (lf 14919441935)) (node (lf 17487022118094) (lf 22859010090) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 27824824975) (lf 34142485600) (lf 27824824975) (lf 27824824975)) (node (lf 10774258872239122) (lf 14183613110336) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 29181184661) (lf 31717382156) (lf 29181184661) (lf 29181184661)) (node (lf 66975475) (lf 6697697108586532) (lf 66975475) (lf 66975475))) (node (node (lf 41758343) (lf 16513104895000) (lf 41758343) (lf 41758343)) (node (lf 65896107) (lf 14527762571272) (lf 65896107) (lf 65896107)) (node (lf 113245) (lf 6202639041701902) (lf 113245) (lf 113245)) (node (lf 203035) (lf 8601227433662506) (lf 203035) (lf 203035))) (node (node (lf 10277415978025988) (lf 16513910226974) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8036082504795268) (lf 15348380230704) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770855) (lf 8314939138657300) (lf 62770855) (lf 62770855)) (node (lf 212309) (lf 8601229312710712) (lf 212309) (lf 212309)))) (node (node (node (lf 3359904261) (lf 51167278) (lf 3359904261) (lf 3359904261)) (node (lf 16243075668650) (lf 24460160052) (lf 16243075668650) (lf 16243075668650)) (node (lf 107089) (lf 6697968228399112) (lf 107089) (lf 107089)) (node (lf 29676081) (lf 16791485081650) (lf 29676081) (lf 29676081))) (node (node (lf 10876099081) (lf 7189451003418640) (lf 10876099081) (lf 10876099081)) (node (lf 8202250773) (lf 32555072) (lf 8202250773) (lf 8202250773)) (node (lf 111315) (lf 12116920650764) (lf 111315) (lf 111315)) (node (lf 17557085609182) (lf 8601226628356132) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 24870464137) (lf 14588952215576) (lf 24870464137) (lf 24870464137)) (node (lf 21732013664300) (lf 31733897228) (lf 21732013664300) (lf 21732013664300)) (node (lf 114335) (lf 6626088460504078) (lf 114335) (lf 114335)) (node (lf 207143) (lf 8316454725253168) (lf 207143) (lf 207143))) (node (node (lf 60640903) (lf 23117981740) (lf 60640903) (lf 60640903)) (node (lf 14114132549) (lf 15349992946744) (lf 14114132549) (lf 14114132549)) (node (lf 62248651) (lf 6486176410133524) (lf 62248651) (lf 62248651)) (node (lf 197987) (lf 16792815718460) (lf 197987) (lf 197987))))) (node (node (node (node (lf 99973) (lf 202101) (lf 99973) (lf 99973)) (node (lf 6320051723) (lf 14041891248172) (lf 6320051723) (lf 6320051723)) (node (lf 61709003) (lf 7328125834763272) (lf 61709003) (lf 61709003)) (node (lf 31871310509) (lf 8599300335509524) (lf 31871310509) (lf 31871310509))) (node (node (lf 3938827) (lf 32255041600) (lf 3938827) (lf 3938827)) (node (lf 14914706983) (lf 34124382260) (lf 14914706983) (lf 14914706983)) (node (lf 28105874121) (lf 12251138890764) (lf 28105874121) (lf 28105874121)) (node (lf 125557) (lf 6626091413294116) (lf 125557) (lf 125557))) (node (node (lf 75283) (lf 17474107506704) (lf 75283) (lf 75283)) (node (lf 25684176551) (lf 14595934693452) (lf 25684176551) (lf 25684176551)) (node (lf 25473561) (lf 23649607692) (lf 25473561) (lf 25473561)) (node (lf 206083) (lf 6274935689863210) (lf 206083) (lf 206083))) (node (node (lf 81439) (lf 11840968480798) (lf 81439) (lf 81439)) (node (lf 8740698673) (lf 29978869816) (lf 8740698673) (lf 8740698673)) (node (lf 120515) (lf 8316450161850382) (lf 120515) (lf 120515)) (node (lf 201017) (lf 6909080099649586) (lf 201017) (lf 201017)))) (node (node (node (lf 5511685) (lf 21917368344) (lf 5511685) (lf 5511685)) (node (lf 8199099941) (lf 32532526) (lf 8199099941) (lf 8199099941)) (node (lf 31863445189) (lf 7329637663262728) (lf 31863445189) (lf 31863445189)) (node (lf 17074789935) (lf 12116950016038) (lf 17074789935) (lf 17074789935))) (node (node (lf 73231) (lf 27423209548) (lf 73231) (lf 73231)) (node (lf 10703754299201552) (lf 16517131452470) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 58963) (lf 16237689055244) (lf 58963) (lf 58963)) (node (lf 66973415) (lf 6908253586874404) (lf 66973415) (lf 66973415))) (node (node (lf 55913093) (lf 17474107537424) (lf 55913093) (lf 55913093)) (node (lf 21449081646104) (lf 17483234328660) (lf 21449081646104) (lf 21449081646104)) (node (lf 38427) (lf 13494268229644) (lf 38427) (lf 38427)) (node (lf 216337) (lf 6697972791801898) (lf 216337) (lf 216337))) (node (node (lf 42283665) (lf 21231599646) (lf 42283665) (lf 42283665)) (node (lf 11428729413) (lf 15348110221354) (lf 11428729413) (lf 11428729413)) (node (lf 64346853) (lf 6274108103346196) (lf 64346853) (lf 64346853)) (node (lf 213321) (lf 8601228507404338) (lf 213321) (lf 213321)))) (node (node (node (lf 10231303) (lf 23128211500) (lf 10231303) (lf 10231303)) (node (lf 23801976485) (lf 27681397806) (lf 23801976485) (lf 23801976485)) (node (lf 6020685853485730830) (lf 7330462296989704) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195757161) (lf 12255731147824) (lf 15195757161) (lf 15195757161))) (node (node (lf 14175577117830) (lf 34134097020) (lf 14175577117830) (lf 14175577117830)) (node (lf 16654588003474) (lf 27412961344) (lf 16654588003474) (lf 16654588003474)) (node (lf 32941386389) (lf 11704333781004) (lf 32941386389) (lf 32941386389)) (node (lf 128747) (lf 6697971986495524) (lf 128747) (lf 128747))) (node (node (lf 78361) (lf 13764315342872) (lf 78361) (lf 78361)) (node (lf 33604335786) (lf 58540044) (lf 33604335786) (lf 33604335786)) (node (lf 24422989) (lf 11291506264078) (lf 24422989) (lf 24422989)) (node (lf 217375) (lf 6908392636441648) (lf 217375) (lf 217375))) (node (node (lf 5263726381305709572) (lf 17475986585630) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 20746823) (lf 14526162438192) (lf 20746823) (lf 20746823)) (node (lf 12674084653025352) (lf 6907839122527252) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 210263) (lf 8316593774820412) (lf 210263) (lf 210263)))) (node (node (node (lf 9293625257364484) (lf 42762292) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8468586027) (lf 28476211252) (lf 8468586027) (lf 8468586027)) (node (lf 10892384785) (lf 8316449356544008) (lf 10892384785) (lf 10892384785)) (node (lf 32409246385) (lf 16242534570040) (lf 32409246385) (lf 32409246385))) (node (node (lf 9575653213215756) (lf 19344153616) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 15718443541) (lf 34124396608) (lf 15718443541) (lf 15718443541)) (node (lf 111255) (lf 12117457523724) (lf 111255) (lf 111255)) (node (lf 33356401) (lf 8315216432485414) (lf 33356401) (lf 33356401))) (node (node (lf 6484940155332744) (lf 17475181248536) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8740695599) (lf 14525079779342) (lf 8740695599) (lf 8740695599)) (node (lf 52837) (lf 6486038165872654) (lf 52837) (lf 52837)) (node (lf 203051) (lf 13080350194736) (lf 203051) (lf 203051))) (node (node (lf 48582309) (lf 12530062748716) (lf 48582309) (lf 48582309)) (node (lf 5911824443228325896) (lf 16795923703876) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772907) (lf 12251958371348) (lf 62772907) (lf 62772907)) (node (lf 207203) (lf 8317831799152708) (lf 207203) (lf 207203))))) (node (node (node (node (lf 99975) (lf 215971) (lf 99975) (lf 99975)) (node (lf 5372023466279846922) (lf 14591639726124) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 61707915) (lf 7328538151626760) (lf 61707915) (lf 61707915)) (node (lf 31869737645) (lf 11704364717092) (lf 31869737645) (lf 31869737645))) (node (node (lf 53288587) (lf 32540224) (lf 53288587) (lf 53288587)) (node (lf 8737021485) (lf 14043220836406) (lf 8737021485) (lf 8737021485)) (node (lf 28105872017) (lf 21513644044) (lf 28105872017) (lf 28105872017)) (node (lf 64349909) (lf 6485628801799204) (lf 64349909) (lf 64349909))) (node (node (lf 47000211) (lf 13763255242768) (lf 47000211) (lf 47000211)) (node (lf 33199842983) (lf 17482160586828) (lf 33199842983) (lf 33199842983)) (node (lf 56994457) (lf 12668289180684) (lf 56994457) (lf 56994457)) (node (lf 222127) (lf 6908254392180778) (lf 222127) (lf 222127))) (node (node (lf 10069198377856014) (lf 11840988928030) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17071665) (lf 15347303339044) (lf 17071665) (lf 17071665)) (node (lf 100003) (lf 11291507836948) (lf 100003) (lf 100003)) (node (lf 209815) (lf 8597929972496434) (lf 209815) (lf 209815)))) (node (node (node (lf 18098693) (lf 21917399064) (lf 18098693) (lf 18098693)) (node (lf 14645746219) (lf 27400372270) (lf 14645746219) (lf 14645746219)) (node (lf 31867640517) (lf 6274518809596936) (lf 31867640517) (lf 31867640517)) (node (lf 32409245391) (lf 16377557605414) (lf 32409245391) (lf 32409245391))) (node (node (lf 10611334667) (lf 27691645006) (lf 10611334667) (lf 10611334667)) (node (lf 63267473) (lf 17479207811126) (lf 63267473) (lf 63267473)) (node (lf 124627) (lf 22858978316) (lf 124627) (lf 124627)) (node (lf 64336569) (lf 8597103459721252) (lf 64336569) (lf 64336569))) (node (node (lf 14430743) (lf 7469964983286808) (lf 14430743) (lf 14430743)) (node (lf 94873) (lf 17486992433248) (lf 94873) (lf 94873)) (node (lf 113363) (lf 16380497262604) (lf 113363) (lf 113363)) (node (lf 205077) (lf 8316453919946794) (lf 205077) (lf 205077))) (node (node (lf 22051) (lf 13765134290974) (lf 22051) (lf 22051)) (node (lf 5840189336398889988) (lf 14525355555882) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342693) (lf 6907426805663764) (lf 64342693) (lf 64342693)) (node (lf 212301) (lf 12943984982072) (lf 212301) (lf 212301)))) (node (node (node (lf 52236935) (lf 14041901471788) (lf 52236935) (lf 52236935)) (node (lf 31855040165) (lf 32241664046) (lf 31855040165) (lf 31855040165)) (node (lf 32132931215) (lf 6908387267732488) (lf 32132931215) (lf 32132931215)) (node (lf 15195755089) (lf 13492681738288) (lf 15195755089) (lf 15195755089))) (node (node (lf 74257) (lf 8454714018508816) (lf 74257) (lf 74257)) (node (lf 15718443571) (lf 16520352668736) (lf 15718443571) (lf 15718443571)) (node (lf 8600134121530516) (lf 12941289080844) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32823869) (lf 8316453114640420) (lf 32823869) (lf 32823869))) (node (node (lf 9857679021583380) (lf 12527362665496) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8740170285) (lf 29975139340) (lf 8740170285) (lf 8740170285)) (node (lf 113365) (lf 12940773718030) (lf 113365) (lf 113365)) (node (lf 199973) (lf 8597242509288496) (lf 199973) (lf 199973))) (node (node (lf 15691169481860) (lf 14041878649900) (lf 15691169481860) (lf 15691169481860)) (node (lf 60658375) (lf 16247773255728) (lf 60658375) (lf 60658375)) (node (lf 24754071587912) (lf 6486038971179028) (lf 24754071587912) (lf 24754071587912)) (node (lf 207763) (lf 8317006091683900) (lf 207763) (lf 207763)))) (node (node (node (lf 38081159) (lf 42793012) (lf 38081159) (lf 38081159)) (node (lf 6589009423) (lf 34124365876) (lf 6589009423) (lf 6589009423)) (node (lf 15192072783) (lf 8386955540200456) (lf 15192072783) (lf 15192072783)) (node (lf 32408983728) (lf 25274929212) (lf 32408983728) (lf 32408983728))) (node (node (lf 23798817423) (lf 19344156688) (lf 23798817423) (lf 23798817423)) (node (lf 15717386773) (lf 7473269960645704) (lf 15717386773) (lf 15717386773)) (node (lf 114375) (lf 13079533868044) (lf 114375) (lf 114375)) (node (lf 33350209) (lf 8385997494050854) (lf 33350209) (lf 33350209))) (node (node (lf 7612490269927560) (lf 7473126079240216) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 17062723119) (lf 15348104454164) (lf 17062723119) (lf 17062723119)) (node (lf 58987) (lf 12113714110478) (lf 58987) (lf 58987)) (node (lf 203057) (lf 7331842055243824) (lf 203057) (lf 203057))) (node (node (lf 48582281) (lf 14591636570156) (lf 48582281) (lf 48582281)) (node (lf 27030030985) (lf 21510494216) (lf 27030030985) (lf 27030030985)) (node (lf 121453) (lf 8316176089247764) (lf 121453) (lf 121453)) (lf 202089))))) (node (node (node (node (node (lf 9735) (lf 207213) (lf 9735) (lf 9735)) (node (lf 12668049639560) (lf 7191378906877996) (lf 12668049639560) (lf 12668049639560)) (node (lf 14320680929416) (lf 12662652016648) (lf 14320680929416) (lf 14320680929416)) (node (lf 16805841485) (lf 12939153143828) (lf 16805841485) (lf 16805841485))) (node (node (lf 40178309) (lf 26894700608) (lf 40178309) (lf 40178309)) (node (lf 8468059687) (lf 27412961332) (lf 8468059687) (lf 8468059687)) (node (lf 15192072781) (lf 8388192490790920) (lf 15192072781) (lf 15192072781)) (node (lf 31255155) (lf 16380778830910) (lf 31255155) (lf 31255155))) (node (node (lf 28097987217) (lf 12526288923664) (lf 28097987217) (lf 28097987217)) (node (lf 15988453943) (lf 14595405162568) (lf 15988453943) (lf 15988453943)) (node (lf 126615) (lf 16790399767564) (lf 126615) (lf 126615)) (node (lf 29672001) (lf 6909078489036838) (lf 29672001) (lf 29672001))) (node (node (lf 58030753) (lf 14588955371544) (lf 58030753) (lf 58030753)) (node (lf 17062190623) (lf 16247765915668) (lf 17062190623) (lf 17062190623)) (node (lf 117443) (lf 8386131711779854) (lf 117443) (lf 117443)) (node (lf 211253) (lf 16241447194672) (lf 211253) (lf 211253)))) (node (node (node (lf 99987) (lf 211867) (lf 99987) (lf 99987)) (node (lf 61691531) (lf 17477865619500) (lf 61691531) (lf 61691531)) (node (lf 10891856397) (lf 12253577372680) (lf 10891856397) (lf 10891856397)) (node (lf 16317982808236) (lf 13078754262052) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 10346568197) (lf 14183106911304) (lf 10346568197) (lf 10346568197)) (node (lf 15179472401) (lf 24460165174) (lf 15179472401) (lf 15179472401)) (node (lf 32401363601) (lf 12251944200204) (lf 32401363601) (lf 32401363601)) (node (lf 13167629817138230) (lf 11704350037028) (lf 13167629817138230) (lf 13167629817138230))) (node (node (lf 11415071237) (lf 14175572106256) (lf 11415071237) (lf 11415071237)) (node (lf 94777) (lf 16520352677966) (lf 94777) (lf 94777)) (node (lf 47691) (lf 16241715602444) (lf 47691) (lf 47691)) (node (lf 208137) (lf 12254911161386) (lf 208137) (lf 208137))) (node (node (lf 25677344399) (lf 12528165349406) (lf 25677344399) (lf 25677344399)) (node (lf 11263474171670576) (lf 15349987703844) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 27576901) (lf 13490531108884) (lf 27576901) (lf 27576901)) (node (lf 222127) (lf 8317004749506610) (lf 222127) (lf 222127)))) (node (node (node (lf 43330181) (lf 13770109259806) (lf 43330181) (lf 43330181)) (node (lf 8200149517) (lf 32538670) (lf 8200149517) (lf 8200149517)) (node (lf 16247378252996) (lf 8315212405953544) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288291535) (lf 13079559568426) (lf 34288291535) (lf 34288291535))) (node (node (lf 27821153931) (lf 42793056) (lf 27821153931) (lf 27821153931)) (node (lf 10770135703634962) (lf 16519547359296) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 6128138514200037396) (lf 26348652556) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64598200) (lf 8315765919867940) (lf 64598200) (lf 64598200))) (node (node (lf 48050839) (lf 20417895448) (lf 48050839) (lf 48050839)) (node (lf 65895091) (lf 14523467587592) (lf 65895091) (lf 65895091)) (node (lf 128723) (lf 31703748620) (lf 128723) (lf 128723)) (node (lf 217369) (lf 8317003675764778) (lf 217369) (lf 217369))) (node (node (lf 91811) (lf 14177451154462) (lf 91811) (lf 91811)) (node (lf 28642216581) (lf 16247771682858) (lf 28642216581) (lf 28642216581)) (node (lf 29150759) (lf 6203876797598740) (lf 29150759) (lf 29150759)) (node (lf 216399) (lf 8317005554812984) (lf 216399) (lf 216399)))) (node (node (node (lf 52252295) (lf 26894700590) (lf 52252295) (lf 52252295)) (node (lf 12942929384612) (lf 24444431412) (lf 12942929384612) (lf 12942929384612)) (node (lf 7825252091006094) (lf 6627324605788168) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29678161) (lf 12668316446770) (lf 29678161) (lf 29678161))) (node (node (lf 10876100105) (lf 10877037198352) (lf 10876100105) (lf 10876100105)) (node (lf 15717393957) (lf 28486707264) (lf 15717393957) (lf 15717393957)) (node (lf 42567) (lf 16239836547084) (lf 42567) (lf 42567)) (node (lf 6885977045520137278) (lf 8317827504185380) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 24872563351) (lf 13764315349016) (lf 24872563351) (lf 24872563351)) (node (lf 11126791401138220) (lf 28369254412) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 48671) (lf 6625951021549582) (lf 48671) (lf 48671)) (node (lf 197927) (lf 6909079831214128) (lf 197927) (lf 197927))) (node (node (lf 10351222038742022) (lf 14041878652972) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8106588688450694) (lf 16247773780018) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29152811) (lf 12114519416852) (lf 29152811) (lf 29152811)) (node (lf 218465) (lf 8388199470112828) (lf 218465) (lf 218465))))) (node (node (node (node (lf 71301) (lf 218023) (lf 71301) (lf 71301)) (node (lf 24742284424) (lf 7262022529488940) (lf 24742284424) (lf 24742284424)) (node (lf 104011) (lf 11014210853896) (lf 104011) (lf 104011)) (node (lf 6561611424266754092) (lf 8598063384919060) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 52769417) (lf 28496930880) (lf 52769417) (lf 52769417)) (node (lf 14914706987) (lf 28486707252) (lf 14914706987) (lf 14914706987)) (node (lf 13040390673) (lf 21512068108) (lf 13040390673) (lf 13040390673)) (node (lf 64349875) (lf 16795511613520) (lf 64349875) (lf 64349875))) (node (node (lf 14317315498638) (lf 19352551440) (lf 14317315498638) (lf 14317315498638)) (node (lf 24878343847) (lf 16519550525512) (lf 24878343847) (lf 24878343847)) (node (lf 23374409) (lf 13080339177484) (lf 23374409) (lf 23374409)) (node (lf 201607) (lf 8386822127777830) (lf 201607) (lf 201607))) (node (node (lf 29577265300) (lf 17475181264920) (lf 29577265300) (lf 29577265300)) (node (lf 34275683999) (lf 29975199786) (lf 34275683999) (lf 34275683999)) (node (lf 118467) (lf 6909075267811342) (lf 118467) (lf 118467)) (node (lf 214327) (lf 8316180115779634) (lf 214327) (lf 214327)))) (node (node (node (lf 5509637) (lf 26210238480) (lf 5509637) (lf 5509637)) (node (lf 8200149547) (lf 27400366126) (lf 8200149547) (lf 8200149547)) (node (lf 5984022775292528652) (lf 16789062871048) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 15195754063) (lf 16239850215460) (lf 15195754063) (lf 15195754063))) (node (node (lf 9434640309819914) (lf 17481641819208) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 10703754299202604) (lf 14180672379958) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 16520780026000) (lf 13488899500044) (lf 16520780026000) (lf 16520780026000)) (node (lf 126647) (lf 6486041118662692) (lf 126647) (lf 126647))) (node (node (lf 55913107) (lf 19359907856) (lf 55913107) (lf 55913107)) (node (lf 8739121689) (lf 17482429036622) (lf 8739121689) (lf 8739121689)) (node (lf 42571) (lf 24723353612) (lf 42571) (lf 42571)) (node (lf 206093) (lf 6908804147998762) (lf 206093) (lf 206093))) (node (node (lf 15281266961550) (lf 8949358694788126) (lf 15281266961550) (lf 15281266961550)) (node (lf 102083) (lf 14522670142502) (lf 102083) (lf 102083)) (node (lf 30722629) (lf 5851895635134484) (lf 30722629) (lf 30722629)) (node (lf 206149) (lf 8599304362041394) (lf 206149) (lf 206149)))) (node (node (node (lf 69127) (lf 21918971934) (lf 69127) (lf 69127)) (node (lf 14645746213) (lf 27405621294) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732934) (lf 6626774849970184) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17487022116046) (lf 16240655521834) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 27824823947) (lf 32255047792) (lf 27824823947) (lf 27824823947)) (node (lf 48064147) (lf 14595931543616) (lf 48064147) (lf 48064147)) (node (lf 32940337813) (lf 31985818636) (lf 32940337813) (lf 32940337813)) (node (lf 66975467) (lf 7331015810904100) (lf 66975467) (lf 66975467))) (node (node (lf 48053911) (lf 20433624088) (lf 48053911) (lf 48053911)) (node (lf 65889963) (lf 15352396292104) (lf 65889963) (lf 65889963)) (node (lf 25475669) (lf 6273007786403854) (lf 25475669) (lf 25475669)) (node (lf 210207) (lf 6486180168229936) (lf 210207) (lf 210207))) (node (node (lf 10280715588487714) (lf 21238956062) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 8036632260609156) (lf 15349185540144) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64868007) (lf 8596414117465108) (lf 64868007) (lf 64868007)) (node (lf 214357) (lf 6909218880781372) (lf 214357) (lf 214357)))) (node (node (node (lf 9804456457) (lf 42793006) (lf 9804456457) (lf 9804456457)) (node (lf 16243074880676) (lf 26862452788) (lf 16243074880676) (lf 16243074880676)) (node (lf 10892384841) (lf 6909074462504968) (lf 10892384841) (lf 10892384841)) (node (lf 15194169905) (lf 12943999662136) (lf 15194169905) (lf 15194169905))) (node (node (lf 10884489741) (lf 11839102539792) (lf 10884489741) (lf 10884489741)) (node (lf 15719494197) (lf 34124382272) (lf 15719494197) (lf 15719494197)) (node (lf 114393) (lf 12666678561804) (lf 114393) (lf 114393)) (node (lf 17557085600958) (lf 6204154091426854) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 29173822101) (lf 20426293272) (lf 29173822101) (lf 29173822101)) (node (lf 11126791401138220) (lf 32804497420) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 25475665) (lf 8385307078052878) (lf 25475665) (lf 25475665)) (node (lf 208167) (lf 8386823469955120) (lf 208167) (lf 208167))) (node (node (lf 31052353159) (lf 12530047020076) (lf 31052353159) (lf 31052353159)) (node (lf 10890807817) (lf 16246164740152) (lf 10890807817) (lf 10890807817)) (node (lf 62248619) (lf 6626913899537428) (lf 62248619) (lf 62248619)) (node (lf 200035) (lf 8390123615475772) (lf 200035) (lf 200035))))) (node (node (node (node (lf 71303) (lf 207221) (lf 71303) (lf 71303)) (node (lf 14373640747) (lf 8950872402335788) (lf 14373640747) (lf 14373640747)) (node (lf 53843595) (lf 5991532002289672) (lf 53843595) (lf 53843595)) (node (lf 32408718029) (lf 16237689098260) (lf 32408718029) (lf 32408718029))) (node (node (lf 11278859) (lf 32263430208) (lf 11278859) (lf 11278859)) (node (lf 14910508559) (lf 32244817972) (lf 14910508559) (lf 14910508559)) (node (lf 32401366733) (lf 12938336279564) (lf 32401366733) (lf 32401366733)) (node (lf 16807930421) (lf 8596416264948772) (lf 16807930421) (lf 16807930421))) (node (node (lf 13380115) (lf 7191375148781584) (lf 13380115) (lf 13380115)) (node (lf 25683650215) (lf 14595942033484) (lf 25683650215) (lf 25683650215)) (node (lf 23368217) (lf 16241447165964) (lf 23368217) (lf 23368217)) (node (lf 207763) (lf 6486041923969066) (lf 207763) (lf 207763))) (node (node (lf 10069194215795726) (lf 11840973199390) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17071677) (lf 31733923948) (lf 17071677) (lf 17071677)) (node (lf 120483) (lf 8386818906552334) (lf 120483) (lf 120483)) (node (lf 198973) (lf 7331292567861298) (lf 198973) (lf 198973)))) (node (node (node (lf 9705989) (lf 26212335640) (lf 9705989) (lf 9705989)) (node (lf 6051088909) (lf 24444431406) (lf 6051088909) (lf 6051088909)) (node (lf 29717011141) (lf 6626087655197704) (lf 29717011141) (lf 29717011141)) (node (lf 6597710796861000782) (lf 12941583743014) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 6316368399) (lf 17482178690124) (lf 6316368399) (lf 6316368399)) (node (lf 46488209) (lf 24460181558) (lf 46488209) (lf 46488209)) (node (lf 42515) (lf 16375128533004) (lf 42515) (lf 42515)) (node (lf 66973367) (lf 7330466055086116) (lf 66973367) (lf 66973367))) (node (node (lf 14588969297028) (lf 10878095211544) (lf 14588969297028) (lf 14588969297028)) (node (lf 48590489) (lf 16521161138260) (lf 48590489) (lf 48590489)) (node (lf 63003) (lf 14318905096204) (lf 63003) (lf 63003)) (node (lf 220433) (lf 6909079025907754) (lf 220433) (lf 220433))) (node (node (lf 21650550928) (lf 16513910210590) (lf 21650550928) (lf 21650550928)) (node (lf 13578312261) (lf 14523744937002) (lf 13578312261) (lf 13578312261)) (node (lf 62245573) (lf 6485214337452052) (lf 62245573) (lf 62245573)) (node (lf 214345) (lf 6697974670850104) (lf 214345) (lf 214345)))) (node (node (node (lf 37556871) (lf 23103045676) (lf 37556871) (lf 37556871)) (node (lf 25413638827) (lf 28479367214) (lf 25413638827) (lf 25413638827)) (node (lf 6020685853350202382) (lf 8315624722817032) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29679213) (lf 12668048011312) (lf 29679213) (lf 29679213))) (node (node (lf 14177456430730) (lf 34142485628) (lf 14177456430730) (lf 14177456430730)) (node (lf 8202250803) (lf 17482160576576) (lf 8202250803) (lf 8202250803)) (node (lf 32939281045) (lf 12116652214284) (lf 32939281045) (lf 32939281045)) (node (lf 32831037) (lf 6909078220601380) (lf 32831037) (lf 32831037))) (node (node (lf 7656974857) (lf 20426287128) (lf 7656974857) (lf 7656974857)) (node (lf 33603806378) (lf 28362950668) (lf 33603806378) (lf 33603806378)) (node (lf 32815701) (lf 11428945218574) (lf 32815701) (lf 32815701)) (node (lf 218399) (lf 7330605104653360) (lf 218399) (lf 218399))) (node (node (lf 45435525) (lf 23099104300) (lf 45435525) (lf 45435525)) (node (lf 27041351) (lf 28366131248) (lf 27041351) (lf 27041351)) (node (lf 24754071587940) (lf 11702202553364) (lf 24754071587940) (lf 24754071587940)) (node (lf 214359) (lf 8386962519522364) (lf 214359) (lf 214359)))) (node (node (node (lf 9293625259201030) (lf 26894700596) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 6589011471) (lf 25198644) (lf 6589011471) (lf 6589011471)) (node (lf 13040393801) (lf 8386818101245960) (lf 13040393801) (lf 13040393801)) (node (lf 32409232049) (lf 16792290388024) (lf 32409232049) (lf 32409232049))) (node (node (lf 9575653213215752) (lf 19352542224) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8201194005) (lf 14045642004552) (lf 8201194005) (lf 8201194005)) (node (lf 108231) (lf 12254897001484) (lf 108231) (lf 108231)) (node (lf 33356385) (lf 6626778876502054) (lf 33356385) (lf 33356385))) (node (node (lf 7612490269928596) (lf 7261744967225368) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 8740695583) (lf 14521860114452) (lf 8740695583) (lf 8740695583)) (node (lf 54885) (lf 6626775655276558) (lf 54885) (lf 54885)) (node (lf 208171) (lf 8316592164207664) (lf 208171) (lf 208171))) (node (node (lf 43862665) (lf 13766999703596) (lf 43862665) (lf 43862665)) (node (lf 5912387943877872648) (lf 16799283079276) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65918635) (lf 8315763772384276) (lf 65918635) (lf 65918635)) (node (lf 209251) (lf 8601230923323460) (lf 209251) (lf 209251))))) (node (node (node (node (lf 75403) (lf 199555) (lf 75403) (lf 75403)) (node (lf 10492233063875594) (lf 8458840945240108) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8247326714725514) (lf 8313700577454088) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524545476812) (lf 12116681580580) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 53302923) (lf 51181632) (lf 53302923) (lf 53302923)) (node (lf 6589012497) (lf 14180660314166) (lf 6589012497) (lf 6589012497)) (node (lf 32401366673) (lf 11289867855884) (lf 32401366673) (lf 32401366673)) (node (lf 64342741) (lf 6626366291203108) (lf 64342741) (lf 64342741))) (node (node (lf 47001235) (lf 14038125811728) (lf 47001235) (lf 47001235)) (node (lf 25683644055) (lf 16520087396428) (lf 25683644055) (lf 25683644055)) (node (lf 111305) (lf 12943168136204) (lf 111305) (lf 111305)) (node (lf 198921) (lf 12117472206890) (lf 198921) (lf 198921))) (node (node (lf 5155429569463331854) (lf 12528165346334) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740172337) (lf 14523474927652) (lf 8740172337) (lf 8740172337)) (node (lf 8530729332999330) (lf 11703824700436) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 211265) (lf 8316592432643122) (lf 211265) (lf 211265)))) (node (node (node (lf 18106885) (lf 26212366360) (lf 18106885) (lf 18106885)) (node (lf 14641550861) (lf 27669332014) (lf 14641550861) (lf 14641550861)) (node (lf 8318658068976836) (lf 6485625043702792) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288819943) (lf 12117486886954) (lf 34288819943) (lf 34288819943))) (node (node (lf 10611334663) (lf 27700033614) (lf 10611334663) (lf 10611334663)) (node (lf 32258742416) (lf 14045636759616) (lf 32258742416) (lf 32258742416)) (node (lf 108179) (lf 23664287756) (lf 108179) (lf 108179)) (node (lf 64612568) (lf 6486178557617188) (lf 64612568) (lf 64612568))) (node (node (lf 14433815) (lf 10878110940184) (lf 14433815) (lf 14433815)) (node (lf 50166451) (lf 34124396640) (lf 50166451) (lf 50166451)) (node (lf 113355) (lf 16792815695884) (lf 113355) (lf 113355)) (node (lf 206101) (lf 8386822664648746) (lf 206101) (lf 206101))) (node (node (lf 26147) (lf 14040004859934) (lf 26147) (lf 26147)) (node (lf 5840189336935760900) (lf 14526160865322) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60132005) (lf 7329639273875476) (lf 60132005) (lf 60132005)) (node (lf 216397) (lf 8316455798995000) (lf 216397) (lf 216397)))) (node (node (node (lf 39657095) (lf 23128227884) (lf 39657095) (lf 39657095)) (node (lf 25413638821) (lf 32555054) (lf 25413638821) (lf 25413638821)) (node (lf 27836386959) (lf 7330599735944200) (lf 27836386959) (lf 27836386959)) (node (lf 15195755057) (lf 23664316464) (lf 15195755057) (lf 15195755057))) (node (node (lf 2285640201) (lf 10464720334864) (lf 2285640201) (lf 2285640201)) (node (lf 8201201189) (lf 27681397824) (lf 8201201189) (lf 8201201189)) (node (lf 8599858840176788) (lf 13078728558604) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32815677) (lf 8386821859342372) (lf 32815677) (lf 32815677))) (node (node (lf 5047131659050690568) (lf 7049401782529048) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16794286645) (lf 28366102540) (lf 16794286645) (lf 16794286645)) (node (lf 113357) (lf 16239308625934) (lf 113357) (lf 113357)) (node (lf 202021) (lf 6627329974497328) (lf 202021) (lf 202021))) (node (node (lf 85543) (lf 23110638636) (lf 85543) (lf 85543)) (node (lf 52792967) (lf 16383601597488) (lf 52792967) (lf 52792967)) (node (lf 24754071586888) (lf 6626776460582932) (lf 24754071586888) (lf 24754071586888)) (node (lf 211297) (lf 8387374836385852) (lf 211297) (lf 211297)))) (node (node (node (lf 27015844487) (lf 24470388790) (lf 27015844487) (lf 27015844487)) (node (lf 14911036967) (lf 26868748340) (lf 14911036967) (lf 14911036967)) (node (lf 13040393745) (lf 7331836686534664) (lf 13040393745) (lf 13040393745)) (node (lf 16593399685296) (lf 16243071440956) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 28093784719) (lf 13763241601040) (lf 28093784719) (lf 28093784719)) (node (lf 5552520258781464596) (lf 8458432386473032) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 126687) (lf 13491852301324) (lf 126687) (lf 126687)) (node (lf 33342017) (lf 8315766188303398) (lf 33342017) (lf 33342017))) (node (node (lf 8140307) (lf 14039199553560) (lf 8140307) (lf 8140307)) (node (lf 17062723103) (lf 14526155098132) (lf 17062723103) (lf 17062723103)) (node (lf 6381115388755739682) (lf 8385994272825358) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 207153) (lf 13492667058224) (lf 207153) (lf 207153))) (node (node (lf 48587429) (lf 23110647852) (lf 48587429) (lf 48587429)) (node (lf 28104298121) (lf 11288257239048) (lf 28104298121) (lf 28104298121)) (node (lf 16805844557) (lf 8597651068055572) (lf 16805844557) (lf 16805844557)) (lf 207209))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63899066058b8a31b83c63b48e1e3b98f06110988a8288d3708b858d110c12e1108bc22f38bca643990a33a8c4131bc50e34d9889206cf0a61c881a62285966448c6e3c285966448b7a409c38200783b931bc3822de84522f78c6d34dc52a149a089206c3fe63486d263d872661c8376143981604b84761b284325348f2d1b4c5966448f0a1b4990a20698e234d988a11e9026025981663f888621593cd409c5966448b7a3c28e770e083b934dc59664486d220698e22de98723c2838231bc3ba64283820078096114981663f88862fa88561298c6e643481b6428b7a3c283820ee809660598fe22188564f3847e1a098891b4c5966448b7a61c8376404983a3c283fe63483821b498e20ee801a007868219f990662298be2e2822e181858e3c18e1e3b4a07e615982a0d281fa06846d31b485966448b7a3c283825a6969e206988a2f784521a6813e2a58abe313481b11d98151b4c3fe1ad98fa3c293c9165d872206990616598be0ff98d218298f619f98e236d83fe634859662f860a63d867e2d2901260e8b8a39d8bb61f4902634d902a3898f361b460bb1d680962df87991b4c3fe1b453332c98c41409c98226198fe408c75a0258b7e1e74e773c28b4a404983a0e08ff6387902639d8d351b4d8e263e86d1206d01260e8f0a0e0881a39dc98639d481b61c8f0a0e0881a39dd8fe0258b7e0ee481b6418b8a2d28376404983a01e90223298bae3fc8ff63858e1e3b38e76206800e0955023404983a01e99062e28f0a0dd90223858ece20680aa60a933261550231d48b4a3d48ff2408877e2eb8d362108c0239fcc4a6424e2f38b8e7d534d03e3b845973c283fe63486060dd8d12404983a08b85963c18e1e3b48f023858ff26418b4a2e2881a2eb80aa6158ca660a933307e857d404cf0a0e0808e404990a2dc83b9404d8162fe808e3c283fe0e0933262283ba404a0aa2df8b7a0f984a663f888663888561a298d261c98be18194d2357864627a8d894f8c02e114533311f90132fe808e3c283fe63483820ee8b0a2df8b7a0f998fe644885640498e222193ce16e98be7ff8d5e19f8d8a224c9ea19248872248a7e221501337085de4f64f0b0e0845613084be12a990a63898166228bca04b93e240498fe1d68b7e0f983fe61c98d26418b8a4cc983a3c2a0be1e7a09282e60bf2d1875a26089ae6448dc21778d36409902a3878e263fd900a2ed8c1e1f488421e660bb1d6a0ba1e84f0b0de822a08e98be181843e3ba903216b8f0a16360bb0148abe20b8889824c0321ef826e29088154ccd9062d1875a60598e2115824201aa0924cc88421e889a20c9533304b8bca0de9331824d912370983a01a812e2f284565a6a09230781624038e5f3ee8e5d824c75a210879a1e8942f28c94272ae89b9507ce5a3d6d0323d650136058072130990a21584aa622812e1159012385a095404d90a605812e2f2837a40453e304b8bca0de8456015809663f88564ccc16239490b738590133b8843d31bd3ba145988a2fa990e2f7990a2fc8bc25a7844e4ee933231b9872824852a62a98f61a0869663898be42d93e21c5901250b80c631a88ca50750b742d860663483fe61a99062d685be32a8c1a0e7900a42ed0323af50131c4a0ba0684c6f2fa8bf24ee9332113990e2f7990a2f08b1642e80c20f8a0be63d850662a83e661a99062d68caa2e18c1a509900615e8e1606a93f240488961be8c6d82fc0c21a0862a1c498e263493f2068873e62aa0bb07e98554ccd90e5a7982a234853250798f631a818250b871a4cc60b72d680760ea60b34f390ba16d85ca634986a82a98aa0faa09182ae0aa60ea0a60ff98d182bc68a63860a717685b682960ab02383ba0ff8b7a634991217785ba829d8e2828c68a62f609f04d90ba0ee8b06114609b04ba0963858ee210c60973948161824d87242e85364eea08f81684fa13fa08b60a990e04da0872fa8451820cb422dc990a2f28cca10d91db3068ee240f9005314d81614d982a08681c24764c4b3128b06314607f0de80aa14483c981ecb1630f60774138e9d06bc1ae00b81b181cd86a63885ee60e58fb638874263458930298b8a0f258876219892628851e62c589313c84ea63e588761d9892141988581bc9de276a06b04f8a95311cb3e3208c45819c13a2a560632e68bd2328605f15d821d3dcd01e3dc605b61c98aa1399889815c03a0068b761e760530648351813cbea325604b2fb8451811c6ae810cdaa3698b3d80fc7ba1ef83e1206cb8a0f3480f20689e2203603b1d689ae2dd87a12f8cbe62f88a9580dca420bc60333f08bbf4118f992eecbbe2ba8bb9217c822217602f20d88d580ac3820e18419809cad21ed882624a88cd808cda23784c9f209887d326cc9e2c58c99807ce9e4138e81806c4522fb82fb2fc8a950bac2fa27a82e9305cbca305601728189e60478811804c6ee803c27e0cc4cb3643990a32c98a9802cb2e2c1a00702383b9800c37a14784357ffc23a16a5ffb0dc83a1) (ReplayFast.packedGroup 6 0x26798e260e991262284560eb84ca39f98166428ee22f28e16401a0ae0ed8c1a2d199050edc44233498a9004c3b6004859712d84ba110a0a9004c59664183ea61c8b8a19a842662f988a3c28e7e1618ee63878ed20f28012389990a2d18e35389c3ea61c99062e2866a0ed988a39f8ee63878ed20f2801200280023ba8e263f88ee23858e5210998be3c285860eb83b2165844262a84ca638981617085c660e99123bb98fe80e88420584eef3bc8e522d38afe2f08eee058884230f4eef3298f050edc59664183ea61c8b8a19a842662f844262a8eee01580960ed808e60598fe60e87522d385c26388fde6229012206a09a1618eea2108856389990a3f88afe2f08c4d3f7d8fe2d38b8a3f78bde310868232998f618483c63fbe08a3b34fdf63f98166428886215a0b13bbc59664183ea61c8b8a19a842662f83820ee8b422dc8b7e2de990a63f99121d48d1238d8c526224ed73898ed5314c3820ee8b7e63f8b72642844262a981622188568278c5138dc9aa2f28eee2f1cafe38d8fed165c44262a8bc616598892f1c45664183ea61c8b8a19a842662f844262a8382821990e82f83ba2d08b722df8b7a64298fe64484922f1875234498e22bf86823f798f638786123b483c582fe086115844262a83b660584966428bde3408c41821e08e1158382821608f115844262a838200783ba6058b72125990919ac42662f844262a838219a845626798d20faa08e61c499f0e085b616e983a267991119ac42662f844262a838219a988a81683ea634990616b85b616e98e260e99120238b7a0ee84ca605990a04b8b463328bca10f8ee23859006306a0af210885680e98fd19ac44262a838219a98f682598d20fa987213f84fa643982a2fa8136114868212ea0ab638990662a990a332874664298e23418dba57860970e085ae16d85ba638983a64484b6267c08e2de83b91b5c75e03188c62e587cd19ac44262a838214184f6140990e61c982a2fa83ea04d98d211485ae12d98e1109c44262a8382109983a023866a80283ba2c28b722de9ffe641990a6448cca267a0961b5a0a2114869604d98f61409829825c4661248f3382b98891b5c55e3bc8ef63858e1e3b88f3226a988a1a298e237086d526acbca10d499f109983a0e0808e19a83ba2c29ffe1808b7a644844262a899e638868a19f988a63d90121cc98d1267c5de1ca98d218698f519ac42660e844262a8382267988a19a98d20fa8f0a61ca05a641860239f8b8a7ff8ee23478e166448ff22d28cda2eb466b109983a0e0866a7ff8d1e64485de1b898e119ac99e62283b2115842660e823a023844262a969a5a786028288e7e3b88e163948ef23c9a09613298e260585de1cf812e644855e329866a0aa826e26b89aa63f8072058884230fa0a72f58bda2a56097267988a110a0a239f8ee23858ef211598aa642a0a6638867e82560a7642845611098aa1cf8cd21574e7f1108e7e62a60a362298aa81684ea18b98f5825d90663d8cca1cc855d820c3122a54f0b3c29889267c42660e84ba64284b663883b2115823a023844262a83821a5869e111844a63d872a2678b323478052644809e17798d20fa987264184f62e28cca0f2855e35ccece40f8ef1267c44262a98e263d872a64283de64485de37098d20fa987213d948d0f7c3827ff98f608e808e5a6969e26783de1d88a9626a8d410f7cb3e01483de35c50cb605990a1d698fe22188564344d732cf805235c82a2192499f0e09ffe08e808e11098aa5a6969e0fa8622189866e61c826e13d899e4328a122cf87ca014442711098aa109988a40a845612d84ba638990a17698d20fa98726418b8a2d18cca1a598f613d872a1578efa3898ffa2eb502b82998d21a298e217d991219c93cd109c44262a8426165c4626054427165860240a93ce64485ea634990610984420faa05a62aa0962dc8b7e820990a63f885660560970e083ba008805602585aa60598fe2c9a09a210885631399094f3c3822de8d1e0ee802216a502b109844262a845640a98d20fa987281699062e293ce6428bca2d18cca10d8ee2822ce163fc8bad4f3c45611098aa13298e2605881a3b88e163bc8cda3c1c7461574597109844262a859640a8f06634502b115844262a85da63884ca605990a04b8bca10f8ee23858ff240199062d18cca306884221598fe82e87d22ee459740498d217685ea638859664450131098f0b11098aa3c1c3ea61ca05a6418b8a0f18ed23878ee639fd816206c12e1188431165c44262a83822de8d1e0ee802a015809660598fe19f812e11898f613a84323b88ee63858e1e3bc8ed216598720fa98d26418732157a0963298cca2108e7d165c3c62e08b8e8258b3e64388562f49909110c3823c283fe634901260e859616da0aa17685ea62f988a63899120f98d1e0de8b7a61c99060ee8b8a00885aa605867e18098f631b83c61108ed21b4d0423b945970f9901260e8f0a0ff98d20e098720dd85966448b7a1b498f6182881a)) (q (ReplayFast.packedGroup 6 0x26a8eea40c8ebe01b83a11e8c01261a8372605806e1e891da10c46db43c981508ac01261a86da642822a12784723cc422b1b6990a004986a08aa05a6448b620dc981601b8dc2638868a6228bca404c12e385d1da10f4dc3004986a605806e1b6990a08aa05a6448b620dc90123708e153f7cfde068608f40c8ebe0e7608b37093d93c9d4d23ad46db3c986d9816c38e34785a93c9c22a0e38d2216a46db140838e004986a5a6969e1b6884238998fe6058b6601f87a243c8f25800cfba3d750f3004986a11b849a3cc4f27004986a0dc816243c8e591e8c12604b988a12c8f051b6c22a140801261a83721e8845613184b2638988a605806e04ba002816843e2f099063c98ebe40c8f3682186da404c38e004986a17c901216a608730f8b6a36d9911816c01261a806e3ba90323af8731800c4b2622981604b801261a806e115837233a99066438f262f390b742d8eb562ac3ba3ad4f2700483b661a4e170ea8ebe40c8f361b647a308a838e16a86cf2c28b26313422b004986a00f822a1b398e21a28e151b3c4560e3801261a846a127988a3c1990908ac01208e983a169822a01380220e38f2681c86ce64287a26448b6a39fc01261a80760dc8e7d1e8c01261a80760dc8b620ea8ec24058e7a095898226187a263f8bd62db879e2cf8a3e3cbc7ba20546cf08e80123c9a07261a837260ea0b63af90323cd900a1b398e1305cc6e4eb46cf004986a2d699063318dba1b38c161cb988a1a598f53c9c01261a823a60e807616985020dc969a5a786ca1a2867e1a3988a63d8f263cb85fa644900664289aa476ceea43cd0323af83a1401c4c62da8d4235e8aba26d8a963898bda3134f2f004986a0dc83aa3ad903e3b889aa64284c64eb47a35a6969e260898663f8b6e1e84f2714383f261c4f0b2f2812e11094d210e4f0304b815139fcd42260825639e90163b086ca0ea4e372e28bb5385d88a11b98151cfc50e10d84322bc800a0f4455f1ef8051141c7522618779140d8aa1cf861e0e3801261a850238583e22e699066438b5232f8e36622868a1a598e263d8482141855d38dc38e004986a0dc845a13c8bce10d8eea40c8ebe0e880767ff9839385c61e0e3803216a4503187838e2c68b2634783e2644802e030982a6418e1662284521a2869611598e263d8502336855d385c01261a8b620dc84ee116813210c8eea40c8ebe33f472b2f3a001157ce161ca8eba0f7855d0f0c38e004986a0dc9ffe180868a0f0988a3b486d210c46cb00486ca61a4e17004986a1208e1533fccfe0e84e17004986a0dc8d921b283a1364c01261a8cff01b98152bec12a0708151231cee23b3843610c8af200283c91e8ce261e8473f00484151ccc01261a9ffa1b2cb52641459728c8a11110c4426414593004986a0dc8399110ceb6004986a01b83b72d49ff906cc09280e401311098aa3c283ea6348012638873e164990638d91da1648e7d004c59243c83ae0ec8f0a64183ea6348596622837a38d801211098aa132990a605902e2f28cca2d1812e0ed843a63f8ee23858ef2401855e1588c1a1cc81ba070884263d985660aa0ba1e8834a0308a3251981b220588c633f459336484421658f2e82898be622860243c837a38d80123c98afa2f285926428f021328e161b298e13c9cd921658f2e1808f0a0fa98d2622837a38d8012605812e10f8ee23858f261994d9311098aa3c283ea1d298d1360cd822798d91476cee23858ef247650f33c283ea634844262a874a43c60073be8ffb40c8ff93cbcf0a165988a11098aa0e08f2d4f5cbd231050f338d80124f24f2f13c84ee643982a2e680c20f84f0b43c8f2e3c251db336855d3cbce36165988a61c844281699062e291da3cb8e164018ff262a84ca64298163328b460ed8bb230698fe1f4884282e51db16584428168e3600493ae165988a2f2990a13290f36388596110a05a00498aa1d194593cbc37a3b38ee20f2800a10e4e574108e5539fc596622837a39f46cb3cb86c93c2c596110a05a3c24e1338480153c2ce3600493ad32cc0c21148b160f84c53141855d165c59638d8012110838231484522f78bea32c8f09314c59638d8c5140bd816642875a63f888621590f140ac3761818591314c01e3144e1b3868015404cd1e6444fe32dc8c413f7c34a6154f0b33f93d53c1cbde1144eef6428dc21b64e3711098aa38d990a12598153a5cd721594e3738d981538ec7522d789861df4e37115844262a8382118988a2f7a08e1144e2f0e0a005389c87a21a8a95387d03e3c04d3338e8e95267ca92222469f34c825638b902d19ac0c628444b71d687a1109c0ce28443b72f2837a04b88560ed43df4108ef50edd1da10e40130ed80110eed03e3b343b711098aa0dd837a0df987262298be0fa98d20ed83b212d98e217685de1cf983a6448d1e111844a1a5869e0f743b70dd98720fa98d20df98be0de988a0e0902a60e808e0ee8b7a644868a17798e1004c42662f866a00498d216b85b616ea096) (ReplayFast.packedGroup 6 0x2cf4d934138fbd33fc29a8144c6f0628351305c65e305473328889661cc4c1f3f48f45305c966288827609482ba3a08e8641390463a78f9a0cc8a562644bc328f8d8d2bbd04e41245db0b085da0ad49ab1c4829e0d544431c58441096c2620968051231c7b6205473f1fc8f9a4118f691cdd03a3e7473326482ba1cacf9a4118e851c9c2860bb46df25c8d3e2f88b3d1b6c0d207b46cb3a7904e3cf466320e8a9518eca36361463728a8ae50e8c07e0e8462728c8aba26d459f2ad878226d45930398ece40f8e3d140cba22e78a1112bcbea32444433688d6e377443f2d28bad10dcfd23a4439b1158c41002c39a00283df00484210f4c3de3ae439f2da8c4d0e6c00a634801261a83d20e685d61b7439b004986a605806e0f4839e00283721a5867e43c988a0e6812e3ad8ebe40f90323b88e5a3cd843e2f08bca2f3990a6438cea10d884205681ba15f4437638a086140443332d8bad0f4c6da63d839e00298d20e3801261a83725a6969e10c988a10d987231b88c640f8eb60f485e217985d660e99126388d921a383a22d98b5a63f990a0248e2680e4437004986a6418b5210c988a63d839e00298d25a7843618d863a1cd93ca4ed85e2175983a638868e377940a1c3932e0c1835510dd8f600298d20e3801261a837211083e22e6990e2f3851e10d93b64ec8eea194a08d110d8f65a780c2032982a14693b64ec86ee0d7932910cd8f60e7800a634801261a868a63885d61c993c90f0cb9a2fa93e20f8439f004986a0dc84560e784ae131988a64298162d68bca01b90110e7c39e16798890e7c00a004841a00298d2004986a63885d6115837215b83d23ad903e3b8839e2e686ca643982a04ccbce148813210e439f0e782aa638845600298d2004986a17583d23ae90423ca83c23ad903e3b885720e383725a783e203080ce60a813210c8522643843e2f08bca325990a2338826110443304c801261a837210c43c300298d2004986a175860218b86621c998f50e7c38e0e798720f09906030859e622845600298d2004986a16498e2175856e1b283e2180862e63d872618946cb030800a634801261a85d60f48eb640f8ee22e6990e2f3872a63d801261a837210f81263f74593167988a605812e004986a01b84c66428bca2d684560dc8e150f0c39e61c8592167988a0e3969e60a83c2146852263d990e18b8b9a0f885720338c9664188ce20986ca1b7c67e63846cb00298d21d084426428dba19accc65784443115800a634801261a85d60f48ebe40c8f361d0a0861b743c3167988a04c83c10f4c01261a83721cc43c3115801261a837210c8ee240f8442605439f167988a115800a634801261a83d219a982a04c851202a839e17885e6175983a64498e234783c10e7c0aa14483721b283ca2ba8af20e78f2618746cb0dc8ece3b4903e4108eb63b9839e2bb861d0f4c01261a84560dc98f6143860a1b298e217583d240f8eb61cccd920e646cb115801261a8372131990a3c2981519bc1a202f8a1119ad85607e86670d2836d189c3722d4839e1998eba4108f29164c592605461f04c851210e45932f0859e622845600298d2004986a0dc806e04b861e64284c663885d642d8456164461f004859e2fe86e2137459f60584ae638845612c990a36e801261a83722d6806e00298d263885d60ea8ebe40c8f36140d8fa1b743c709b822b2ae8321058c136114400b1b2822a187987218698f616785a218085020e3800a1b68162622801281c98e21898eb63af903e40c8ece3cd83c66448c1612c8eed0f1d83a004986a0dc99062e283c60f38c6e027800e12c844640b80520268b7639f4627004986a60e80761cc4163004986a60e8076638837211a83d240f8eb61cc400b08a861e61c861a63d8602140801261a8372002816211584b262298160f4903e11043d33b38ee21cf41630e3822a187987218686ca1b698f631b98e24eb93b61af93c1002c6ca638822a187987218698f6167838e004986a642849e605800a31b816263f888621593b9058c092058866e09b4163638801261a990a12789ae64485f2822400b004986a0e3822a188861a167861e61c86ca64289aa3ad903e3b3981601b837218098e21278ee263d873e6228ec63ee8f5e2d686265a6969e11183d2149982a00289821e898fe1d68092266866a014400b004986a0dc822a18086ca638849e26a8eb640f8ee2187987218698f63b3873e62284460e3859e6058ebe40c8e5a002884221598fe1d680921e5a092014400b004986a01b8372058800a33f83cd0f4c01261a837208a86021b298e2642849e26a8eb640f8ee2187987218698f63b3873e62284460e3859e605806e3af9032396900a2d690ca37098fe221885651e945e05886be0028c1e2bc83d1370c01261a8372024805202783d233fcb8a64149ab1b298e2004986a1278b5a0dc8cfd1e8c752215877d1b2c22a187987218698f6140838e1b2868a622850e1b687a26429816004986a0dc98f661c850e))) (q (q (ReplayFast.packedGroup 6 0x4fc8aa28308fbe3f08fc63de8e8a1678c4626c89b634f826a8228e761938421311d3ee28d8aba15e928209d90aa42ca0ba3d384224fd864e8228ebe2dd8d3a3418c46340459f28d8816281859e2f0503f28d8aba42a90b240f89b226d888234e8d3e09a825e20a882e39d8b3e01483da105503f086928228a82761e3878a39d842219c93de40f8fbe40e503f05aa0760ce87024ed417f4a08a2a05f501f3ec93fd1f5d3fe4a08a2a500903a3ef87d64fb83664cb82764078f4e3a493f540ee0be2b9501f4ff94021f593ee4a083664cb82763ef8f4e4fd8aba209888a2b4878a25c8c422f58e253d3cf0681d87aa40747d728d928220387824fc8aa28308fc23de8f4e501417f2a7a0c23ef8fc281d8f062ef817e4fb87d64fc90371da903326e898d1f5d28205f93ee09d901a26387661f58e924fd901f2b181824ed501b26e928105fc0d24a0827606e90ae42987d228fa0ae205880e4fd87a61d98ac6263817a05f9017017824a0398e1a39050031ed88093fac8d2321a01d3f9d3ee1d9808a2db87ea1e687a61ea886a23393f53f6c08202289b53eec0ba2844fb71e289b13ecd9065014faf2da8b6e35f8a0620249bf02389bd0a5c2960144f77216889e3c18f753d3c80e82b87661e0a0a91b7cd3a1b74ac72b1a0b1311cbd23114f330e2a019305cace3054e9f24d8e9d373cac23cc43a32d983a132cc38a32c461f0dd861d1e8cb561e843c30e283c134dc37e34d481b0de88190cdcace0cd459b0df8599163c37e16343cb0dd83c910ec37a10e47771d487751dec7521de477f1d4877d0eac3720ea48a32b188a1264c966264498b25989890cfcace0cf432f2b3832d0cecace0ce4acb2b28dcd22bcac622b48ab2b188a9227cac622748a72b188a50e9c3720e94f173d38f15388d0323884e4740c8e45386d0423864f574108f553aed0423ae4f7f4078f7d39ad01e39a4e3340e8e313ded0463de4a734138a7108cd04e08c4f3b3ce90193d9cf3a4004f633ce8f611eccfba1ec4e4b3ee8e49353d0163534e7b4058e793a6d03e3a64e1340f8e11398d03e3984d4f40d8d4d2bfcfe62bf4e9b3f68afd39ccfea2bf4a733ed8a71275cfb22754e333eb89d51eccf661ec43033a6830108cce7208c401738c8015388ce2200560c72e283cf0dd83cd0ccc27e2b38331830ca2a2b9cac22b94623347823e18885a9804cace80458172919815189c9721894e3b01e8e3904cc37a04c41630e2816133fcada33f603f0e1a03d812cb9a813602f0e2a049808cad680858bf2b4a02d1e4c75a1e4479f1d6879d349c97a34943e30e183e1270c97227049b725c89b526fc97226f483f1d8883d1e5c75a1e5479b1d68799233cad223347cf1d787cd114c38a11448d32b488d1232cad223248d72b488d5376cad63764de32b58de161ac01261a400b00298bd16ac38e16a5fff0e39ffd0d4cada0d443572b683550d6cada0d64ddf2b58ddd379cad6379429f1c4829d3bacd623ba60b782d8d8d82fcaa6501435f2b6835d82dcd5e4f7591364482b93f4cad63f4607335f8d2a193873226ec2524f247fb2af8319167caba25c864e28aa08a26e859e18993f21d9a0b603487fa0b0827209da07228460b734e894e2ae90aa42ca0ae20593f627e87ba20888e21b7885a2fe8cf5822d0aa42c824209a825e0ae827209d932e2b6836633fa08982cc32e29a88a1828e0ae4fd881620489461d9a0a24fc60af1ed893a20560ab4fc93f6828cc02827c822216609b00c826d825d3de824c27a18dca2a2b082c23ca8635823c826222608b31b8051821caba09a831981ccada4cb60532b487b6284603b355a01f37b9409803ca3677ecdee5029ad73558d8d31bcada31b57c326197c1644c27a4f7590b34a8d81641ce025004193062819201458fb2b382760cc4f6f40e8f6d3abc74e4f882c1307ceae307874d60ace8a0ac58173578676363498f259898d5a7ca8a284569b3c18e65361cd56361545f243891a23e93f24fba0264fd4e2b0058fba38a542f09d82b9509cace1c2a00d110cad61104fd323688fe24493f63f493f13e0cace1c0a00d3a7c7b63a74e6f3d38e6d3c1d04e3e042c70e28f050acc2c627282b14f8ce8a3d053bb25c859d4eccd5a35f53af7779ad61489df94cacad63558ddd0a7cada0a7835d476c8262a550f309d8731432c2660a38a3a0bb49ab2b689a942dc8ba06b505725c942d412c9661da89893c6d04e3c64fab4138faa275502f3588d6a2cf501325c94253d2cf4e3d2500b4158f8f4078f8d3f7c0de0b04fd332187b620988c93f3cada1c683553e7c2520ad4f9b25e8a953dac9d20ad4f5f03782b53cdc76a7444f33289891e2b94eb33d38eb13c7d03a3c74f2b3f18e8b40e8e893c9cd5a3548b3d3c2c25e0144e9f32188c9364cd923a74eef3678d9a2cf4eeb25e8d9a3494ee72b089022b94ee31489edd3b3c9722ad89b93afc97226e4e932af8932209888126cc97226c4e7f3f48fcd385e01e0ae4dc331d8c7e) (ReplayFast.packedGroup 6 0x25093f22a8a03a42a5b5302281211cdd2822888e8a1cd8c4673950ab4a09b52363827a42a60ab02b8121825c1722b1608b1c6a0733688ddd316cda2316601f3778dda1b98c560ce88a677ecf8e3aa5b534a0a0723635b4f094873140ccd5e40c590b311945f2bf88114f7c72a0ac53b72cf883231e88c94cbc0820484f8b3a98f8a2b150ab19c93dd230cbe2230883d40fc7b6233503342c93dd317d3fe5018aa64a0817a4758c5e4fc891240c93fa28d903e2a9928228a817a47589122b98fc23de8fbe3c190aa4069df942cc27a19582c142ac17a47580d220388161d987a61ed93f6208885e06f88a140ccaa64a08a2a05e91d64fc89122b98fc22ef903242a93ee1da990a26250ab05e91d64fc891240c928228f8aa628a8ae63f08bbe3608d2a26287662bf8809317d01e4ff940605e91d63178fd324793ee3f4a01d3c2cd2a3c2501720b8881317c17a31793fa4ff94062a9928247590aa42c901640fd3ee037a00e406d2821938672825501728d8abe1e0876e4ee8112041903d317d3fe31794053fac7aa2284c5f40c8aa64a08a2a2b98fc22ef8c5e3604f7f02287953cdcb6a3104f0b1d98989317cd2a26e89910a8c82a2a542970a8829505ed40605e93fe3cd940215e88da42a90b23178f7e03e810a04693ee23b89024fd93f22098abe3a4888a087831a30b818e3c2879d3dfc17a3cd940215e88da0894f3724688fa4fb8fb24fd4c5f4ff8aa605e88da3cd93f63df94023ec93ee24093f22098c5e07c8fe9317d3fe2a98f364fd817a3df94023ec93ee24093f2317928228a88263ec857a05e88da4a083662af8e924cb821a222827605a8c2e4ed90164fe878e39d842219c8c464f78e821c0a0760ce50171d98982263879e3e9809634c8c461084f7f517891a07c8f7e4fb4c5f05e8c5e5008fb24fb89024fc882615e824205e88da42a90b22af888a30b8c2240693fa28d8ece34e8b3e3208d013ecc11a3dfca3e82b4c5f05e891a24393ee31793f13cdd28228a817a23688ee23893ee4fc811a28f880e205876e1d98a064fe8c5e2638fa634c8c462f04c5f046817a236876e3174f03402889d343c76a263885a3df8fa1316cdda22d8a951f5c3be105460f0a4805105ed3fe6d492823c08d0e3f18e8a28a817a18380d207d8f360ad460f405928228a860e4fe8d0e3f18e8a311826a4a093ca28a8d0e3f18e8a82286564f78d5e1f58fb1183d28228a8a9e40c8ae63f08bbe264898e34a876631693ee1da93f21838f01405c17a405810a04693ee0c687fa2ae93f24fe87961da9b4d405d01682a928228a8f022a78ae63f08bbe264898e34a876631693ee1da860e4fc4c5b28f8c5a20460ab40c90156d4c24240690174fe8aba05e83193cdc27209d83524cb4f0382a817a6d48f364fe901606e9282429826a4f286564f78d5e82c8d3e26b8e767449c5616c85d60e8807e7359cf63b1868a3979c963c0999182cca361938d891f5ca3615e87d636260ab05e928240582ae0909856046810a3cd93fa28d8aba26d8ebe1fea0a32dd87993cdcf364ff601b00285b261a4f373cd8a9e4a08a2a405864e2b98fc22ef9ce764289913cdc982405817a4a082420ab9856042811a4fb87fa3cd591320988c9641cc6622a4f374fc87963cd504f7fe83d215a504720888a1410ca6a228501740593fd40ecb9a0f850372f88c95405d01650150334f2928228a8a9e0948ae63ca8c45405d28205e9ce619c93de09e93ca28a90aa42c8aa62b98fc63a282ba09082524fe8aba28d8ebe34e8d3e3808dee500940a15e8dc23404fe738a8e713d3c72a0ad4d4f0258b7e39d4d0f82fa0c1318c8222274c5f40693f9316ca063624c474a0864e19c99112bfca06363496702487991f5cd3e39d84211dcc826233476f1e0880d0bfc72a263417f2198a9505ed2820d9932e4ff827628a817e08282fe4fe817a31142ff05f820e08292824ff8a2a2ae8a360bf93f22a8a0c23f18e8a1db89b68229406193a00d1dbd2824fc8aa28308fc23de8fbe3c187661db93ee5018e02500893e4fd87aa208889e2168c562fe8cf91dbca3625387f6500a0a250142ff05f860e4ff417b4a08a2a4fe8a9e8308fbe3f08fc62ef8e8a18393f21f5817a40d93ed05ecf0681d89664a082762b381ba42b90a61f4894e24e8a3e20494024fd87a62088ac63ea889e028817a405898e26482ba1db877234382fd1f5d3fa4a0876640c460f2528fb10bfcc5e3188c5a2bf8d4e39c860e38a82fe63e417f4a093fe28a83664cb827605f8f4e2ae8a364f287d64fc8aa283086363f18e8a0ad82421788ebe26d986a34f808a04687991f5d2824ff8a3640e8aba28a90aa42c87d607c80fa042811a3f989b640fc882097882e014503b28a8f6e3f190393f9c7664fb8fe61fa888a1ea88264fd47d74ff83664cb87d615e903d3d3d2824ff8a2a0d9932e09d93fa311ca9e8308fc63a289ba0ad459f3888e5905fd2824ff8a2a0d9932e034901e15e817e4fe8aba28d903e)) (q (ReplayFast.packedGroup 6 0x2b6a1eb04d80c206d61132918d8d0b2c2ca84461e701c87765078155877cbde12c8161857cb86857443b04b8439857cb528578f617c6cbd22e68ce622e8c953d8c06e7fe4d7382e879a02284211b4c80682e443b2f384f215886d210e4c1b02a8b8a13e856235c83c92bacaea2bc8c1938ec05e1f78e3a0398e4f3d88e4d767c7aa23b88a118fca0e3768dde2e6863e0f85bf78779bf676785ca7c661e317885b675661df8779be61789d89877c5b216d9b7d18cc63217885b6763463376885ca7c7423f08f863216a61db2f48c3d21fcc821f088c91e2cab6209892e30b878a21f61d72da8d7d874c26626e61cf6869d621289ed9872c26626d61c775e849a68d61c38709db669c84867b561c38709a2a12099c9870c49a1239d7186fcc862558d0586ee1ba76c846e69b61bb11d846a67161b779c9a021269d49868e1b686899f611c99b9868c47e86861b769d9dba11b9e7986ce1b211d849a75461b3682846a6735f5b7cb9a461299f5986bc07601f806e65761ab3358bb129cca1a29c61a776c9a6e1219ed1868c4a274f4f173e98f1617f5d3774da1a211c846e69361a3763847e66c5d377949d3612899ed6f6dbda8689d9217a9b69868c5e61789bf16f6df226f685fa75f619f86799b21169a11867c46e1189d59866d9ee78a848674d4f6b2e68f69865c8a6293ca4e2b961933788de635a8eed863cffe2ec618b34188ba33e6187023809626d61832c18c9585fc10a089617b2ae89b185dc1820ce4e331e0a125297ceaa3e38ea62b381721ea8e3229788a185cc94e205615314083e14eeca324ee614f13e9c793c0cc6a1ea88223c08ac9064e15206446a33c68aee853861505ec6aa05e86a1064c1920d6616f40b8de585ac10a03e805183fc91e83f61673538415858c11a088615f2eca15b3d98ec91f1c9ea2828811065c7c606588cd849c11a84961574fc8775854c2920d5614f13f8ac9413cb52413614b12184a26f461472ec80e6850ce4a3ff613f22e895984ec82222961370ec902d2abc2522ab534f09e82764d3460f0a6860d84cc5be6f860bf094a0bd77ec83e2a5433f77e833d2abcaae1cc612f68d846e791612b42e8e59849c94e203611b846a12a8499e3212699e984ac45a121848267d612711a846e686611b8469d6266b847674c611b84699aa1239d3d848c45a122848279e611f11a84727b6611b118845e66e61171168486683611308d82a5826c01a826610f023a10b2de8e75841c01e00f826d43cca9e43c4e1709d8e1663e610302484b583fc0de18d60ef2aa8991741ca1a2888a1e4bc5cd37419cd2171a0ed83cc27a0ae5d07741a0f273660fb1da898d83dcd1e7ff60bf2aba0bd83cc5be71860ef17c9c41734dcd21739c497cac61614b8ac9091ca2e0378245647dbde2619f291b4c6d23bd581f647981e0759ab183ac7b624d8815189c78609a8625839c822838c18280760df28f880982fc27a34ba0bd836c94a08660d70078121343ca1e3434cb304d8cb1834c8ce81360cf22e895d832cbea1144fe32f78fe177eddfa22a60bf195873182dc25282cc6560ae603b1d88a95803ca9e2b95ce732188c9642c76a7ec540b283835d501c70205b8339500ceee37653ff2da8bd22cf53fb2af83250cbc1720cb88a54fdcabe2a553f33d88ec94fbcc8e3228b3d4f2cb6e1e652831f38a11475cb761e450af20b888d42ac94a22250a73548d250bbca4619e901a28382ed40ccb761e740174ff80165018dee4079409318c7aa318501f355901b291867a3634fd319e8d813f2c79e2db88893dac0c20f84c9f24b8c9d0f7c7da1f883dd364cd922b94f4f19e81160ba4e230a18c6e33f8259365cd5637645a31688d25348c8262354c5f291867a0bc4c472df84b5303ca0e0bd4bff3e38fc929cca722644bc72638a732ef8fc22b949cf2388c610cbca6a0cb47f31ed89591cfc76a2aa873e263424709e86560af417b3489ffd005d406005824650093fe05e8fd2475424705e91d624993fd005d2820058a2a4ff401750187f24fe80164ff8aa62b98fc63a282464a0401750187f24fe928205e91d603793ee4ff8aa62b98fc63a28a3203480160908c4664289ae360401700589bb2ae83191fcc7f2501485f24d903d1fcd3fe2ab8ae63f08bbe4a080da4f247ef0948f4e03647af3db87e91cdc7f21fb89863da40db2ab825234b8991005d4064ff80da4fe8aa6005430327482c1005d28200593ee28b8c5e2368ae63f18e8a05e91d6037824728d901a4f2903236340db4ff8aae4a080164fb8a2e31788da2b98fc626e8735035ca922234017501901e31793fe4a08a2a23689424fc8aa22b98fc63a28fc23de8fbe05e836e0ca8ac224d93f647590ae42990aa4fe93ca0358016311a00d005c0da208824209186261d9885e21681463038bfe00540d728f901e31793fe4a08a2a23689424fc8aa22b98fc63a290b2406a0b5005cf0603581be3888016228830227387ae29c8d962f150ab28f901e31793fe) (ReplayFast.packedGroup 6 0x24788ee48563f3247891a48863ef2dd888d8fac16a08663e72a789898f8c82624b88891e2c9722b4882624b887e1e251db2b491d926dc78e26d4c9f2b4882624b887e3278c2e3088f99493c18249363df3d58ff50cbc8fe0cb63db2f7888d293ceaa81d8f8e3ef8a4e22863d72b4887e3e662d78b58fbd8ecca9222289422a4a3b20c963333768dde31586e686583362958a6a2b98bfe229478b1e2a3313e6cb3e8108f998f4ca562b9638f2afa38d8f3cf063efa0c1865ceaa81d8f8e3efa195739c93e73963cb090873143cc25243c63bb246a3b98f1c8fa56062c7243a2c58f0ceea3704c0f2798c0d358cd6237763bf8a7912d8eec8ee56e547724094758edcb6e12d530f1da930d8ecc88e3a7c0923a763af1289cc13cecf3a3b760a326da0a23af63ab09f86ee0ce611f15ea11d8e9cc3615d84e18e8cb6e2da89b18e7ca06279a30984ec8e2060a1398e6cb1631063972fea28e11f849678b59071ea99058e4c9468e3c782220638b04282118e1c27609f92c98e0c0620e95247495923a1da92453f2cfca220637f14e855247c637b52a817247c637725288858dcc94a087636f2098932222636b03081a11e1c7863f6a1860264c632378c618d9c7828726363826932d8d7c9ee2a542971e093ba37882951ebc7ae3f14297189829689a635b1bd86ee51c635730d88898d4c2762ab634f2538d05411c8e2411634b047a0e98d1c6e20c963432db87918cfc6e20c5633b15788118cdcbf220f63338108a958cbdfb22159a6d8cacb02325455f1d7855d8c9ce56390632315091e981ae06a3cc631f1bf86ee55c459362480a6164631b8c6854a15593bd8c6d4ba14e94458c5ca820c963137ff86ad8adc8e6060a2b58c3c56e133630b04688158c1c22622e82110a5c296165607b2c0a07920dc76220d82598c0c0ae0684c470258c458bfcce637662fb023a2d91efcc0a156814a68b45971ef85958bdc3820e284cd8bcc9e627a86458bbcb7e38b5ceb023826d190c9e627a8641041c7be04188116d5dcea6d582ae616463318c9bfa6e185b26fb4d6f35b8de58bac9de2a562e72da8b6e27062e32c28b2630f62df28ca0e98b6cb7239d62bf2ae9057415a2bd8b5e07625b62d32ae8a95863cad21ed85951d5c75686351ff240891247f62cf1d9a1258b2cc262cf61bf86f8cf98b1c8e256e47f320487f220362c32dba1018afe0ba270523724092358aec6e20c862b7319a1398acc01a00781a189ac25e09a805177ec03e25f9df940fe1ca28ea0a240f623768d89866525e3b78e84961189e8d78edf0211f9e39874d96a64f848a65261630e3838619140f37b39ee22619bbd03bc0ee00080f1402d00a84e503f099901124ec93a40f611f253a16183ecaaa83e54070daa1d12abcd2e2ab47ef28887ed388c36638848c329f88c11cfca1e1cf50ab1c3a23529cca9e29c5017116a11d25bc27e50147b32af90a908cc96e08c47571d587b13a7cb7689a463f032863d0b2c0b20b24de32af9015036ca2203643a32b58e9d0dcc3720e847a301c87a12f1ca1a2a78bc533fc36633f4d6b0d8831d358cd6a3588eee3708de1165c972165489f23b87aa22762af25c8aba8aaca96230c13a23047270d887253ddc8223dd5d9f2089d9d8a9df7e69488567dc62a32af83218a7c75a1d88abe25288818a6dfc27f8885669f617b28da1798a5cabe86e61cb2aea1c986ec75a1d8888d6ffdbda6ff85b26e261b786ea1b58a4c392868849e86c51637b39b1e13b9e6d453d1622388902453516345888ee45261cb28ea1c98a3da16698846667c628b1d8875e73960df1d6875e837627b89ea2873838e0244f8b3d8a0ca362ae89b589fca3626d627b2cf9126381919189ddb461739b39063c18e20d88cd89ce1da30f8bd6376626f24d900189ac9ae1e7626704da0c9898d21e568a25f2429589896cdee56f57e727f89de36350e3006801e06d50df43790e22cf54a705c94a55b6c1764e356d35f996d25ac849e5b662570e3838a1ab58930dd9891894e15a2eb578f5e396ba11c96d95e3c46e128978d891d6b25ce847e5d6462b18a8721166cd12166574b5d296c25b484825ac574b89197421239749891c48612697a5515d44a37f94555f9e246128849a5f9624f3b18e4a038624b3928ec5891d74a129975910ec46210e540f215940d890d68237f96755f4e2022b595da57a8df6578579f5e797d188fd14644f8dee449623b57a8c6a56f622b48a8dee48762032b5a23a88aa202382967988acad6381a22988ecdea37ca20151fd47e05c91e988dc6fe1c2946d88cce0a37c94c188bd48637b949188ace02577622706f8151888c1be02880e1887ca26561621b4dd8dee4da62173978af95e7c7421d1979d5f4d7d21d297a5884ccda1584dfb3838dfa381967d883c0a60f3620b02b81b5881ccbe2e18bb187fc0aa14ba1fd880cad657995e237b95d587fcb8e0f261fb2fa8b9a328600f286a00d87dcbb287ccf663b741a702b81a587bcad2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e98d0220585361b6404b23f904100dc6e24fe40272af832a009804a36884428e1803641e92ca0db92e63558d961bb8e0e31593224a787b22528c7e31d930a8d68182207833a8078ea23aa8ade2b888ee2ef8f8e4bd88ae0138a3e3b387a62028f0a4c4403700d8a2a09d804a1108da20098c662af832a0db87ee3558d9681c86e6169960e2a7825250b8e163a18e8a29a8bbe3f1898e83087662368e9222095e620a8ac63258a3e596c7ba202560f59b8e0e57345a7012802600d8d5681c86e63688d9631984421fb832a0db8a2a09d8ad62af897228d8a962f8881e2098c962c88b963638d7e2848622169830657993ba2b155e75968e0e56f4ac72b18e0e90a4ac75318ac658745a72af89722a5882e28aa03a0ca83261ab824289aa3da0b2942e38580be15b8e8a295821a3f188da830403701284423688ad60098c660ca836e1fb894a00d8d5636595e681c86e631d8c8631f894a28a82762af8da22b5a03a169867e5838a9e09490f250b8d2a3a08e86349a0762ef833a26387662218c2e37090de0609179583d4b6592960e588c1828cc45a7321894a28a8abe3688ad680e832a8958326090a106826942e38581b63a18e8a2958bbe3f1a0c258390f22638d2a1d9888630b8cea370821a3ba8082169826d583d60e23b964900dc036012c04a009932637f92e5012c02601291a5509c65643c51a737d8dfe3839681298e27a46942970948a71012c0263198a62357804a2628a3e0138bc235f864e34a90f2509404b0ca836e009928e1ec804a57a965e23b87aa5328a2a09d86f60608295012cdfe56f88ee5238a2a09d870e0124a63009832a0db894a31987ee298898a3b38d2a43c804e509d5ce37f9671013c04e0c193b93b3ca3e8e78d7d298d28e1ec8a623b347b38a7894a2af87b13b3c7ee2528a2a09d8abe50b82c20908252034a3465098dfe3b39671509c94a5738ecf3b3a27e15e878e340821a84292bb3da84154a3d1362b3cdfe46a4a633a28fc63a0a07629895ea55e965e80488ee295a0c1298e07628a82762b38dfe56f954e1ea8d4a5098a623ea498b5648dfe58847ef1978656553462780698d1013c9424ee86268e3825e2a4a256013404b31a818290540273808e0a00992e200987ee1108da20128aa63828c662af832a0db92da4ae906a4a3894a2868d2e09f8d56365870231f8c8631da35a4b5881e060a01e0ce88ee3a892ce2efa2ce26240271fb84420128e0a3808c6600995ca82f9549009c7ee3688ad60128e0a3198abe0ca836e2528d563658c7e3218c7600995e728f857a046a12685c8d0627b8e25009c44236895e62078fca009a359579c27657986562ab95b252095862b1c1822b155e754fa3c654d8ac723ba01d1fbcdee38292ea3828df609d804a37b8e0a319832a0db95d22528aae1fb864e034857a3408d06108841e30da2da81880963a4404b3828e020128ac600d92e12b1c04a37b8e0a4ba404f28d89421e0804d03fc8fe05c8a2637387aa3ef8a4e3c18ac5012c9723828e022af827603f8ad63688a96207882a209a41a00d95ba3558a363658c965228b96060a01e236a30a8ee40372b58abe368a03a11080360c1a2563658a3631fa43500dcad625c8da22a5882680e832a4ee8d563658a3631fa43a00d804a0a992810a5ca4e0ce40ff37b8aa63828e022af80fe906a3be57991421e2894a28d8d5e570a3928fa829656563931938d8d03fcdee2a98e0a3808c662afa41a8ef95e64509552252878a19595c28fa95968e493ba1e0880e20b80fd8faca2a09d88ee1ea8ae618d8fbe034a0763c18ac615ea3e9912cb7a350644712599b9157cd5a363404f2028de2157402b013802a09b644308e9ce96bdcb6a350593364c81d66bd641325f897a16a4c679048c66383a43f382952d90ec6de3b3635b2b58da280e888a2208b6e3e64c670caa4120db8abe252a29e37f8e0a54c8da211092b68e1a35a536946a3558d9628a865a321a43a54581820cea3323a88ea623b8bbe3a295020b08a3e0348d7e2038d2a319643b31f8ad643e951e28da4371b7a4333558d7d901e076060a4051ecce92209a35e8f58b6e1ec42978e48a860a56413904a42f53c8e0253d642b23e948d904e4269068abe3688ad680e90ea4a9945a3558d9609d8a2a9048c5631f8c863a894e62ef818286588ee5378a3e35f8d2a1b7a12631994e937dcdf657a8e025794df737d8dee578642753e8dee53d642337b92e5907cbfe228641b0ca836d8b5e2d68034dcb23fa0763c19042372832d319c7668f948fb23e8182319a41786583398f6cabe81a897e25c8a8a841826e11480928f664133558da2365a07232186e685d94e58f1d46e060953d8eee3c68ee958d8f1c91a8f14ecf28d8ecd8d7cdaa31ea35d410cf0681d81720ce83362749041903c2760ce635f2b4882624ba35e644640b29087c60bc64071bd833980ec97680e40ff03fa269900d2128ffc8fe56063f38fc9212249958d8fec88e221882625763f7) (ReplayFast.packedGroup 6 0x48b543f1158d125419c7e2dc984a38b8056025808650f84626cf9c9261181d664e9ca6261a2be486593b2dc8c4a3138ca62c98d42260a48a726543f5419c7e612808602580563448b72115998e5fe943e6688c4a3138ca62c98d42260a48a665543f5419c7e61280865fe809666384563448b7238b993a2619cba486855215681e266495ca339999e6658b8650f5cbb34a8b7238ba2bd71fdc7e65e845a65c5c7f121846270e584b115a2da3445507344845671f997e11b9c3e9209506025a2d9541c45611b9c3e2dc8e2e6d0806a3128c4e6129cca2c99cba2618aba486814a39d950600885d217a9caa72b867216a584b2c98ca68428d4202580862609cba6129cbe922cb4e1f8877a921e3de2ee499738b8995920d97e11b9c3e1158b7238b8319265e10a350a0fa265a185344e486920469f261807a08b8d12174869d921e486125847e71f64877278462730648365f999a1199979916c116916545f28f945d91fca3e91ecd5e19c8d8d91dcb661de93f34fc8371914e4522b164731838a1191bc26628e82f1916ca46916553354ca46391894ed91ac7aa23d88a9918d01e918646735588a222987a63158a122a38d95918d532917d52a37c9525916c67a0bd553340794fa53d8dfe54c54fb37b94f9915ce0a54c54fb38294f9914cf963c18c61913cd5681c644731a8ac955dcd56822556b12598e9385c252385554b55295752f9cbe620f554b5528e0a55a643b2c08d4235f64373468a95388cabe388831990aca3e205607f2afa2b9469cb4e4694af3368871a1aa461f0ee94d281f8af2187641b79d9e161449b257a2c3620d44fef3fb83c9622de8a1f89889905c902803413b04e81a98fad97e06f98498f9c85687963d38f49c3d8f6c47e74c639b2c0a3998f4dc7e11b997d8e0c7fe02e87cd897cb628e061b32f888b620f614f3218d95848c69a81a5f3b34a8c152ffcc622898aa22ff50177cea1224059e317cedd6276e846674f5d7f17c9d7d7c5c5c616b5d9376485ba1799d81764dd961739f153c5c6be19782523c580d950fc05e2d287e2261877a0b9e3de2ed42cf0b982ce28452571a4a0692d6cb5a1288f61494cc12300943d486d2524864bff2ff8ae5494d25238292550a8c2a22cf4c1f1ba874e1b2a3bd0ccc6523078331731cc2e2cf47af28987aa23b87ae2b94df73f6a0a110fccc610f4deb37d95d65778dea5765c6b21287de1dd5c1717285d27185bf338294456b0cc362215aaf6ab9cc68539ac16abdaae142852e71a5aaf6ac84fe6ab5bdf897921d6e2d58a23d95b56dadb6a7ce9bde17c85be6fc5b6b6da9b8a77085d27605b8b17085f67645b6b6da9b721719b896f7df3a6f785ce7055f3b17e85ee1729f39868e1a286c84a611e99a9873c06687380e58f1cb520e960f3196a0f18efc1828e7c27e0ce4fdf28b8fdd8e4caa2244a0c18e3c3660d453df4f78ac58d7c2524f780d98d5e29e8c2c7f225862cf1ee88118a7ca3e258624b00c803e06a61cf892837186bc42210480b60f861971c6a0728088a0e899835d393cb4e1f880ee3938775863cabe209892e8d56013028805a06f80e57e1cb4e62487763d58ed17c8c1d66145283804928128ce2aa502478728c878516bc5ae7649f3a1759f2116bc5ae77085b27e145af16b85be76961631978aad83ee27e350609704a8159814c0aa13e83c980ee1ae80e993e01e99c180ec06a01c9b796dbdb6e1749da5804e01280e84821219a7580ee01268b849a873601312784a21229a194a0d28280499ae129a1cd804c492911528375d99ce1239db9140c5024a046173528615574c97257458d3814a18e574c97a3504d932448d9225b559723f804a319928f3ef8335386cda237641471d48ed23b68f563868e4a1dd8146039522b0168b4621591a71f8877541ec4ba8b642df02f80c628482de28da099410c1ba8fc958a24895d52fccbf21144fb75238e025224faf5528e025534f0b43f8d670a38d5e3594f0337b954d372c6521d34d6719da161272c9ca37f8e0a59c49cb5738dee574498b2628dee38295950cdc33a0cd89ca8f44c673aaa1963e389c622a4c5b34f8a363ed4aff28f8fad2b7ca1a8f945a335985a12b1ca1e83e473728b8735297cad23164a4f2378f01224c89236345a7289891e05c85a51eccd1e35046db2788afd0cfce0e499404f3688d95009c04e40780250cbc7a622b40ff37786e605c88fe8cc89ca271a01e29a833d013c04e469804e3828df5013c0260da804e0cb91aa46b926a03f965e1b6981655e46db23f817257a827e1bb833a0128fbe80396728d9898a28985a71ea8a4d0cbc04e009832e4a38dfe44f80fe56f432f01380260da8dfe489832e605954d0cbc8fe05c8dfe09f8d4a1c2833a3728fbe80395ce8d9898a2898a5d013c0260da8aa63828dee451922a45080fe570804e09f981655440ff2af882624ba35e327a3d62dd8fd1013ca4605c88fe03f9596250a366574a00e3ef8fd681d8f0639b832e8258c56)) (q (ReplayFast.packedGroup 6 0x446d11a45d8e0a45f543f6f69bfe16d85ca769543b2cc8b3a2c38b2a2c7a27950dd436121846e78d5437687845a67e54332f7816150ad9b667c847269842fb27f89f20be541b30ca2c9141cb4a1f88505505cb7a1ec53eb3128bd23108b022db93db3a48c954efc27a82c53b707097f94ceda1666d845a67c528f15e8d05477c0de477528b0d9a2a14a1ca3640442870a19e89293cd4a1c18a4d477c65e1e251a7197825250b4f5f28b8f5d35bc71e35b4f17861a10918fc65230745032818d524ed442718f842614045a705c85a6012928d38cca0e805811e06ca035384cd064ff8d0103fce3238480fe3604e133848f16005a44e1b98d5603fa1124a28d2a355a08a4ce8c164f64f17384944203f8d564f44d932a88d91399c0664694e1338480fe36093be40792863c591de01380163158d5603f8e661518bc2321941650c80de1ea817623d81ee5a688a94f9cd562f053df35093d328d8d8d3c5d01e4a180fe0058e6615e9ad628d943a3c5842203493d2197a35d3c5cd2a0e48f164f453371c0a3bd478c94622250c377b9aee1449e3142fc08209b478b09493dd1cacab61e242bf1ca82bd399ce665128e0e5144e673819bf103fce3203fa44d38cd44e00540ff39986e6193867219e801650f944e35590be4f693ea5128e0e28a94521c6933a3688e1a3158c8650d81828ef80fe8cc8ea647888e223b8e8a50a941a50b8e32094944142fc01619c867a513943e3818e0a51193d24f990be90c8a3682f943942fc0164f490be4308d562b586e634a871a386933631f8c1650e8aba1b7544f5158e0a37c944d50fc0164a28e0a4a153c3094a4514becaa22b94e9b8f38c61399d3c24ef8e133828015351c0a21f880e68508bb932ecb4e1f68cba1dd8bab8f78ba9296cbd233a8f35275d48a52e8e0a53141eb4be943e11f81ea65c496b90994ed07ac1ea50f847e5c4998d211c2ae01780e91d5cb862ec8ff20ee8516624458b115857d07ac1ea50f847e66541eb4be943e11f81ea65c423353b8df254a41eb07a87e208c943d0dec60216a41eb50f847e4be81ea019997208cc23211f84025fe423311f846665f41eb4be943e119847e07a997e65c8b8a08c41eb50f847e119997e07a943e11f82324be943e11f997108cc3e665d41eb07a971e50f847e11992fa08c41eb50f847e2f284660de92fa10a851214581ea08cd7fa65f840265c41eb2d58752029984a3fc8ff63ff83ba3a68e123d58e4a883896a71a91a61de80ea039827a1628d463028846288824a07a8e6639a8f0608c88a62968756275584b2d58bb55c7cb8a1f880662d59f866248c0a87d543f5c79c922d592fa70e8bfa50f84020f9984672f9979141c07a141571f4be9c3a5c4c456353543f2fe8d114bec4721289979166c22e16650072e28fed0bad43e0ba97124be846e611840a5c492fa11b84561289c9e360971a5c790055c4c2ea50f9712100985a11f98455c4d43e0ff8d82115a2be6d552fb0ba943e61092fa70e550702293c94bec40a11f9c5e11597165c48d82401cb6a2698c4d2d8d5f655f8e0a57b49a72c98b6a3508aba82942eb50f845603482ea4158b6211f846e7179c5a3128cf271581da1f992fa71189a6714880e54149a711b845611f9c5e5c497162698b6e3138bd62c98c4a33c984a4018aba8d0a42a28f9b3f2818d7d612d7165c4a0a54bec7e60768c4a32997165c48bba3fd8ffe3d58e4a03b82ae6ce92fa71489a72dba2c231389a682952fb016884e4694b630ba9056016943e1159c3a1289c9e2d89b3e4be9ca672685fa8f18eca3d98c4a3298cf22ee87e672552fb6cf971a5c78b6a3128c4e3298cea33c8b262f59c9a7289c962d48b861f98bb23fd8eba8f185e24019c852d8c2ea70e84a272780d250f84562d881b27248c4a33c9c9a2039c961f8884e076922d2d8cd8250f82ea70e84a27279ca672692fa2d89d167248b6e26680921e687d26128ff63aea25e1739c8208e9d218bbcb8a8835d2335f8d5e35485a9745d2fa1d9a1794bec2ea70e9ca62d8845650f84a2727805a4bea2c27249c9a1f8984a3fd8f56469884e7258cf2312584b2ed8b8a0fc9c654bedca6115943e0ba9c3a1289c9e72185e68978eca3d99c9a4be87d21f8a34272452fb2ee8ca615f50574159c3a1269c89415c47611b9c490bac2ea4158c4650f84564be984a0ff8d826d5cb72313993b2c98d41612c47e311805a0349d160ff9b56748984a0f98b4e71d8b8a0298bb685080e94bec4564be42eb4158c4650f84560ba92fb38b8b422dca2ed0bae48272190563119c9201680d250f84566cf82ea0aba48a64e92fa729648b3119c927278b560f99cbd920c3fe50f52fb261921a05292f98bbc05a0f99cbe11f9d22745984a71d8b8a0298bb63fd8ffe3d58e4a1dd814a0395cbf7279c9a7249c6648a87e22e282e5415dcbe41562bf2de845628d8e762aea18572fc45684389b972ec3fe360584b74887e274550571158a362ae90568bb89b1541c84e) (ReplayFast.packedGroup 6 0x10c45d702881ca039440f19389f22768d8a10397660e4944a5e2848a512843f13580fd103c40e5a280020fd975d103c40e19389f22768d89103d6b60e9944a5e289da3f2864e27d80d20bc96f20ab839212880fe13585724ac8cc65e143a717585e240a9775000c0020e985d616c977619f976d0e9c58e5ad80020e98eb6387840e10f86b625c897e29e83260c880820b4826d10fd7765c683065bc867e5db860634d440f0e9843e5df807e3b18e4a39780020ef864e5a280a62bd959603996f25c683065a287de5e08af601f839225c9776126840e0838dd648696e61daa09510fceca3d98ec63928e5e000839225c96b601b8eba10f9776126864a5a280a62bd80e61f487962108165192d7862e2864a5e0860a1f4a1a9182ca8a25c8a7a182464b25c88061e5887213780fd10fcec639296b63ae8eca3d9897219295f25a288063df978640c88722e2979610f978957cc0020298af6565902b5bc8fcb0c197192bdc1be2bd4ebb000808a024968a5bc80a60ab95964418af707596e65c68dd65d9464b5ad9782192808a024968a5bc80a60769595192d7823b28f662a2897229e97862e2a1aa1f4860b3f287950e9c58e0e94003000858f2d49785000c0023b48eba27c864e27d83be1928af60e9c3a601b96b5000c9f219389f60ef864a2bd977a182858e3878eb6000a0c65e14003000a3c65e14af716ca4125db458f1638af657c902a5db55f327c864e27d83be192a411163d77a18289f219389f60ef864a25e897e0f3800e16385aa5db458f5de860a163446b127846a5e255ef276a2e9565c06217882ae89383a5117c45e69d551f115846638b9945540d50254799ea11e9a19547c4a611f9e31540da2e79084767b654b38e5a28e1189e65519e3967b1545351484861258462754545351399ce1169a09513c46612299a9512cb6a57453f72c08b063244927247892657c504b25ca2d1287ca1e412524f4dd936a37b9371375c34a4938dd645b8e19375d24e07e834a375901a0db533b2af8fc94a6d29a245890e48c529b48b892657b52832818dd6232524f07e834a493836d22fcad227b88be2a5524f0d298161c851af2af888945fd5921da95cd16bd17e76485ad460c03200f81a145fdf165145177547876a540516f3578d561c851671a68a95457da7a76f84a27f7515788d9a21454d33a4549d5e1189d39454c48611b9e2d453dc7e8f444c7131857d452e37a05b924d446d1d635f477b1f88779444ccee84f510f0199f85393c066393507f01f907d441c05a888469f2d7869d169c8f616950ef01fa475439c4863d8417305c95951dfcb661df4fe312e8fe1166c5d216648c32a288c104fc13e8cd4bf304f8bf1316cab631650db8a28039434c54614f80153b3c94e3b34d0f2aa8d0d433c11a85c477f01f877d428c3660c5509b10482e21055093356a111423cb022c68d5a4f745a336985a1422d28213850836e8846e65244e313880fd314c73a31440eb0ab80e912dcabe2ae84b541fcb6685583712d6d07e84a8b5941fc06e21481c60565073531946652c929a82f954941bc48a125997126dcab626d4f4b768849666d4e9b2c19939317db6664f9b8612580fd0d6c1360d64bff74688567444b2b6769a3214b9925298c5ca51349cf2739c7a13c9c65273c4fe1399ca126ac116317475b283a08900ec75a00e911a26a919a2738716436909a441827e0608da23559182459882280788da237a0de45549cf00e89aa913919926ac03a449803a45f475b1d6803a4649576512475b449803b4468b2a2c790a23d2875a2738e9a2989576328803a011c36626a403b2c7803a0f8836655d8aa223891764578a264398b2a0118bfe2b98fbe3c19d9e05a852214b9aae71985761144a6355d8b2a2cc8b3a2c78b0e2984e9b371913d273ce9a55d916d1d6d0824288f4a4fd9176453911a315875a4248bfe423475b45d875a4528a26453911a2738e9b37f9111273d16e3558da2434475b45d914e4468c5645d908a1d68aa28728aba89f8242273910e3a6906d273caa241f8fbe3f18f063a28c62273907243b89c6197942d41fe0c2382907d422cca64228f063ef92fa8038a26454508b3159176318a13a433505f2898c623c196993d2d11a41791ae3d293f6315911a5888d5681c86e65659089588cb2a2c78ca14fdc04e44f41e73f58e6e0795083420912e38291a146bd57644f506728f8811417d05e38290653d2c1723d251472ada27d428d18244f508b4288e0a422513f46b913e37b9145460cda22b5876225d93f5420cb2a2cc8b3a2c78b0e8a14f4b05d9081228c94a6b0474f23788221ea8fbe3f58f063d28c62228850a1d350d358890d1454d18245d9151612cd42360543f50f9bda16e85ce6db569b3ef92f954adb0e6c586066b7545703fa292868543750d9d66750846266f545316b945275f9d91514c5ae1779d91513c5e2733544b37c919946bce0a37f91ad510c1aa0d452fb23892f945fcdf24645177253a0dd))) (q (q (ReplayFast.packedGroup 6 0x1259d8d5dbe19e86657676a485d2693575f118847e7ad85d27c454131f897353a5d2b2504401713e8e9600557370298b8a851571b2d2862d5bcde7e1429ae5351c06635144931d884915b9cc8206d4567801856538ec0a62138e395adc75e1d888ca00e445f11780fd5a6c9e26cf55038998bf22334a1f2aa8a1d124c75e5888039117d502124969a118845d5a6c49279e848e6824493124849611999f55a2c4fa779562324f88cd57cc0868b6545307a9c9d41bd45241b9c5e1219999514dc3e8eb997d3edd4523ed559702194b38428d81519c49678a54136ec940f6e8849665153ff7919a0e1259e994acd2b2118847e6f452b3652846665a52ab8b68f1752c946526ccf1626c4fb73ed92aa128a3d94aad9ae11c99e9481d9d21189d5546ed1ba4819bba1729e9d481c5e216c9bb546edd5e8789b65405d0166874f4b3d29d5d443c4626d851071da89022f150bf2088d0d40ac53607881ca64c50176a0848a66f500f2ae9415067c19e62f4fef2a48dd22354fcb2ad8a3626c41e7079a00d3edd45275d9e4211b9a2d2d6c4a22d64f5370d9c4e1849c413b2ceca3d49d4211f99bd3d4c4a211c99f93b2da82771846e7a14ec750a847e1289d393b0c3060d54a3327c8a313aeca3e90c4eb727c8be23c9430328b8f6e3a283021fa4e7b02b88ba07d8e4f04d81a938dce423958155326cad62b48c99164c05a1644dc35748d7d367ca361e74cbf32a8cbe5214d8b03f8d3707a999a727846e7174ccb28d8a1132fd4ba38194bd2ffcbfe6644cab3ed8e0a38394c52bdde926a2846e7734aeb63c8db263a4a8f3668d9e370a16d25dca3634f8d7d201d64a321966d15dc57603f46ab382935519ace0a548462f02a8b8a13e8fed163cb7a3bb44d33819399132cb961f344c31448522787446b133843384680fd103cb7210543ab134901603f415b12e80fd03ae2163b1400f25e89764ff4003000973600389f2276808b1018d8d003c0ea5dc867a0009736022968a00397665e196b6075815a11584ca5e28b4633283aa5df87e248a8856800900e3ff8aea2ec43ab00097362a2897225f8a7a3119022025888a09b894225196f246e92060949219056d78600097365a289ee2768d4e5df88121f883aa512a2fa5e5815a5bc43ab5df96b600397662a28a7a5e2888e125940d056d68a000973603a9772353977e1f8800e5d9897226185065048f520fa83ba561975e14e989103ad6b65e1968a0009736022864e03a96f20ab89da27d82f2003976625c89ee075815a311902235388161328942251978a33291b9056c00e5d9968a07597860009736022864e03a96f20ab89da27d82f227b977e2048e4e1f888564aa978a17a944a5e540eb25c897e27d89da023826e0c182f5022c00e00097362a3897a25f86aa1ab85aa18b861a022841e25c897e29e808609b82d20c8408b29e8325003c00e5a280025cd83e65d780a65e1808a5ad805a130978a12f8a8e25e897225f86aa1ab8af616a86028318ed23b68f56392922a039977e1f49021022c00e5a280025cd808a84396f201783e60ff975e5dc97860298b8a056977e1f880ea38f83ba0f3860218193ce5db415b0008d4e5cd408b000973627c89da0ff8d89003c0021009735000c97225f80025dc815a003840e5bc40172e2a051003c00e5e580160e4808a00097721028159022d44a1354077022a3b5003c01611580765e18b5217e83aa05680025dc800e5df84325d7840a5e1815a0228eca3d980160e489725d9846a1e787d2201837a337978111acb6e135443305680020fe97710decb52095cb8a2ec400f005845601d97862d485fa0ea8ec239e8eb60ee815a000977225e897e26183fa5d78256003822e831837a5db415b19a97665a2806200097725e18b5211a8ec63b28e4a3d9815a06e84321f487e603797825ad910616396e65e28caa2eb8b8a32f4cab3298caa25788ba5e4443319a97665e1968a018846a3b28f662d480025dc83f238d975d056d68a018846a3b18e4a397866a5d9801611580025dc8eba5e08fca5e48d3633b87d25ad8432210815a04a96e6080a0cd10cc7d210c89613f2c0025dc968a018866a5d98b5211a8ec63928eca3d98eba5e08b863f2858e5e28caa2eb4fcb2e18cb62ec4ebb1f98d3703980a632fc3f25d7466b5a28cbe5e0806211a8eca3d9866a5e14cbf5a2853632f8d365e14cbf5a2806211a8ec6392853617596e65ad81d603980a65d797865d9801611583925ad84d67c6979232fa15d34dc0160e4858e135466b33787e62ee458f25c87d21f8977e21ca34111ac016115858e7fe440f0b690bd005c01627c8d2a2768d7d0e9c7e244340175e5944a5e280fe12896b5000c0025d9840e5dd84820e484ce03f400310397761d080025d783a65e48b9a0e1864e25e897627c89da0058bd22cf8b6a3624017103977611a80165e2977636e857219a9785192ccea2f48c9510cc20e5c643a70e980025d783f65a297860188b522e1a3c63b28f66) (ReplayFast.packedGroup 2 0x37fa4554bad2ea90892dd5e0c9ca571542b0d997813b1cec6799942a11b9da15e0c19a24f977e28296222099781465d18e4658df244857832c48b2e8178c4e4a3577f06683515ded77a5df84821219a7d5dfe1c67b8577b7709d7a12399d15ddc5fa7ae510f64f910e6d9577366c9d5a)) (ReplayFast.packedGroup 0 0x19b066836624f942a124857a85a82215e2c47e6355787))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14311925769224),(3,8636626986706594),(4,14315832778760),(5,2021311396764721167),(9,27556889119),(10,28505354389),(13,53828244),(14,105667),(17,48053905),(18,14537822081400337),(19,130798),(29,16315023723145),(34,33074268809),(53,17280321821380),(54,23381421615641),(58,10312394185906692),(59,18151611834377),(60,2254040225876890908720),(63,88108),(65,29043820679),(76,20493313791503),(78,14183496228486),(79,27702433451),(81,713739135547895835644922884),(86,31854512684),(88,31452124815),(92,3876957338484241),(94,13081981310101),(95,4511953608862442189),(99,14321486209675),(100,3501489495608205956),(101,14321487258247),(102,8493679984059018),(103,16383070518923),(105,7258857692533897),(107,27690344591),(108,32936921749),(121,1750392826890819592),(122,22859012653),(138,55933088),(140,34124120116),(143,32530851479),(145,5046603828508764177),(149,12674084652486695),(150,6836921314907270),(161,41759374),(165,4088064381053465),(167,48053902),(168,605607847986846455383295138),(172,19248976242696),(175,6146009968129091592),(177,31854777994),(178,12528190827145),(179,4439367421650092697),(183,4439367419895815815),(185,22347949590600),(186,7189315729775117),(187,42021524),(190,17213082679467),(191,9893142582298644),(192,7586881547922321928),(203,11765270238237710),(204,600638189952170999322),(205,6351137682297994766),(206,19662099983374),(207,8454161574429200),(212,21516594318),(213,25543392918),(214,13079693835915),(215,25543126158),(220,39209687077),(222,12674084645129765),(230,16524545476653),(231,16868142848172),(232,17555867407561),(233,3699591022661129),(234,8316454741559356),(237,20080191621636),(238,199463),(240,16448427742887),(241,6625677509207172),(242,20217228447238),(243,20217230544390),(244,156453),(247,3753480927345676869),(248,30917873286),(259,16317298068616),(265,1206513735508808806535335),(268,12942929122468),(269,219929),(270,3948284123815949),(271,16241463478316),(272,130743),(276,31452124810),(279,16243075668138),(282,25279157412),(292,32397664910),(299,17487022116011),(301,30659676804),(304,4294052922707957263),(305,16524533654160),(306,16451656322694),(308,8455123781059102),(312,16243075663916),(320,2282522471245507560610),(321,11407790846519817),(343,60666040),(345,12709263508266000),(349,32392946220),(354,32258727981),(355,4602519764505021090),(356,1894048284620626441),(357,8670639898832007),(358,41101321749),(359,4848197706489269252),(360,64087735),(361,3418322745441809),(362,32528492178),(363,8597930794108981),(373,9293628614382084),(374,5047132006406958088),(386,14527779408516),(387,6836922120737924),(389,5588936221332884502),(391,26737793322511),(392,32931931799),(393,7331012052806152),(394,17480431259294),(395,3947878653644303),(396,4257884226819512373),(397,1750639122732821512),(398,33081633464),(399,729819441663666314783),(400,14937676148402),(402,16455824940209),(408,8812271953355915),(409,13147069030543),(410,16509481026100),(411,1163753641890538370178698),(423,8536936703509),(424,999173594924280950406012438),(426,10874471606302),(434,164639),(435,32677140652),(436,14389802781321),(437,32130567823),(438,102072),(439,2264039697964074370210),(457,14868144796308),(458,8494098758861986),(460,2092913038010362900),(461,1551520861901215186039304),(463,1876493624525727752),(467,1667725404525515783565359),(469,1035020967602979360265),(470,66928279),(475,14665219674760),(476,14321488071822),(477,11406618723912196),(478,5840366359381545476),(479,22276404709925),(481,15146926024837),(482,1533938094008709640),(484,15696548434117),(485,14595962014340),(486,15695473642116),(487,15696547383940),(488,22279762250253),(491,3419216906848264),(492,32943220915),(495,8315621627681297),(497,27029221000),(499,15833181032070),(501,23665381415),(507,12523602733593),(508,4331069512449335432),(510,53821588),(513,4602095270048606286),(515,27970078856),(518,20484992816653),(525,7297136859622022),(527,16108059989642),(529,9293629689696774),(535,16589230019214),(543,16592452820682),(545,31730014916),(548,16930540973734),(551,11759152459977801),(552,16588959996561),(553,11759150178276366),(554,11759150178274318),(555,11759150042745870),(559,17209451449999),(560,16453804856975),(561,14871378629256),(562,16383207118022),(563,14321487285390),(564,16383207117966),(565,16383071587470),(574,1043991538481925733910),(585,4330647011117537297),(590,14252096430734),(601,15695473642133),(602,66617396),(603,19661164658193),(605,64604885),(610,34143781448),(611,11969020535539732),(612,11970670340647444),(613,8636831934535845),(615,17280321822925),(617,16868143119570),(618,20574709905),(620,7755433906362533),(621,14872049166469),(622,55918740),(623,8599858836490885),(624,16797136160916),(626,34146927188),(627,8385585190298159),(629,62971950),(647,23380213668425),(652,2310300989995770543263),(659,2292126543291641391),(662,16868412056236),(663,8988949456986831),(664,6486178019953173),(668,7984500744212),(675,4602519489358691490),(683,4403895196725782),(689,23376050819604),(690,13449173917031486),(691,17476657136193),(695,23380216818244),(697,24202299093072),(698,4403829685674604552),(699,211839),(700,34274890911),(701,4258728101983330349),(702,9432784883685892),(703,31869739209),(714,4293630721249009164),(726,3840667805293066),(728,27432884296),(746,11442631629916232),(750,48347796040),(751,213845),(752,64590520),(753,6677218756628),(760,16455554414802),(761,16451657373322),(764,53303467),(767,8317831812784205),(771,16998448837256),(773,2092665373828857369),(774,2021310365301481487),(775,729819441732654226975),(785,28507736741),(786,32274487468),(788,10703760611107372),(790,60140237),(791,4257602339525904404),(792,22967089928777),(793,10105486972067342),(795,11016496292491),(806,63037151),(807,4349224855142499490),(810,62964270),(812,12530075127439),(814,2003299613900048900),(815,122926),(818,8670639901215894),(831,41755271),(835,1948551218563944980),(836,16241463476269),(840,16383072373902),(841,17212950832818),(844,221977),(845,16240656597037),(849,3947874484231689),(851,51730597),(856,4602484304986602658),(857,48055961),(858,15143559574164),(859,34288004767),(860,8036082504790192),(864,125112),(865,34289594552),(866,16240926607520),(868,1750498178957590033),(869,66974958),(871,15697218472580),(880,33077440723),(882,5766898775895075376),(883,24202299085329),(885,25682068111),(886,34291182830),(887,34291182782),(888,27971127435),(889,34290130110),(890,66707520),(893,3970782161138690185),(894,66642497),(900,2264094128735836004514),(901,813190148403008123929),(902,66972910),(903,199475),(904,3699788616700867217),(905,8812409389685445),(906,7298155903778819076),(907,30646815381),(908,8707403610943641),(909,9329083434669060),(910,1080596124995833305609),(913,203529),(914,207625),(915,14179201261190),(917,201485),(919,207629),(920,199439),(921,22279223282185),(922,217873),(923,221969),(924,7281835314229838882),(925,30646815364),(926,16452051345033),(927,220001),(930,215833),(932,27836909713),(933,8315629296704020),(934,64345812),(935,32935873173),(939,416168888682548992158728),(940,221983),(941,4457981194666083490),(942,66971849),(943,16797136956052),(944,13082109488277),(945,8316179056717869),(946,8316591373581357),(947,32812405393),(949,203559),(952,2198555448270330287631),(953,12391577135651401),(954,34289608370),(955,8989294401258658),(960,12524015878198),(961,211791),(962,21917630518),(965,8316179863597101),(966,211767),(967,215863),(969,17005177570466),(970,181017),(971,15903244784264),(972,7826077119501962),(973,16868546303148),(974,188199),(978,4257884089356409380),(979,21515020433),(980,3429009964520205860),(981,201541),(982,203589),(983,9856644067895313),(984,20079520533005),(985,208745),(986,32125832847),(987,215881),(988,217929),(989,1016519721563463126084),(990,213837),(991,14595962014345),(992,19661164658202),(994,7568867561991580686),(995,217935),(998,2162420405603339437218),(999,5047133655674399752),(1002,7444104811786046486),(1003,16517127503926),(1004,54366865),(1005,16241463478317),(1006,4439367835568378503),(1010,32805067460),(1011,34267545238),(1012,125081),(1014,15147331818117),(1015,9856648229432337),(1016,32274470565),(1017,276136600307031751799606276),(1018,11757088458445326),(1019,8989291306385038),(1022,203625),(1024,14871378629316),(1025,3947878652857862),(1026,13483184410630670),(1027,32941368997),(1028,32805857940),(1029,4258095195590515212),(1030,126105),(1031,130713),(1032,28506688165),(1033,30646815371),(1034,14312722932233),(1035,8989020060222626),(1036,16864778488452),(1037,4331880542538671310),(1038,32125832838),(1039,14664681468548),(1040,16519539228689),(1041,11758256690334734),(1042,33612737226),(1043,1034911435144213831684),(1045,6626366317419021),(1047,7572182309449),(1049,27029768328),(1051,16241461903405),(1052,8458842297917486),(1054,31854512772),(1055,5232362018853),(1056,3176525657860753940),(1058,31724757156),(1059,64343736),(1060,60649625),(1062,12116951122585),(1064,25274689681),(1065,33618519730),(1066,24460951071),(1067,16247378249867),(1068,9857678894707208),(1069,16452047937679),(1070,203557),(1071,1948551218833166868),(1072,1737170469836129591343),(1074,14661992661145),(1075,16590437715089),(1076,23098318353),(1078,34288804035),(1079,8530729332963374),(1080,27690344069),(1081,20079521843725),(1083,5782117832741),(1084,2093088959878151705),(1089,6677217972756),(1091,3176526770794154004),(1092,8423454726758543),(1094,8670227448565957),(1103,66684513),(1105,28642216084),(1106,14175572082191),(1107,12117487992877),(1108,6486041952284717),(1109,4402421487757451276),(1111,4295743298371876909),(1112,1811173830294194124847),(1113,7826077127376555),(1115,64847518),(1117,7472847441398324),(1119,7472847441398336),(1120,21245010063),(1125,66668128),(1129,5047133657292357145),(1131,31730014922),(1134,3320924260654934576),(1141,16864779538629),(1142,17209452240589),(1143,1533938095216669201),(1144,8318657665536657),(1151,7046783062809140),(1153,4401505865145014820),(1158,28491950096),(1162,11407241090701833),(1165,2217217242806245169680),(1169,3826243859171543568),(1171,34132754462),(1172,4330926565714339917),(1173,7826077123958955),(1184,8989016565060799),(1185,64072340),(1186,27563998865),(1187,32408445073),(1190,7191375158485576),(1194,1700277052335438458925),(1196,8315626316912148),(1198,8421595539381896),(1210,34131181592),(1214,24202298039885),(1219,3824407115991386648),(1226,66974910),(1227,7047339814490758),(1228,16731107346604),(1229,19664387989023),(1230,7473408101683332),(1235,12528164811287),(1259,2198339071678865235494),(1260,64081624),(1261,5638851964182024),(1262,28642218644),(1263,9857678894707220),(1264,1984579946863159833),(1266,16313948932740),(1267,16860746438821),(1268,64596664),(1269,16524814698668),(1270,4331880818486380689),(1271,16937938176184),(1272,164633),(1273,66949816),(1274,16524814669969),(1275,4602202692574348450),(1276,43638872101),(1277,34154340069),(1278,53835924),(1279,4403828865601919530),(1280,4602343361617167522),(1281,55915153),(1282,33201667726),(1283,3176525666048037908),(1284,1034912703155321967108),(1285,32939009701),(1286,4367980190405057186),(1287,166669),(1289,2093088959743933977),(1291,9857679023157780),(1292,31854777999),(1293,6697148184820781),(1294,99953),(1295,8597655107217461),(1296,3716606539054781574),(1298,64346835),(1299,5992627891886604),(1300,16240655489578),(1301,16243074618532),(1303,27029237896),(1305,1644936745538219693069),(1309,7043551098863662),(1311,7257884856958479),(1321,7254583902216719),(1324,24741235332),(1332,199467),(1342,34124120628),(1344,8423386415454379),(1345,16313948932745),(1351,2105997085067906918412),(1354,2198483468341934059022),(1356,78388),(1362,32260022326),(1370,2180107296821870860808),(1373,130719),(1381,24741235337),(1396,64342227),(1401,16520355824206),(1403,33612214986),(1404,31854774921),(1411,16521161130580),(1416,8493685769052814),(1430,15903244784324),(1442,1737062235410834150415),(1446,125127),(1447,8670640302034070),(1453,62496963),(1460,16247776430125),(1462,3716533751274545679),(1465,4349895001157473414),(1468,2198555242800705986090),(1476,51726893),(1478,4124282221514255),(1479,1967268544432590345),(1485,1034912703361480397316),(1490,15349722466349),(1495,1154437350379923518007821),(1497,4403828994702846476),(1499,6274935719748653),(1500,4257672983122303524),(1501,2253715536025596480021),(1502,8597929716672557),(1503,14246448278673),(1504,34146920512),(1505,34116764212),(1506,2180035238952417630728),(1507,16247771650597),(1511,15349724569665),(1520,4402949244878872597),(1524,63028800),(1529,114360),(1541,93849),(1543,6203463698489870),(1546,28938422462472),(1554,32540567736),(1562,14311925762056),(1569,4294123993434185224),(1570,1921998196476869644842),(1572,20217631100425),(1578,151333),(1588,4440177901580423830),(1598,19662099985433),(1601,6020790444393520654),(1602,1921998826287517700668),(1604,16383207119558),(1607,1811173899147758827570),(1612,3753197108367465481),(1717,66957496),(1725,32946903764),(1747,2092913038017704470),(1748,7050432593597062),(1754,8597929985124405),(1762,7261737451814929),(1783,7046782928591424),(1789,3753481068554002485),(1797,8596278272615957),(1838,64053925),(1841,2236405857767107429538),(1844,8597929985130549),(1849,8988604112669841),(1850,14590714915474),(1857,26883437141),(1864,32805840530),(1869,8315766739854381),(1918,4511848055745124499),(1934,4258306302629927437),(1990,16455819415183),(1992,3392345773231579661),(1994,473643229883098932351881456655),(1998,4416522781552033305),(2006,4258729340805604397),(2047,32528492181),(2050,31586339477),(2051,47270111824),(2052,18151609473545),(2054,7327705995700744),(2055,1206513730503195102030862),(2056,66968766),(2057,27836912270),(2058,48318088),(2059,33733826186),(2060,181077),(2062,26349742085),(2063,27030023335),(2064,17279518606498),(2065,4151347050875278498),(2066,16524806543015),(2067,16524812852395),(2069,16864778488455),(2070,32931145362),(2072,17486887361703),(2073,8811378329067147),(2074,8811378329082027),(2075,17209454057099),(2076,66972862),(2077,211743),(2078,32274501324),(2079,53828256),(2080,8811376984816277),(2081,55918725),(2082,66972831),(2083,16247379041997),(2084,1750639122740687368),(2085,4830535838628321796),(2086,28494080647),(2087,5984586550283639364),(2088,3970782161138690180),(2089,16318115461330),(2090,7047339143139972),(2091,14871242809992),(2093,5047133655950176790),(2094,27432946341),(2095,8601357543961),(2096,24202299088921),(2097,20217633197574),(2098,32123213450),(2100,2217922836815307953806),(2101,7047339142091398),(2102,8493544826543240),(2104,1206513730503195106229782),(2105,1206513730503195508882966),(2106,16590439289480),(2107,11970669802986004),(2108,9857680237408788),(2109,32931145365),(2110,8636831934548116),(2111,1750638641696484369),(2112,15696548432533),(2113,28494080651),(2114,32928516740),(2115,32928516757),(2116,64581785),(2117,8596684682844709),(2118,12942928594989),(2119,16588413674126),(2120,7826077124483243),(2121,32399263889),(2122,150285),(2123,4401717383694146085),(2124,1755652461492973095444),(2125,4602378266265078434),(2126,6020686059509407263),(2128,185097),(2130,4257600674257446925),(2131,34291180239),(2132,4006810749037784198),(2134,185125),(2136,4403896404685334),(2137,13561404411016),(2138,6836920374334601),(2141,10068167589903894),(2142,64072388),(2143,14317315498629),(2144,16524812864206),(2145,15147331832453),(2146,16593123631247),(2147,32400841389),(2148,8988400770710690),(2149,34270697119),(2153,3753621668585568301),(2155,15830223511716),(2156,2208392868298451162762),(2157,7331291516149805),(2158,31733160643),(2159,4602167298820759696),(2160,12942926991405),(2162,55937177),(2163,1299467442984063494),(2164,4257601787595597836),(2165,33079806680),(2166,16524814698700),(2167,31856088719),(2169,1804118820294498826),(2170,14179207298191),(2171,29975465615),(2172,185127),(2174,17486879217319),(2175,39489129999),(2176,63028861),(2177,12674015933009969),(2178,14177456166025),(2180,10703271248812048),(2182,17475986292766),(2183,7472843820673088),(2185,4829407945452687876),(2186,17474107244560),(2187,34124103726),(2188,34124104238),(2190,8951003394900015),(2191,66684480),(2192,17486991908929),(2193,8318859116304932),(2194,27687461007),(2196,20149866646628),(2197,65632419),(2198,14173283327040),(2200,7191375154029120),(2201,32123213455),(2202,7507624615810182),(2203,16590439289540),(2204,8988952148429004),(2205,3212344186721561108),(2206,8530729332982897),(2207,29583837332),(2208,55937172),(2213,61971139),(2214,4403830242407389756),(2215,16521854556304),(2216,53835936),(2217,4258307129145063480),(2218,4512023977606617231),(2219,8812546829424783),(2220,21244223109),(2221,11759356201950751),(2222,57760416),(2223,32939264557),(2225,8458418553920064),(2227,15903242946696),(2229,1750392831999753745),(2230,31854774916),(2231,16590036636296),(2232,32677944012),(2233,16317309627028),(2235,20217633197577),(2236,14936870577318),(2237,25279158947),(2238,31854774933),(2239,8989227832695505),(2240,10877042234505),(2241,8423313525252744),(2242,4331069856449372296),(2243,12942525941905),(2244,8812748416308373),(2245,65894548),(2246,16515785065009),(2247,8949350357302815),(2248,5074323484465680),(2249,137993),(2250,16524813912782),(2251,3753903960814033468),(2252,1206513731101948720725518),(2254,1995876161350154129540),(2255,45432980),(2256,16315023724741),(2257,57760404),(2258,16590439289497),(2259,16593122058385),(2260,4403895196728857),(2261,8458639103828104),(2262,2356183346201023059106),(2263,4403895196725768),(2264,7472851218407561),(2265,28642218649),(2266,11497396838026),(2267,16247378778769),(2268,8493544830476942),(2269,16593123117201),(2271,9912264712749),(2272,15833585258121),(2273,12527378382359),(2274,12116140825733),(2275,21380014734),(2276,24202295128593),(2278,32274501292),(2279,19662106279438),(2280,16317309628629),(2281,8493546444507281),(2282,19662508932622),(2284,4530250790168795836),(2285,16315023723140),(2286,8458432382542400),(2288,2356363878522562372770),(2290,2688233098690179606),(2293,1140252706465952022758562),(2295,185157),(2296,16593127055053),(2297,1967092831809968650),(2298,6203462870114831),(2299,8636419751910090),(2300,8458012549489216),(2301,7257889295340096),(2302,4331774299940685968),(2303,3718009644050841617),(2304,3718012876016095296),(2305,14536583247838742),(2306,7085552543541384),(2307,19662099984910),(2309,24202297252425),(2310,3392699689557063727),(2311,12425591528131598),(2313,34116763700),(2314,27970079880),(2315,32237715508),(2316,66971864),(2317,8636899848725706),(2318,16937532633300),(2319,16507732263476),(2320,14592597373077),(2321,6885977045511994415),(2322,32946890917),(2323,130750),(2324,3876132708717076),(2326,21515021457),(2327,34116502068),(2328,40157236),(2329,1579626371954471625069582),(2330,11759150042456590),(2331,14661984791688),(2332,595841864647958121852769412),(2334,110775),(2335,103095),(2337,43650175560)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29541,get4 s29541 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29541 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3638d8228da4497a7c9e22799c132e9940144ec1b235f513333e8afb0138de92bac1368da459f2629589093d956261a299092d78256b92ea655a29a093824a2ba898669a9fba6c7849636c80a204a8afa44e913216755af56a95ae37b95a16c0d9560ab9b01655dc1265588567015e9357698ce58d5c5b7889e0e2619b956cccdea8c58d956c0d81263a88566375aa360481de00452434909222633c74a8a944db60498ea63398de1d2885656941cb07298120709825117c4da117556b55a9811072c1ca075992d69fda7e1259fe163cc73a71653df3608d963558d9a4f756f32788d7d1a7db2a6c79aa26cc9b0236c869d2bad8de85e98f22ba8986573548f88b948d2d9c2ae6a844f35bc84f213b9b2d0ded2225698912575407f2d9807e1dda3de0de58ab87f98aa0dc43d378383d2782560f2af8f3141fc75e5834c531f8907d175c7e217543d30dc83d231453f72f48cea12ca06a36893f63104e37016812a38da0117a2cb9a2fa88ba3da844232845d70198b4e175a142881522f48b892724489256b0c05a6b0a3261755e8704a81c678d5237076884e879522f48b890e48d42e30b882da0c55e371f6884e2d3a1e548bd242246922d6b0c12a889533f6b0865a4cf5b6f28891a564ec36a045867a3039019635c11a859a125527cc8601354972ef8a1d51fd5a2571876a56254478c795de1c295454d0d49e525876a52b530f3219b6d48fc90648f52174c3947e05b8182485530f471936205d93414bcd2fe4c392f149ec252288a0ed49dcd568a798d549cd27649e876a49c54234de876a4e54c03300967664e9635300de365118c0250853332c29331765da52765846e7955e476949d961289f7d78dcc0630496316dcdb7270484a26555e2f8e89c65775ddd63018c0a56a5dd75788c125695da7538876a5375da3563876a5695d9f76f9a7a11b9e7d764df226615d031f99ed159ee0f21ba9679722dd021459c8975fd46215192016f6c3b26f64f3b24c821931cde767e9850e7854bcf0ec80fd2e3d89e06f9aed0f2cbce0298b8e14583ca3ce8c7175dc53a15491ed502c85673c52c350287594afd2be1da92c12fdcbf63aa5d5f14e8c1d0bee02e0be5cc730d9cc5607ca8a6075d4315ea34d513c496513477b2d387792d6c12a2d65113080911174eca7a0c84deb37e8de96cfcda26cf43b70d9a085018c0620ed50e72d490e5230ca862305d1731f8c76321803a2cf5d1308090b5737cad6919414701681450bec2fa11445033568501731ca828ec4e172888e15495c6e2495581f29fa1b1265cb7a2654e230d88e214edd81e8fa81ca4ed5cbf03482b131ec82e3e64bf73e3925120ccc6a2fd444b31e844a20c52532089251728c56e03f5c9f1d787625835c9b15b82110ccc6ee0cc534b72a9cca1739c3d4cfc65e53546f31bc933e4d25c973828dfe49a5c934f192614eac03a24f96b54e8ca3635f52532378fe92adca3691e46fb1be8dfe4ea46fb1be93a1272d25203f476f2729c910cfce0a0cf42a325c8c5a2ada0420a8419b250876d063c18e06649cb37c89ca5995c932729669721d15a4179179528d4aa528905e526563f7218e0e382963d721d632381963571fd59e5988e065995c7b233803926fcd4e26f5c6b3819525596c9465965c678298c41717cc3603f5c5b1d29f6d290ca428d25c573568d5250653ab38293a91becdf24e746f31be86f158bca0658b8e31590c57203f53c737c925d47dce0a49a51e7479854615493c5479d1e614e91f558ed63a37c8dfe58d563b58e8e0a59040ef2eea14203b48a322880fd714cd2a1938d81713c9ea2838d7d70dca3e89b5bff19c8d8155ecdf255e557355c8df237f956d55ecdfe4c6557355e8e0a55c5bf34c98e0a4c7533f1bd86ea4d746f31bc90aa4cf567b4f88dc90bdc6f237240f70a280f60bd4dfb37ea2423828df259e5bdb2c0a1ad616c8f2616411304484156eec0ae393540b07e94096dbcfee3764ee36bb8ee278c540b822871a5025b576a69ba21449b8d6cfc71a1ac5b172d3862d6bfdafe737443f3ed843d0cbc32e4335aff1d29cb132ecb8632e5adf06088ee8cc5ac34ab86524b15aaf3339ed1665cb1a6655a333bb8d9566dce0649759b37858cc678659972c98c95664c7e65cd44d366484d14c8ce0e3829321664ce0e38293a5134c4d24e7598f5528e0e381956d65fc0de23d81ed3abc27a19686f23ab4bf705da46920cc8322fd59770a282f564ecc0a03f566f1ee8ca1494d252302966d641cd56635e1d689c4d633608d523504a8f2a38d6162fca822a48881616c18264157973089cc558bc942047a42958acbea2e58ca1583c8d600e4af38658af1567d60e3828e0257252db4c48e0a4b64fcf58a959d1d6c75a3f34a333688ada1c6a08a28ca02158ad62a382962d5e4d7925e59db612999c95e5c49e1289a715e4da8e775849a7f4542b04f916522fc69204f8a9504ec0c627b8a9622f81394fcdef20d29afd1dfd3f21df42230208215) (ReplayFast.packedGroup 6 0xec8556813824e10181aa2e583ae2af836609c8886222821a90a860a20b81b60b7832509cc3662b7a04e093867255289d619e8b963558ad6236a44e374859625c8a364128a122078272009a0e25934adf134936d165df161349c7e009827e59d93168589521156cb1a2e4a439136c45e4228c9a2fa83822afa1ba37a84da35583b21558c966e5824e10181aa0729181155cabe2098c8e4fb8eee25e8e41136c0fe136855a155a321136d18243489d500ac05e44c8ade11781aa136908a355802a1018d8e27a85968e3a44e046a0ba04581ba1018d5636389ea0fb8a363609416191954a2de95963509f161158eea1d2963e17f884a7df45971018d5636389ea0fb8a363609416191954a04581f239e402b27584da4228bea06e8d562b5802a19c83ea19e954a165821a9138dd24908a3e82b813e325904a49ccb1a90e524382e895222d904a7c5963e71f853a479876a17f45972b5816a55da44e36886e68ab8c46165880e7c5963e1349c7e09f833a3a8a0762ef8fbe479a416287967634b9521479d61e3829611165c8ba482402b44b84da4228bea0e08d562b591e6084821a0d9836a2368d8e360841e28f8a3634a8b7a4758b9a8128eee22d802a50298ce56985964b84eeb11086965528eea34a940a6339f15479c4423da841d470de721399e1142dc4067ae44db42281aa13684060fa867a42d5183496833e48850b755d836e0c598526619cfe02383c612581d646080e1136c1aa3558d8e360a11227a8a3e28da29e50591d64909dc213683ee191954a55d836e39edafe7c54e434598ddd38fdf2e76c85ca7024adf0178de906accd23369fd1017d13201781aa422845e341869f2528abe1a78bf2353888d1a7d01e141d1b681f41ab341845e422892e87e8bea252824a3288b9240681aa821824f4238d8106ac13639e90b606a80361078ada82689720b7424b092a002434948d092c0fe4798dfe75d405f44c908a117824a3418c8632991c206e920a01783ee08284065658456038dcfa71b8c1a6ae405f44c908a117824a3218d06470920a253a0ba06e88da2fa901e3558ca631582120d98ade0ec8b7a25d80fe1109f6e114956a69fa44e3688696841869e0178fce716971a7f4849669c405f0289956017850603980e209392924178e3d093dc5a093971a7ed4e3f56c8e0a592450738f8e423878f5616685065c69f312b7e0ba0e08c7e321803a4078d563298c563bb8a8e7e186e62a68aba0c292d619c83ea1a5a3c234a8ade3f392fe4d895a24df8c165424adf65592722b7929209495124d3935683994614a4d562591939252b827a8395177576954653ba0be5714adf8308fbe3f0a0763c18bbe2b78e0a528853a17f942245da13a30596492b7d2920949da62b752934d995b25209336550527349c92de4bc929614e85fd49cd2da8038fbe3f0a0762ef8ade28792724af92ee4cd92914b5cd8234a940a8a985961d292d64b7905e4b3540b3f392fe4d89e92568937e542827685853630a594e2382950d4bfd2d24bf8e0a4c0520b2fa81f67a251c344c908a0928c864078d566e5a1be1f48eba2f08b7a10191b60c58e2e11598526619ac26ae51b755d836d3c4d20238292093c3ce0a46d45976c0a2a500acb7a0e0830a00a95ee80d429b47091be37b91b5092c45e4229132341824a8018a3e24d8bea0e0829a2df809612d8f2639d8d7e06ca3450a6cbea3288a3e8b3840615741072fa8e4e42d8ca20a681062b68b921658c451cfc59e1da978117fe0ce7ed424b422a0ba44c8d061178bea3298c5681481ba24f993a059a1fa1cf8672101940a084836682e8c563288b022c6872282c864e059a0ba0e4859e4ba896a28b824a34a8d7a3508aba861a0a209085fe3c38f123c18436318942e4d8424b059a17a80b8242092540b07f99865029cfd80bc59e5e0a45256d95c389695c11cfc1ba236841e8a980d207d820a1d2822a0c5859e5e082421da873e80ba0cf6c78c1a78360b31ce9fa66c69f9e35198d9814d08a82e8d061178bea05989568628c820e0a00682c8b7a2cf8d3a833874a8a98406072a051833c59e5e0a0021da9a6a0709b1d82ccd82821c406072a05f800a0537259c9180dcf262cf8d7e25ea435642e0025e0859e242990980bc76a9149fba30495bd805cada91c460f1838351801d13e466919237ca23d800e22a4895ffb2e48ca17f8c1360d381b528cca3242d5e8b00e8ad60e081fe89981367a283160c8875a0ec841e29e81b640b82dd7e1cc8600e8ad67458a8e25e94297dbc4420f04427321803a31f8c762b59d1640b8eee25e8425788c03a0e0a26684d9b9782281ad141de167889b961419e0d5a2d68a6b984e66b6568b13b96897c8d82613b9881770c1e20759a6d468c4122e6a1ad462dd2a6b39db65c69dc144bd12e4688e0a462563b1f89ecd56be1f2624416758e95ad057cef6395800705780060595f1757292e2578a0be53c5ef33658d563669eb97b8c05a03944ff69e84fe6785ebb)) (q (ReplayFast.packedGroup 6 0x8a8500f22190072df809615c8e75200c02a02a8abe4018cee15c80fe1fc88020138e59200d15e14a880248a8dd60c850071378abe3bac88a15c8bf1262c6da90a43bb620850e636418706183b9167c98a167458f0e0858d398c9f2370452f7ef9e0e14b9b1d146d8e260481c660943ab0ea9e11136dfd604c9b250f3ceea63b414f06183cd02ac0aa00a83e605343cf7ed83bb1f998dd053c0aa00a814e33b8ca610083fe15c80fe1369fc60049fca7849f760298b462e28bae3fc83ba0f386021818d824f39f59136c5720ff840233b84da2fa845200794b1136c0fe1b6a42a82e929213681862d844db1369fba13692bd0a1c51a40341871f687de63940ab00a814e13780aa06185727db41872e68bea33b8ca215c83f21b6950102ac14e00a84de2fa8cee329818615c857a10280fe89984525e487f2214802e0078b522e280aa401852648a86da2eb95023fc83ba83186020a1901e35588950a1cca21c88b920a188972f08121061c4de2fa8cee329857215e841a03fa2662fc84525b497921fc8852007803e0498b522e280aa401852648a86961a6904a19e8bae09b8ff20c59b720c98e62387836e0caa196059876e1668ca2225950221781862788a06446814a4b6459b2c08b1a12d8d428a6859a6474b5b4bc8b5a7f19db242d9e114bcd92e6b69b262119acd2d6d2f22d48b5a66e9d2a61981c601699912d6d0b67868b5a67850b72118b8a42d98113d8cf6271b52f37f49db62d69a712d4cb462d49db90b6c2da84452ef00096ea1449761146c51a6b6850e6b9451b149851a779500f6c69e0a1449e692e3dd3e74a85126b346d37f59e761489b251a9c6d2678414f053802a10083e60ff857215e8cf64bb8bf236086da1a98d4e2e346a784383168c58dd61a9900e0c952ef7bc8d82396a10e1308c8a37583154b6c4da69d52d72a08321390cc8a3758e41212c4da7f2884a69d52bf2139a751dbc76e5e052937ee9a6a11f9e6d490c4c2396458f3558d9636086da2e9858d053c02a15c814d14cddbe6b3853276a4f6366188467124b4b2d29fd614a9fa52d2cb4a14a9dbe2119a792d2ddaa2119a65235cb8642d48472e28b522eba15a3d8414f03f915e5b484de2fc8cf60138e5a15e814e0fc83f63608846214853248a869a1b688d62e389562dd8bc2354904a35048536ca992e1289acd211c1622c18b262fb904a214414f15e804e396816603f915e5b484de2fc8cf61fc880214a81622c18b262fb904a48a8dd60c5a102053840a612414f1fc97921378ca6106867a350a09a8a68e4e2d289362119a7663a9fba052814e5044847304884628c9a6a1289dad48addaa7ea920b1289a65200c6d220084a27f7852e6ca47f31fc9e19478d14a4d1513315783e1262c98a2118df258650b72d4a2520184eeb62081326094e7b62098ee1489825396d48e88c94be37f94c9332c9723324e437229c6d322ce423229e1e1439e7d390de6a7eb85167824c8b14a851e7794b8f23590662554a331cf876a1db49d71f08955214c3f2612484b2139fb9200ddbe14b9acd1fcd9e21289d291b4da7a14b992d137c4de515469f7f29db21289a6d182d9e20719ad9136e32e214884a69a44c31309e1e77985226b644c313684c21459b2d136de7e14b9ae50eadfce14b9b2109cc9ca3f341577b49e867b3410732293ee89e912d00ad13200a908a0418dea7b683aa686845e2fa9ed63318b4644b81562108abe13681ba8db827281384562e080062eb8ffa39644db7b58bea6868d565e984da1f48a3e2ee8d8e35f8ffe1018b7a392989e155a0127889aed136cabe8fe902228d8d4e35f89ae00d41577b58b46331815606e837a21588527b39ed282e86d21f48fb2627a04a016973677b437b58f95a5055ded63318d5605591821f48a3e2ee8d8e35f8ffe1018b7a392989e1fca012076809612d9aee28c9ed106cd63e56995aa38095a1055c1562589aad055e0ba2589ece0de9ed1041d13200a845e0418d06422869e44c802a1179a1a0418c867b69ed62d18d06329908a06c81ba750920a82e9aee7b3812a215807235181566278e5a0fb8ffa77b8b8a2eb41b344c802a1179a1a0418d563218c764229e2286f9aee2f0812a101860a13641071178bea6869eda7b58b463418ca642297a6041892e2508ca22c68b822e48bae3fd8f5606c88624088a3635393b2731904906cda1a7b59eda7b3922a42d989d041deda7b58b463418ca605988567b3a0ba1b488021f4a34e24d81b2627810677b805a6bb81be5cd4847262961506ccca67b587d22ee8ffe392a47e2e683ee0fa83e26279ebe360945e02781b22119bbd0dec37a212963d18ecb8e686460b06f989d165debe77b86067a844db00a9eda7b58b460ea913286f87d28f99ece2df8c462ae9f850eac3820e283a906acd3a18e405f7709aa100ad132017802a1368dea1178bea42281aa09ccad62af8bf2114888e4788da20078b7e412879d06ae2a2136908a117a2960e08dea2b58d56) (ReplayFast.packedGroup 6 0x106851a19ca0020a68f1255c93fa090967a2b89c91038cca600a852e3408416079845604481ba253820a07d95060389dee7589ede6bb98aa7b3411300a81e630c83b2115852e104864e10580d234088da3298bde0e2867219e81668019c561ff8b3e25e86a60db84fe3ee863607092f204d866604489365418e5a2d29e1e0f49d29044c416255a3820448a3e805463780086362a89c9113fda1a13f8e593eeddee75888467b541e714b84163408ca600a83b22f780fe3138b6e2da81e625381f6870977a2758166167a17a28c8f637b3848676b41e700a83b22f78c4e2da8b6e03f852e104864e10580d234088da329a1c25de9bfe3f4816685e876e2aa86360529a1a67885525c692ea079917518de0020a6957209e863672449d768699e25c6992d1a9cf6273e452f00a83b22f78cf212ca1de3138b6e0598e5a1a983aa213852d1ffcba61ff89d53ebc01664b4cc375891b66bb9ece01b837284aa095322c1de0709b212f5cbde31349cf5d197a212196cd1eec7ba2739ed277098e1273c1da077989d1eeda1a7709811163c9fe41243cb330919d0ecc02a3eb8b720f283b237a84064f743b33eb83ca0ec87ba4ea840616347bb3658a920218406407858e4f9a0aa41f43b33eb83ca0ec802a47c87ba07d8d011eee0060218b720e084061ee9c562f0901a82a47bb0218e750f2c3b200a8fae2dc83822738fba37a8dc63558d9689c8a822a48bd632283ca330912e4469a327a793fa8a887ba35f81fe3a78881322c02a3eb89ce2dc8dea355a2720ec91ea3ee841e19e86668a849cf01383b247c8d0232281fe2734c8b0ec8c8a47c841e19e866648a4c8b3228e5948ac3b2273c9ce39651f31e58e5947acc8a32f51b77b3884e7b4519f7b78cb67b543cb77b9e327b7989e7b58cb60f24cc33308cda7f5413369e99f604c992d017c05e6279a1a0769ed1457d02e4b58dd944ece1e62747c323292821f094013ebc3b211a49cf2738fad44ad58a23795b5446d02e70450c347a91ee38291f142dd6f22e943b342d83b28088d9637592d50ecc3b242dc04e49050932da8d81415ddb669c846e79d4ff341599853eec79632f4faf77b9e321459edd3dfd21e38092253b8dd9272c44f313c8ee1016c0660169a693badd626279ece387a1cd390d89e6bb9ece3519ed5387dece1f89ed5333df2262748c71108f69146c8c61464caf90a859d18ed81642483e1072c1ca18e477f758877e7b3495b25698652d6c7e29218e652d4cb5214399f60769e712d4dfa20769a65267c51267d495b0dc98dd231c8c669b81be6c848c707681ce64b484b6c8851279c47f302c8fb91e5d68a430459b0299ee1155d85266181da73d450728d8a3e40844c32a0899d035ca8203544af678986e0769e110ecce4239641a33ba84c102aca3e90a88c659b402b00a80aa06883b20f983f23338cae36084de2e684ae3559f6e363856e28fa29e2af80363a7a3f90ecc1a202a802a0ec83fe66c911a3608dea3558d8e27a8a36505864612a86067cd8cc67cc43b306880aa00a84de37a90b62fa83b215b80fe11484421fca44e1a5801e00f8f7e12a8606333911a083867a0f1c3c60c544ab6638fae55143b302a8dea35581a200a857e33383b2102867a1418d56256912a258a3568a7a3160c58d7e377836e2dd834663443b3363a29e2af8b5a00d437b2afa36d068c0aa00a81a20f984de0de856e37a9f6e013437b068802a0fc80aa0f984de360838637a912e2b58d563638a3e0dea04a0ec8abe1558b768fe43b328f8a3647585990dec02a02a81a20fc8d8237a8d563638a3e6cc8d963a78a822a4888e16641a306880aa00a8dea35583b20ff856e3608d8e8438a3628f8316408820e221884a0de43b302a8dea355912e068838200a857e12a83fe0ec824e3638d8228d9416811459b0dea29e21241a3137802a068859a2af856e2fc888a0838321166c1a202a84de42d802a3268dea2fa837a44e856e19e867203f8bf2832a2665e4954a1fc8da29138696007803e2d48b8a2eb904a09b8ff26dc83260c58e1e0839f162129c7e1e5859a24e8c9544ec0aa137802a0688dea15b80fe11087f291386965528f7e1819e453dfdf3668f84a276041a302a802a37a8d5615f81a22af80362d6867a1414b5b1068d828448d8e0208a3628f8122815a3f9068c0aa37a8d560de8f7e19e91b600a84de42d80aa3268dea355837a3df840a15f84560c59d3a44a8b5a04d82de55d81a144ae29e44ea3553dfc0aa1068d8e28da29e28f8f7e21250b702a8af932bd0b67f48cae7f5511b7df8cc67de50b732d8cc67f7500f8a08d4119be01619b4eeb3ba8e06383918d3bad1223809135248c9224a64ccf3339fca3319fc5333ccce3359fd1130d19e4618e0a44a40ab00a84c20f984c200a84de02a8abe3ba894215c83f22fc888e4fe8e9e36048030308e4d130c02a20084c212a80aa2af8bf2401888d130c02a20080aa2afa1ba4038cee1308e5a0ff858d130c4c23228dd6))) (q (q (ReplayFast.packedGroup 6 0x33a8ce602b805e3218c561ff81fa187887e1f68b6107ed34238294a103ac0e2001802a33a8ce6086810a101a2da038805e0018c7e0e0802a33990da2dc8eee2f4902e2cf84ba36087fe50586ad02bded26c89fc63069e11001c05e355802a0388bd200180ea8778cbe08081fa07083ba10280ae4f99092844932e4fe8c3d07ec02a8778bd215b81fa03f8c422dc8ff1080cbd208088ba4448c9625788722e593e628f840a20440eb001805e3558ad600a80e22f480ea0a181c214684021028d824248a5a30f845612c8cbe212a41a2e3860a3358abe211899d0a1cbd215b8c4a3108b02875864a278877103ac0e2017800600a80ea49d887632f857e12c82864bb88662b58dd22a541c34608f7e0cf99b503acbd215b9119001c05e355800603a8ce207091821ee9026101846a04d919d070c00603881c211a841689981f211584fd070c0ea338802a038805e32f8bd22dc8fe23108c3e0eb81c23258b1a093867210184aa08983662af8ade1c083aa7b28c7278243ab374a3128d141c335581a232381062098fb21ff933903ac0060178d5600a80e22f488ba325a07a21d9b9607f8321001c05e355802a0388bd200180ea3108b022dca1d611a89e22fca0d103ac456001802a32f879612e8ce218786d64bc84fa74a99e2439806e03a4007017802a0388bd200181c23108f362dc840e4248eba0ea8469070c00600a805e49d887221988762108d560388bd21158c3a32f879618784ba1a98c8a2578c9628f8e62156907e260877e2028cda46081c24bc4c8b0688c8e04146a725e8d9a41f8ddd001c02a0388bd24468006082a07e001820a115802a0388bd230f8b7213f44fb33684fa4bc461f7b59e1613e9b2513fcfae1a9400711581ba00a80e22f484161038fe230f8796210887232280061e58e523978efe13fa21201f44ff7859e761879b2512bdfc67859a7270398e67ed8e3a7f643bb12b84fe0ee509b426836d467e08a8c0518b4709ed1212c84a784511b3128c4224ca329330ccc268640f303c9c5a1399e6e6e989867a0507f2b59165057cc82057856921fcce231e887e4bc84fa78599e27a19e11409c412363a1120218a3e82a4b53511936913fcdd6155441f33884fe10743bb2d483b9267d9e25b3992e4fd899d3eedfc663887e27ec4faf73e8cda72c407f01f963a6274ce33eb8ce23359ed53ebded23369fc538bd88211b9865322d9e269c98120e99a69017c05e37a4c7313984f679a4ae36789a7262498110dcddb60dc9fb5202d9e213d9a6513fccc215a85fe3be90ba0dc9d2a76d80166b343d30f48c8a13f46d73ee9a19107da1a6788fae69c41576bb81567b540bb02e880902cde761189a7101fddee6869ed6164989d017c02a0388ce633a807e02c8c3230da0063968166017841e0e084ba71584062f08d8e35c859e28d8c7a28c9e0e1399e6d107c07e00a80e202c805e02b8c3605988c28018c321158ce633a8ca62f484ce8bd8136715841e042811a85a86d6541859e25f887e28c8a361ffa0165b98b3d21fda6a7839dae2119fb5107c0ae0598e5a801802a393887e2cf87fe01d8c7a817854670d9909017cc360598e5a3398cea2f480aa167841610784ba82e86720178c7a81782262b8834a1c84ae331c8ae206184ea79c40b301f802a0388cea89980b257c8469320d9e213999f502cc0e200a8bd202c8b723138e2e4fe4c7b46d9a192b8dfa2699884e7e749d76379fb61f99fb102cc02a0388cea105407f00a80e233a807e02c84ba47c40b300a807e0388cea2f48e5a1e58452007a2d901fc02a0388ce61d78cea3298412105867a39687960e2807e1158c3230d9c564bc816631e80b203e811a16795062d28a320e2875e2b8a28102cc9d602c4c7b0598e5a00a80e23398cea2f48ca22cf87fe1db80762d2876a1678a3e4004b4b7b384fa78349d729d8ada1d8c36e0c840b300a8c362e5838a339875e7158c321d889d62ae8cca8d180b22b8c44689a49d715689ea28f835e8d8836e0c54763320813e2c6816600a8ce633a869a1a5904a1db8076350855a28f859e8d8990a28c9b6a03c9fb247f9d7d01fc02a0388cea339875e39687961058bd203f87625d28c2e01f811a266c4520078bf20e28abe4fe8de24ce8c7a3a7899a4ec407f00a80e233a8e5a1e5876221080fe8708bd2114841219e8416329824a0799dee75887d228fa02601f8ca27b38782156476300a80e23398cea3298bd20598c4e2db8b6a2bf859e85e8a327b39e0e1d89fb50ecc3b2870489737b91351ffca3634e8d7d1d8db1e5c69fc11d7c75e1d89c790f4c3d264b4637007907914bcbde0e2902e38644ff6bb81c67b440e301380e1106c48646241c30708fb90f4da1a0749a6d0ecc9d65de40e337a802a0ec80e212e81132dc90260b140e300a83b20388c360448d02252894210584120eac67a0b181e700ba0d5044c57a00a8cf25ad83b287785360388c3630b8bde0e28e5a0b18f260ea802e007901a044840a2254113) (ReplayFast.packedGroup 6 0x3f802a33c80060fc8d8242483e60e18c4e3c98abe4068d8e0a689da27782020f59572196899a765420303f802a424806200183862cf8f12346865e81a9d95072c00603383f21b680f20188dea4f98d968088fee257851a07040f300a8bd20018b9a0338cea324864a0fc838642486da355a1da363882604188ce366887657b40cf033804e01881ca81740cf0728062001802a2f481c24308ca609280ce03f9f6e8468b723538c4e2108201033c1ca01881c20928d5600a8ce61d780062e68bd20e18c325068a8e1ff80f211a84221a586728f0903a35e80ce205842503cc02a01881c230d875e43080060e183ea12e8c4606180f245883de49192323829211092c02a339875e0018b9a2f4806202a859e0a1824a6279d027b5428716780060e1802a30d9c5650681661ff8a328d089d5080ccce03c8b5a45840f303c9ed507ee02237a41874248f262f040e328c859d02bc10a56840a32c58c4d018c06215b80fe15e80060fd83f20f981ba00a80ae32f80a206180e22518989061cbde4248c41038c84239e9d96767905632d8b5a038887221aa1b623487e657f8d8203b889a3a78b65038db1e1489e6d02bc06215e80060fc802a2f48b9a32580ae02840b338b9811028c06215b857a3128029027c22a28c406301880fe02780e200180b2340894e25283ea00aa11a2f780a22db8c4d028c02a00183ea03fa11a2f780a23138b6a0138166167a17a28c40a33d89a69018c09e00a8c320388d02253894a1248062259a342001802a0e19c5628d8d7e268a345018c0e2013809e32980e200180b20fa83fa115813200a84920e19c5619c867a0848d02253894a06e8166167806255c836628c876a1ffa282028941a09786ea2e883da0a987225f88cc904cdfbe76b9fb623598dd018c02a16780060e19c560fa84560fe8ca601b873e1da87fe018941a18a8ba22b68346332406301b80620288efa14c856a44e90ed042d12a24088e256040b304280fe038809e001802a02c83ee8468d022f7894a4248c4d02cc02a02780e204280fe32981ba086a0da253842282e8b722f58e4213c80b205581321d285662d38bba2eb87e22e198ed055c15669a410b038809e1248ca606e80060e1802a1158c323098c3604283ee0469506340820a6bf806e457815f30d816671593d21cf406f69a9dae7ed806e7b3410b027802a0388c361158ca606e821a253842282e84ba390810a1d281337e09a5210e9e55042cca606e846a086894e82e8e4215a8efa3bc8ffa39194d204c83ce04281562d387e2881a0126cb41577ef843a79b410b1369e75038c09e001802a33980e20fe8219028c0623be85626bb989e0288ee9018d0ba3d6895a0dc806276b80eb0198779038c0ea038844246840e300a80060278ce603840f36c984ee79d40eb00a809e33980062e68bd21248ca606e83868188d8242486da3ec80e23848d3a588859e10888265418c4e059845628c8cc269a9dae7ed9f721d2806f01b904d038c3ee086409f37a809e01340cb4249a31027cdea2b581ba001802a2f48b9a03883ea0fe8d5619e867212a8c9632f83e23ec801a00c809e03380ca3ce8cca312a2e230f93ca826845616a8b6a6da8eea03a9f1619a952d03accda1529fb676994e9038cb9a2f490928768c9602bc93220986da233407f76895c9017c9e2281a1d5001c07e01780e20018c8600a8cea04280f211a9bba00a80e20018cea03c846a01f805e02b82c62bc801e00f909a40783c502bc0e200a800633a80f211a8ce60f4838a042807e01790da31f8ca62f4845630c8c3650680ae40b90c218787fe1b592f201d84fa03a8b4903cc05e0e0800600a80e233990da2dc80f201f8bd240b810a33a8406409411323a891256d40f300a80e20018cea33983d203c410b001802a0388cea105802a0388006339807e01790da3218bd20e08b7240b9b96038800600a8ce633a87ba03cc07e03c90c2044879503cc4ba1e590c103ade86678407f01780e20018c8600a8cea03a807e105846a03e81f204d875a06d407f03a81ba00a807e046810a07c84068b680e200a80062dc8cea30d8d7212e84566bf805e0e09d1633990da2f4902e3299ad636087fe27a941619180f246281561658c7a54e4157320815e2139cf103cc02a038800633a9afe33980f251e947652140f37849f767cb9afe181946d01fc05e0e0800600a80e233990da2dc8a8e03a8c8633a82260d290e28b6802a038805e0018c8603a83822f48ce64368b7231f8a8e33a82260d290e2745845630d84ba2308382436802a2dc822640b81ba3298ad61ffa3b6849a0463e694160c284ae01f918a03c81863f395fa238960501fc07e1588efa3bc8ffa3b594d22ee8ae2206818662240eb06e8006017802a0388ce633a8ca62b58bd2086811a03a846a07e80fe2738da281a8abe5418c4e2da83b2106815507ec02a038800633a846a0e2805e33990da31f8ca62f4845630c8c36506902e541841e33085fe0018ca600a80e2)) (q (ReplayFast.packedGroup 6 0x1de949e466477f1dc91911dec77237c91251dcd13e1da8b322ce8b0e745804d1dad43a44b47631d180051d7dd5a75e85d26d941930d981911cfc0268a846d72ae86de40443b709ea0b5064c3b606446d356b8bb1155c5565318c8647845571b491ce4e9817615546d305b86cb4528c86499451b0998d6902bc51a02b46a75e3a24519ac66a64884a66b4466b127849a64d464b1739c45191c5e275e464335389b118eca7e0c8462b34e85a112cc78212c44cf133922e48c923e496461f05b94a5133c92613396122429631182d1ee4cd9249181cd8234a854917fcd6236341030409975165caaa6d3457f0b28a1115cd02e81c456f288899115addaa1729f25159c02681f456371085b67114557321938d152e41680c8a1d14ccbe202a441b406841a3f4452f23f817631aa00e3ef8f062bb88a62998505148c952089451b8fda401142ca3606a855e0a842931ed850a217418f24f977e2828292063450b28f969d141cd4a1c1a44513fcdee55444fb22591410a6ca3a0a644f306f8e3513bc57a63544db1f7923510ec9f210e442312584210bfc8de0bf44cf06e892112ec0be7f8444b36a844912cca3e59644af2a1981d124cd521ff41ab35481a910ec9da370442727f8eb5108d51e513441f51289a5106c67a58b413b27e8139103e11648143ef24aa08d0f7c90248443db23f9599079c49607943d72e68d010f4c94a34043cf6f49f022619f110f2ca1a88743c756795c50eecabe47690350ecc91e244957d0eac40a36342870a1896d0bfc76a2aa82fd0dcc6e203f42d328b82d10bfc7aa3dd42d32aa82521da82fe469429b0b48df50a1c6ca372424b09e9b4d080ca223e741fb1c886b107dcc063049381079c4a275941cb5af846e5cf415f4aa9151055c4063c5414f05b9ab104cc2ea666412753d87ee4b9410720f904903cdc1673685fa71040cf471921a46c91fa8d49225032d3721c2954d02cc97278b409f67199621729a45002d86a60e85ca002409b27b991101dc1d207797f101bc1da6494063603978a61f405b5ff981a11c980100ac20e2574007001805a0fd805a01d857203f80060fc802a33c8cea01b8062877898a026859e3fc8dd6808409b02c824a415407737a8d562b5806e0018062016802a0fc8d8e42489da89c884201d81fa3658dd62a09c66115856e070855621c9c4a73e98523149cf101dc02a001805a0fc90920188d8237a8d560e18bd22e69f1a2968c9615b81060708d9a1558dd6377406f00183e6016c02a001806203c805a0fe8d82030814e28d8a3e2798d2a18e83ee11a943230d807601b932e2baa08a059859e1db80b62879ece7dc9dae7018bbe1d285e23f0a0024baa39253b406f018800600a846a50c8456329838606e81f607c8d026bf88c601ba006057405b03c800601683ea19c809e02640b70388165026c0060188f6a34080c20f88b9e2e88b1e2c08ca60e1802a11a804e2008aea50ca1ee24b89361158166026a3422598cca0d089b9026c59e11a813604c8a3225c8a3619ba26a026409f00a800601880f201683ea19c8f6a34080c20f88b162c08ca6252894e07f8c4e115804e059809e08aa341027c59e0278131016c00601880c200a8422049814e141805a02d80ce032414f91e9131033c0b601684220018062030863a1998ee26bf9ef280040cb517800601880c218ea022396859e6218e1e63ca00203792e902dc05a1088062001802a7c68f6a1ee898a91e8202141814e3ee405b00a800601880f210881264248ca6030838606e805a34093aa252894e07f8d726bf80b603380ca3138a362c5a47a0f8412712e9431032d0920338c4e2c580ca1cf8165033d0924f7815d016c1ba108800601880c2360802a7c68f6a089a47a28d850650586420d2805a3788e9206d405b03c8ca6018800600a9f1a1088f6a91e85060338a362628b9a2f48d8242480c23138d422cc828632181b6049805a1d29f7a6949f7678d9f71016cbd27c68c4e1ee8456033856a3be8ef63fe8e56055805a0549a6e69c814e2ee415763998126389e3663740cf6279ed60339ecd03cc00600a80f20018062030815619c83e22c78b162c08f6a0fa802a37a8c4214b84cd055c422001806205580c2360863a37a81c20938d560f88d8e28d941619086663b841571088dea3558d8e141824e355802a424a272001838605583ca44b80c9055cbd24f640cf31e8b5902dc1567b3406300180ce0fd80ce00183ee11a802a001806203381ca0a69c9e02d83fa18e90920e18bde0618f266d481e636382c628d8e1a30d876e396859e059876a6c79fbe1429ecd0a6c02a0728ce600180ce0fb83fa46880b601886da18e846a110829e87e88ce29f8761072c02a00180ce03ccafa0fe83ee2f48b9a468844232440a32c080a1033c0f200180ce0fc802a42493de072420348c92123829239072c00603383f21b681ca00a8cf232b8e5a262857203f80f272783e614682022f78e7a1b4824b1f9a1b5080c0628008572) (ReplayFast.packedGroup 6 0x1158191235c4562354273115827131cc4564f546cf11586cd230c456230481b11588191d2c4561d24643115864131bdbda03f40a311580a102cc45602c415f115815d300c4563004c5f115933113bc45613b4c53115960d112c44a03f4c4f72680fd2aacaaa03f4c4b1159c650b1c4560b149cb11589c9310c4565404c3f115959530ec4564344c371158c5d0bec4560be4a3328c80fd30cc4564fa4c2b1159431265c456265439f115839d296c4562964c27115a121306e07e03f4c0786380fd2fcc4562fc4be38e980fd2f5c4568424bbb1158f3500dc03603f4baf8d180fd2e8c45681a4b9f115a2d92e3c4568be4b678ae80fd2d8c4568994b4b115a0c92cfc4568434b3b1158cb1058c45605843c311583c12cdcc2a03f4b33115a0090ebc3ae03f4b2f1158e7512fc4be03f4b2330980fd2c7c4563124b0f1158c4d114c456114493330e80fd1d6cc3203f46e31158f31111c44603f409b59d95d61dc86be02680fe1b88005055c6ba372409b11595d652ea31a59d86c21dc8b22026964e055939a37e844218f9549055c75a2c8409b1dc95d659d86c20018b1237ea44e4e686e60268aba0c4830e5988d2e3058f4e4c5409b575877237e8442552865211596761b080063688d9691386823558ad20268c02312a31a24c8a5e8aa8b0e08681563ed4b0f575877237e8442552865259d86c2001a44e1a08b12115809a3008c4a52e8b0e7999b123b185120f99e052c3c40a19e82162c3931524cd7b65b580025f7846e0ff9755026c8161dc8b2257596761b084568c694ba5528dea368875a4e68b1e2af837a24c91da4fa80991d6cdea0d987592c8d25a37a877257596761b084568c694ba110954a0a18b124e642871ba82852c4d57637a4b0f52e8b0e552827a461939a2c4966259d8dea1afa2023688d9628d80060c186e21b5a31a3238b1f18f964d2c4e16259d4b0f1108df9205c44237a41e740581e62054af37c29bca17e9d6d2bac4f65c7474f172880a128874d064c3c233e403b00e81911b5c03a1b5457300e8571142c03a142418700e81851f0c03a1f0466f00e866d2b8c03a8644acf00ea015183c03a1834aab00e9c550a8c03a0a84a8f00ea3c1299c03a5e54a6300e8f25109c03a1094a3b00e8a8d28cc03a5064a0700ea169140c03a14049ef00e8e11279c03a38849e300e8c9d275c03a3e649bf00ea3d51cac03a1ca49b300ea269269c03a4fb425b00e82591b7c03a1b749a300e902d267c03a3bb499b00ea0411dfc03a2cf405300e80511a7c69e1df849e12999c502fc03a28089f602fa06601449671b88d89257e3ba56295b623c95d50d0c03a284a0160d08141158c95e2988561257db466d285b26ce495b2da87b1254cad637a49478fc9042487492324896b1249d7aa5f096f5147d99e65e851e6624923118974123ad76e46e915216c85b623148d72af80a1234c03a2c980426bda26a22548cf5ae973a1219769231db62118993d230c03a8e68c422cb8bd268c477f773849a6a241f707d877d229c8a64ff8412261940d229c46611f9155108c8a622e85b61089ba122ed46667b48a74ac846611f85b668445931f88591226cf1621f85b621348972c9900d212c84a2259f1e1749f99225c84a17a85b67da487f7ad9a4e1189e5121ac4f6164485f16d9a4d213d2b26ec484b70c9bee16e9bf9206ca3626f481777190161219eed202d7727ad84866934803852a1d11ffc7fe6d847b71ed9d551ffdb8611f993d1edddda11f99d11e5c30641b477f4e98c0a4e1474f1229a111d2c41e0e744d77778496675441378e99fd103ddf67c083a67c34387103a12e75e410700e8cfe31ba269010c38e0e2877e13580424219b3e13e4043135841241a877e43a80420e2838206884fa3558e1a1ed83061b880fe4538cea34d404309d91360e18aae44781a213e8b2e010810626e43870e1838e193865643fa2f291e41072b58da2009a14e04144130688412135877e52784f9104c1a219e84d629191361df8b362c484121c982663508dee3619141104c4d6445867a3c28b2e01083862c8838e104901e15e914280a90c68c092163288c6a54a44130e0838619e8411159c56603f44d7068877e1e58e0a2cd8b2e2c88b1213580fe14e90dd135c7961d1874a1ce877e37f8e0a2cd8b2e2c88b1246a84d6418854643744d714d838a0e083861358c3645a874e1058d020468c563219c851d3cb362cb8b222c4894e24f915a45e8a264be874e43747971df8e0a2cd8b2e2c88b1243787961df8e0a43e8dfe38287fe46a844244247ff37f8e0a19491aa1ed8da21ad81a2427a14e30791791e5c77e37f8e0a1e547bb3828acd1e5c38a0e39b3e46a477f0e2838e465912243d877e6cf90951dfcda20e2838e1ac90d689586e203f853a1c591021e5877e068a14e30791711edcda289547971af918d1dfc652440865e359907510cc38a0e0a2f610c47731dc95211decb02860477390f94f11dae33e03f403b1dc876a00e877e)))) (q (q (q (ReplayFast.packedGroup 6 0x8886fe37c876e4c6828a30542870128dfe3828e0e0a182a6552804a08c95724b2a386368a14e6db9472557a4063a042a70128dfe382828608c84424c9865e43c828b34a9bfd0a1d56611096710a0c04a08c92c65588276858956d088c2324c7966a09da16259f40b38298b6e2c340832ae8221012c3720128d564068081012c08208c865201286ee0ca836a180872219e9ce1020c6b608c86520208dfe01286ee180828228a80b23828e0e2608a9e3859b6e094942629a8e823a18e8a34aa0763c18bbe3d0a3aa2638dca05a853614e82865a08ece19680b50a1cda23658c5641ca14e3ae94aa22794990a0c08208c86521ad82823688e0a3838d9624a8c864a79d5e4c242830208dfe6fc40b3020823219480421ad8dfe3828e0e02c82825a08da2355932a365867e32a9d5e25d95e62698d3a349428328d89720208e0a37f804a1bb86020ca80422ae864208882865978ad21ca8722532925614e82820c182a63af42871ad8aba08882321949d5e396422328d80422b58da2365a43231f86dd02cc0823838e0a08c86521ad876e3688d9652d9d5e201404b0ca808208c80b21bb81563cfa0768ea804a3688e0e3658e0a155404b0208dfe47d822202086ee08c80b20558f3e3d18e7e1ad83322958dfe0128dce0a2828637e428b382965d0a1ca42167422302086ee08c80b20558f3e81da3aa3d18e7e3d08e8a1ad83322958dfe0889c960a182f24a8422302086ee08c80b20558f3e81da3aa3d18e7e3d08e8a1ad8332295832a0888e0e0a1828a24a82f328aa0c207390b10a2cda28538e0a478422336880821bb823202c81563cfa0768ea82223828ca61b28d95088c33e02040b30208e0a8df40830888da202080b21bb82321ad8e06026a14e0a2a0763cf9d76372428b8ea861e182422302080b208c86b637c92621548286530408302082f20a280b208c865209f86ee180832a01086b61c882222ab8df2530853a18f966a0a0965625c8aba28d86420c18ad21ca925640482a71d28ec90a0c57a72d422337c931d020c2f20a28ad6368804e8538c7e02080b21bb8232010830e0c1815e08882a608c86b64a582824c1422308c86b652b8282591415f28d86de404408302c82f2368932a1a0a14e013828a08c86ee180832a0208a36088815e14e94ae4a582a734b8c15088ca360c695ee826a10606d82f62f9415f0bc8da2853832a05790e215ea389057c3120ca860208c86520a282f20138da24ca8682020867e15e8232010815e35e8a8e0888b7234442235db838617485ce6d9408331f8c76368a14e3558ad690c80821fe831a1d28a7a0888bd63224223006802243882a6284a11e1f3408301083121b7a09a84181b613b826e088808233b821113bddfa0bdc57a8dc42f30bc80b10a2d01e0a242f338180990a2c0b208c86521bb86020ca828a34b836a19e8f4e1c897da5f59a560c49f8a4958b3e796846e766428b501876d0a0c53a18f40b302c82f2913967d02cc2f60bc967e2b5868213b82825998aba28d864202c8d350a0c4ee0bc82f652f853a1ad82320a1925e59f8da22b586521bb82824c69b6e4f881550a0d4be010a45a3d3867a27d828a0a082620c4a08220d825a02f965220b81822c78c026c444ef0bc967e52f853a1ad823236886528538c1e59442f70bc94be14e86b608c8286497967e36886ee0c1836a18f81564c696523d08e8a6db96660108a364048d3e34e89a636542f352f8d4a08c865209f86ee1ad853a0bd83323cf8a6e81d8f1a2bb9f2a8ea42ab0c182f108cc4ee08ca4624ab423313b94ee1aa8c660dc82aa13b823231e94d653b8ce24d586b6368a14e5189d5e544423313b844208c43a30e88a928534cff3218d6d338d5763194ccf71a94ed32dc57608942ff31882fe3e18db25254c6713b82311aadc6a1dc460f110945a25b94cd13bcc661aa860e13b91fa53d94fa3808da29138772365a14e1b98c5605c94e5319c60e53d957653e44ef18394f653e860e0dc8da232d95761aaa14e110804e539945a5338c56060933631988ee5378a3e433a03e13b4cc35c4888d32dc60e90b465b009a371183ce0a32d946a4ad860e1aa86b60dc853a5e18e0e1108da21dc94da853865a307951532dd01e5e14cb33829469183d5765e1426b09a897226c860e0318acd26dc26a26d46ab4d486aa4d642572d1825532bd02a64c81be689439b2dc8399327d1764b74c937bb9df61439e4131ccb7231c49e74ff9f1211f9a35229de2a21f847e68443cf22983cd20eca62332418b2fa8ca1041cb4e504403b010803a2ae81420d98cfe2628ada0c6810627a818a01089b204f883a2ae83722798642322c57a3ed49e78e88b0d062c68641241430d98cfe0108ada1fe89e626c818a20b81421a49049279c94a15e8d060d987fa01089e6252857a08980828419c5e2e782c6453423308c9525320dd4a671846275b4c7b4cf94ed262c366063492b02693224b84457047901a2628d8224a8e3103fe30e03f4193) (ReplayFast.packedGroup 6 0x8ac36608a451b1018c3d112cb2211244f32ae8519139cbba0dc439f0e783710e3c38e347877d0eecc9a0ee44e31f08ae1103cbf690342af26686621df41e363d987214a990d074c78221d93b901dc1ba01d91e1053c402401880d01dd14a5b6406f22890222f8401301b801201d81d260841070eb84e103bc546053406f078806d015c82630b89bd006cb3e2de8bd65c4808610395d2015a2be9128d1a00682ae041983e5a180ed0abdbd232b86ce329884217541072cf840e8af94169128b26041864e2f5801e08c82ae2ee845222642af006a2be9128b26505840e041864e5c482322cf8ca60ab88421b384e62269c2270b81d60588d466a942af329801a10397122cf82ae7088b5a70b42af329801a8afa44a34680562de95d25c48b3e0ab8b5a5c080ed0abc01a8afa44a34680562de95d22cf970603b401b8afa44a2c9941610381062f5801e08c85b60068bba114887d006cb3e5c4840e8af9416912823204185b613c85ba0ab8ca600686ce1399f627d381d6211401b2f58086041864e3298b3e5c4840e8af9416912823216d84f216e8d1a2c980560078b7a21088d211888a62d28162164801a57b85fd16edeb67aa8cae1b38ca62108b5a7ac44f38af80562de95d21038bd6021941691298c65a58d1a03bc01a2a540570418bd60218056007971208c8b3e2de8a7e1bc899616e8cae1b3884221986d216d80ee806989663098ba6028cba11898ca2d2987903bc5b62108ca60ab80ee7ac8b5a7aa40ef3298842234846207588a630a80ee7d29f566c187de13c40ef2d680ee1f99f45234da4a2d69a41229de4e2d69e491b4cbd60218b3e5c485ba32b8a7e26586ce2198842329801e3408b4a17586d21ef8b5a217dbaa118995d1efd82e11897f51b4dbae1189965175dbce60c8b5a6f1407701d902a00445bb29f8b7a2cf97121bc840e041864e08c8bf222645937d898c67d39eb67d985d66c24573552865624a44e72179969103c42e1034423554804a4d7440f2fe810608c8b3e2de84222cf8d1e5c4840d10bcbd600797122cf8b7a2258451041cbd600797122cf8b7a225845204144131ce876e09492e9041cb3e5c4840e3478105103e28291240e76248ede3d98eda3928b8a0298b4e1f883a62ec87be039437f77d9f0e103814a164422f5a4968e2a541475eb97b22a5410715c83ea2348bd602180565c4810616e88a678e814611f84d62d5885678f98762e28e6633187e22ea4147234971216e9e3a1d4837e15c83ea2f5808601582322cf884e79098ae77d9f0e08b812e1f880a62e28b4e31e8e2a0518586624842e39c410704184961188c66075988d041c4123348105104da0a6069a866799a8e13987e22d38b8a33686d1041c466135841268198025c78c3a04145732348f165c48b3e2de838232a8682225857132ac8d22f5801e3c58dea2d28cf9322cd0612b8cf9234ccaa322801b5c48bd6007801a2de88d132ad44a32a830e2658d1a1b391da2c98b1a2cf971232b8bd6021801e0068ce23408ca255d836e06da0d9338c17e2528ada0db407740a807532ad7122f5801e0068b7a2348ca932bcb1e31791466bd48d32af88d22c34cab2cf8319322c99634590192bac466135841267e9a062ba9801319c46278e9e9677a8c666234c7b2f580865c485ba62b9f0277d9f0e029a0c62d387e20514c67336810516ecbd602198062cf994a015801e5c49a221d4823268b8b563198b263428d1e684837e16d822e68583ea68a99da16e80a62e2845267a8bca10a8fe5319c9962aea44916ec4065c498065c79a2116bc5ae50f830631985ba31985ae50f83067184c6716b943e0c185e616c9cd916ec5ba7104c031a4a0812f9e0763ef8eaa3e392fa27190452e4ce024dc4aaf5c5972a16c972529ec42633e4a6f2de85fd211c7e203b403f2119ee900cc03e00c81b60d9a249211da1e759884677c4a4372085ce72949a375a9d7266b9e866b2475f2119bcd13fd54e13f9545074c1d20719805078c1ce32b406f64c81e201b461f1d7861e6ed85ce6f5461f1729775182c61e182498f188867e0d540f303ca2766d640c3030a151241c9da5128d7d227c906562464b73b864a733487737889b11f3ca9e4b9959224686ff8308f2a0ed417f21d817d1bccd1e83e46cb2688e191aac99a1ac465b75b86537ab85ca6f2463f07f836d187c61e77285d2761461f17e85ca7d0460b6f89b761739c1d155c5567749d8a1749b7d155c5567d785ca70a455717385fa6f94553724921d0f7dbde24483dd14ec53a4878916026453b244890e48842cf0b3836d13bc97228d89b62b344b32e484b228f9271134c09a8b195a50cfc95e0ccc04a134432b4e2804a56d42f34df804a56842a7472804a487428b01286f10a1dd4e6eb85ca793428374b9b5e1749d2507dddd601281f5088de627e5847e69740835c5972212196a9012c08260582220129571088d01e020c2220128282110808212a428301295722ad822308c82860a08442)) (q (ReplayFast.packedGroup 6 0x1d2415f10784e5042c10a37a8da23658c32131410b2c4815e042830e37a8da2162820e8db888a20a8bf20198d960cf84b2325415f5c484020c383060428886083836e8fe83fe90240672bd82e61288065042c1b216281ba04282f20a9410b2c781f60c38306010820e081836a0cc881637a84aa5f48da2365932a7c586820578a361908b963238af690a81090bcc90e2c781f6083836a38083322058dea0498da24ca9f921a083fe2bd42a70a9836a37a809a0c3830636884424ca86820bc971289f833232742f32c782f207d830608c832a0db82a605299ce65a85e219e8ec50cacb1e1a982f207d830e0c18042083836a2bd88e60ca833220584a63278da23658c8e05745431f888ad0c7de9a75497127a38b5e1669e7a15085de0c7459b7a6859a6ec830651445435c485427a3459b5c49e8e2d785ea7998543101988e01c83ea0ff9e9677a9e421f88b8a039859a1508bb121fc47265147cb68384726a442e76719a8a11c9a0103ac7e22d382e603a41ff07f86651d4ca8a574944a8fb472f1a48b6205f8d011b6c43e2da86a919ac2124ed8637800804a21f45878c2888e8fe882e8ce41cb00081ca11684625ab45830c380f1129cca637a449f291867a157447b09e8f5d11dc04234e8d3e20e87ca1df41cf1b69a25033d20e07388961958476033a002355905a0708e1a25d8492745447755da00110ac55e1df41cf407a001071c1ce071981a12797fd108c72e00140cb03295e90c7c4220c79e6612999f10c7c4760c7442318d9e550ecc66a0ec84a612799bd0ecd20a76a42ab28382aa30343770eca261095c4223c09545088db8a247a3fd04cc1ea04c40a75d99969019dd4a11f99c5018cec60888f16019840201840671618f163b18066029847e0f99de1029c3e6677406716188ce01987522d183762e280a65c788ca8bb825667c847a2f2850e10a9a52695823219f858268e425716188ce1f8859a3318255233cf163b188ce11f84a6797884679548cf3c58ec669699f2211847a18d48cb3b78f663b48f561f88e663028255161cf163b19e6669884022328061160c5821618fe5232c4767df88467e38b4e1f883e678188af2e28bb6166c7e23fd8ffe3d58e4a399814a16648ab6658d411bbc3fe363449b1bb89ce123849a5cf48a701d86be48548a307c92b921fc87e474489b21f9269225d1be3c391b121fc87e37f93c521fcdc680048772fa8cf9219c97225f9ce9214cb7a57448475c484bd208d6a25b785d25b147e75c297ee17497c91f1d7ea5bf85d25f146ef1bb89cd1f0c306453474b233892211b845a5b046ef5af84825ab46db7b4849a75b464b6689972173998116bc5ae192435b2b692562d2830e0d646c30968a46040466b7719a821269fa901dc07645291cd18ddf7e11f9a51183cbf20ad8cc10e8c6c603b431f11e9a610b0c66a21442b718d82c503bc6c203b823253b87e64a98a2a18393521d28d562118fc63a283a253780de1bb94e6321a14e33f8de62a094ce09e82c20ad864e09086da0c7834a4c346ef03b87e64a986c20e894de03794ee247874a2118fd639b8fbe3c194f62a987c205d87ae65f92523fa876614f94e22078abe717888d0e8c74a2118fbe3c180ee18393521f992a653b87c21b083a253988fe05d86ee274827a22a94ce3158d6d1bbc0ee1d294ee53d82320018dba1f086c20e894e605d88fe3558bc21938a3e2118fc63a28fc23de8fbe3c18aa61f992a628a82c20ae80d209093fa53888221bb9cde1d987c5181c64e181460f03b94ee90980ee1b088463efa076183484703b94ee53d8aa61f992a61b08dce83094de23f83a253947e7407874b03b89691b0c0ee53d874a4d486c208c928a54c94ee53887e653e474b03b88461d294e1211c0ee53b82321cf474b03b94f603b94ee53e88461b046ef238a09d1b0c0ee47e432f28fa0e903bc32e03b440f2d88cf903bc0ee917432f5e180ef1d2952608c8742110901e1d2804203b84e254494d64ab8d5608c95764d586ee3868c5631d8c7e1b0a40e0cb8ea63aa950a3a28f8e2af894a8d68326207824222b89c650b432f03b874a01084e254495761b094d64d586ee4ab832e1038a3e53f432f2ac874a01080ee13895122088d5655d8e1a31594d64d586ee4ab827a90c8d2a219840e90394fe3aa8f8e0cb48671d2804213895124ab82321b0836608a951a8f283151b0c74a1b0935503bc74a03b92011b0c1821f040ef1f095761d28546368a14e06b9356535836e54480ee30786c2590474b55d8749211d5321f9c7c201092a635584e2539882223887e655d93511f9c2760608da280747c35188cb2516474b382935a1d2949e545405f8538a923218cf601788c9138e14e2a48c8624f9ce633d805f01784e11d2c2321d2873e543474b0cd94691bdc94e340433720888e21bd81822f9833a0cd89d290747431d080051bccd5a42d46d32c18895198d64231b42932b48291115c67a11545bb23790bd164c74a0dc43b728883b5) (ReplayFast.packedGroup 6 0x125975a2f7839e0838682329831a01e974e0db873a06e894a5d48d022d8a1fa5b880165cc40e72a78a1a1bf406b01081aa28d8429000cd820008672039400372e806a0dc82b671383721a083560d7840e000406b01e868a1a483720ad806a00097120dba3760c3830685e823272e928e0df893e04f88be57b89fe35f406b1a083721469712913868a08c9cba19a81361148b062cc8b2e1fe806a8ac90e207d893e85f40e71a0a44e12783721a28692429807a010823209c843a39681022d2835a2fa8a621df8d7e4e8a06e8418abe235860a0b981661ba8c1203941031a083721a2869242984b236082722fc843a913849e08c81921138bde33e83f204089fe0be8c0216041031a0a44e39683722fc868a08c8d7e4e889de28f8c02314860a040879202d861214a9f51064cd820108a621df845235f86f281b83f2235819109cc2722c18b021a0a44e127837201e86921a282322fc8e5a114802e04d83e20f0a10616393a10f0c60a0408612149852a6c342732d08b062c0969a1a084b20dca44e09c8cee3108ca109cc6820dc8b620f084b2329a44e127807a1a2823209c9286182861e040876e1ce86124ba82526fa862e6a742731a0830609c9c4e0d5427336086820c1a44e12783721a284d608c82724d284863d444d72ce83fa19a44c727e8465127d57213f44672e586dd0b6c90a2408551027c09e1198e0e33342ab7c595490a8c6c61ae95e10a0c6ba1b195cd098c87611742570ff8a6e72e40a30288b0e2678c76376413b1b9a071047ca4270e410f04e8351040c28204085fa1729e01040db9e1739b91039d5ea1c2937101ecfd219e84c609883721468102043811e045867a2918726127807a0bb83aa6058d5618d8d5635489f20c380420a8925645b9af63b2876e1678e5a0a28b52095891e1c1a2d64dd407b406810219e8d520dc851a010810e047849e08c82a26bd807a03942a30a8903d098c9fe406410319e8a460aa810209982da354849e19e82629128fd1098cd5e86b410319e8306099831229184d610083aa27c89fe17f90920408a961a48965040c26609884d6047867a36090320c480420c186c229183aa17f909242b8b06355811604088362559ffa33d8de9135c67a131ca460aac2aa40644b39138de9129d5be56a95da4179591122cb76350447f0b5a111119d4f638094ed0f3c3ce17a85e66d943cf1919bd50cacd3a4a1421f084a38208741f307c83290e9c48611699450e6c9f6280925504cc57a0db823202986921a28bf215885ae2ab904a3a6a10611441270db8131012c23204987ee012927d029c36e34d406b01a80a50e4c306826a10651041db19281da6139842173985d044c11256840b338980b10cfc1a655341476529bd22159bc504bce9608c833e051812e5d9433f3a5839211f84660cf43934ff85d222e437f1f988221f1849621589263f3433f6849a3617499490c7c90e227422f08b831e74d85d21ff431f0e49d36173822d0b9c2e60c79f6a1729c310c7c5fa1739bed0b9ddda6e185d27634273192823108bc7b61f2846e1289e99077e30614840e703991b9075cabe223409f03b8771019c06619681d638fa44e1a0809e1218c81019c5560758e3e013a44e296868201941d70759be617b9d89075c5c216f9b7d069ca9e28686fe4b940e703986323d2977212585b687440e7121848a69885b2202407b1a28fb5000d712042801a00082320c1830e270807a1a28692039882237a8ad62e840e704280020c1801a0c39712270807a1a480e6125801a5c489c218381f609c8ada2498ba1039c10a0008306006830e5c489c201e868a1a08232212840601ac14621283ea075806a06999167fd9e267fb80e67f941d770b9c22706983e6e687e20758869069c06a1749f4e7d89dfe7cf98c6039c4f603941477c49bd21749eb501ed712006839208c807a279814678e81a6213831e5d785ea19f9ec610183ea62b8c920df41a7006807a279823211f9ba217a8f160fa84d610198765c49e3a2d7854278f4147006807a27997120f3823268b99ea6529a2227285d217a9a123c5867e10183ea6879806676850e0e99a2901ed712006823204b81464ac84665d99a866a4867e01e85ea6a08f1613a840660683ea67980e66a34147006812e5c4823268293fe65185d217a99ee3c5867e10183ea2ba412f08c84621258599000c10a08c812e0c1830e3f8839a31c8b9e006971236a8bda0088086069895282988221f1800211881465ef822e2498b8603a41a7317881616a412f2c7884204282320c1830e08389520b983860728c4a2d08b6e8b982f21a3817e4768de20778af20ca99ae75c9d3275a89a204b87da87984da06e98622c481a50cac5fa42041df0c1823207781f3121845a17e9945077c30680e810a32081de67099ca1f68776337a485077c4620779b627539d462618cde7a187da4869ac658281f220342f30e1861e5db85ce17488c50b9cdea0a9c682913420f2c787522da84e63128bde))) (q (q (ReplayFast.packedGroup 6 0x396807a07d830e14d8ada00e80421ad8cf2296a0a616480b24ee80561a1859e28b80de078822224788f63ab9655029c06a2b6806600e80160008042029843e0728dea0c3820e82992868a0832a8b985921df88720f58415029c06600080a501ac06600e80160008dea01e836e0c3837215e843e1d281ca829841601a820e029d10e0e9908101ac0424a1a2e60ca85920f48b9a1df40670c1810a019810e01a40670058dea042837200e810200082321a1868e36980a6127806633c8cea0fc857a39680c21478f5216782ea11b819a2bf8d420474067019837101ac10a0dc8102000806a1ac815e05086ce19c9ffd057c23a04089de19ca0f6748406b005806a04086721c8414304283720c480b22a5a0a60058dea01a803a0408042476817e30b882e2038a6216780c208582de06d40c3005807a07d837201a803a000863603797fa610846e611406b0428bfa09080162b683060c4806a01e868637a810e8298a9603089ea28d8a3e1dba106167815e47681420e4415f2078dea059883e343818e0b640c31c4810e1a1867e05780c20d4410f27c8905030c1020058dea01e81f62b6837200e804208c80b2030841633c857a203810e817859e28480de3568d76354a17a0768a6602d98fd057c01637a807a07d86862b6837200e804227d8a0a283834e7138a9602c859220b89e220482f605f84ee167a05e1db80de06a985501acec227a8a0e0428306040a1d62b6831227da0a60dc80160008dea2c39c4e26386b2369806a453410b000843e005810a5908de9042c30607e4067000914d00ec10200e80020c18372102914d00ec1021028066000843e0dc874a164800210f83721d280662da944a0058abe00e8dea107868602c91da05fa0fa3408b1a328403b000843e0dc9436019944a0408d7a35d874a1fc8b6a010841e00e838e1b6403b0058dea2af8066040807a03480422c68d4283e872a4ee87666d4859e00e86720a28b5257080ca2a987ad019c102019800208c837210281f244380164a1820d019c00201983860dc40a719c8101019c40a040401700080a60dc87c200080a60058fb60dc4017040a44e0dc8da236580a6355807a2b5800208c844255d867e241810a0578592329a2fe2af8e26019976e0c6836e228821a0fe801626885ca4204017000823208b801611884866b1422f000823208b828609c8396172848618b994109cd9aa7a19d4508bc45a11899a66709b16672410b0dca44e19f80a600082f208c40a704296420428da23658cea01e800255d857a029410b913800208c83723688d96162810a09c8c3219f822d09cc37216283063688d960008c3234d410b0dc8ad6057810a07e41936ec846e65a41630ee8d95054c9162448099040c1020dc41330008fb5040c102000823210f91521d2816223a815204c416300081021f041330e183ce07c85ea2314103064800208c8ec601e810209a957604c804b01284aa15c83323808656058426b08c81f6195849d040c19201e8002205844291fa47a04c857a81781f616789ea28d871204080de3b0820e0fd983e1ff847260b41fb0008d35064c19237a90922304193010857a33c8cea3608b6a423899a06497e6817807a07d944a0108232164841e0548abe476850a061876e16780de06a86268d89bf506ac232037822223d891e197a35e59441932da93dd058c07a4b7406b010837229686ca33c83060009af628d8a6209789ae01a8de262f867209aa05a07e41531078b6a01a87b1000c0020dc4103357889101cc0721e8941e05440836e3875e6d94017648991a1729929000c016020a1de1a08bde1a480022da839e51284e62af8cf20e68ba22fc82c60d789de27f89fa220801e01e8d8e102857a90a836e3a789ba1e74083000842e2fc86921a0932a01e80824128e9a058845284186922fc904a1a0868a0058232396820e0409c1a18c9aa614983f26e6410339686921a0868a00581025bb8ba20c39b39040c232128995a646994e14985b265083f265440831a086921a280164ca8232020975a5f385ca5c383065cb408337a8ada01e80825c5857a0db408337a8ada128857a0db96a9005c002040944a00583060c4801a0209255040c0020068796005c2a600081922da8bde0e78abe1a4944a0058e2683e817e13981021a2823234e820e06a84866f186526f3872e7a19a9906ac0020648b6a2f7839e2af86925128016389a0fa34e820e0058192000944a1a48bde0e7817e0069b7e3899b7a13981026e0872e7a19a95064c0161a2800200682320648c3606a820f08c807a1db825207dd2ea079d57a6fc41ab1a481f5040c002006810266b801606a8682079873a1a4993e08c807a4ba82521db81f72fc904906ad93e5ab82322f7839e1a08692389807a451841266f41031a28002006823204081931d38801040c0160008bde0e7944a1a48abe2e84017000801a08c80165a996b2172868a5b2401708c801612196fa172868a5e64017000801a2b48ada29d9742) (ReplayFast.packedGroup 6 0x72990604041eb37a81ca6418d561bb810e10e8dea07284b22b581a207c89a61248dea072990635586ee06c8c4607e9fea7c1814a01f900207a41fb06c81fa7be885668941fb0528cd201f41f350aa04e2ae855907ad47e380917d072cdea06c844212a809e28d8a3e2918a1600281ca71f86be07882524ef8e862ef8ac65858e0e47941e34c89319072ca3628f8a4628581ca01f4117070836e05b854e7469cc27449abd03dd01e37a407f37a8d5606c84b201f8afa37484421c68cbe552936e09f81e101fcdea3558e1a06c8dea12c8dd203d853a01f40f737a84b2374809a06c807e2408fb2563407f365948a00295e236e81b20268aa212c86e62b584421c681ea552936e07c81c203d892a8308fbe3f0a0763de98fa8e78a6a05a885a049893a412807d03dc1b2365948a110954a12c871a4db81f207081ea068800a291867a0458f4e36180f683d809e0a8825a313813601841f30268d922898a2a563845624a41eb110954a5228c8e4db809a0688ad607a81c20dba2d629195ca09986d507ac00a06884425528c8e5788dba36d8d562b5836a7c5897228d8aba29799061b79ff1078d5ba134a0e5077c54a17d9105076ca2a4dc827623e41cf12c824a1c584a9071c92a38093224b940ff0af856d02bc1c63558d7e2918a164e88eba12c809e02b861a1a584aa027800a07382aa0a8809a24a9c7e00b80fe2a7922e1bf41cf00281ca1ae9c7e3818e0e00b80fe497931a58591de58d41cb0f181ca380a0be4b741cb1f395d9071c3fe355806635f8a464e8a4423ae800a00b81c625884ce0279cd61719d1d071c07a2a08d9610181dd000c00209841ab0008421069c00212641930008741041c002041418f00082e101bc00201b417b000928903fc00203f415f00090a1055c0024fe414f0008be1052c0021d84143000869d04cc0021cf412f0008229049c00218e411f00084f1043c002117410b0009d39040c00242240f3000a315038c0025d240cb000979d030c00205e40b3000846902bc00273440a700084dd01ec0020c8406b0008325019c0020c5406300086ad017c82e2a5405b000805a15a9c01016c05a6dd85c2761405b17ba13100bc0028a8401f000805a86940070008b3e11a8bde2da8b0e2af8bba001849a5d284322fca2a21b88c262e8802e0078a3a3468e5a298847e07d80ee6bd86c61ae89ae1caa23a220894a33989428008122167853e03798b1016c002073848212399c5012dd6e16f9ead00ee0be54d401b57692262479591005c0ee0008d8200184de2fc838a005869e1ae801a0178cf63558eba2d293a2007933a02b401b00080061ae80161a7908a1378cf62d882c210281c6800401700088da137908a5b48d8233b8bf201380ee00186ba1b18e5a57a95da19e9bfe127870606983b21db869a412400b00180030008dea0dc803a000800a0dc8b722304003016800a01283722e78086005801a5c48b8e329800201e881a5a681f60839066167806202d80e217587be1f880de1f7a05e2529c25018c00a0dc97122e38016000885e6f1405b002804a0dc80160068b720108a3a19f8a8e013405723b86fd012c37200ec01600280025c4801a00e83060c38e9601289c2913820d00ec01600e404b0028016006800219f812d00ec002344401700e8016110805a00e92c2015807a012405b0ff8009012c03a00284be000823215e804a018405700e800a12f8b7215e88c100ec00a12f803a368858a211800201e8d9633a8cee2219576049403b00284be0ff83e61628846100803a2e38cf2053807a72ea282256a05e09581f6167820e8bc80de09a983500ec00a72e800200284be0ff80620f988462cf8b7a09386d201ea2820e3826a8bc8255005c57a37a400b0dc800a000914e0058dea015803a002810200080420fc867233a805a0d589ea2828a0e71386222e9a1d61aa405b0058e5a00280020169c8e71c8516743405b396849e0a280ca1c0a219015c03a0028016040800204c83f239681ea7429c76143945100ec00a07e810219f801619c800a01982321c88ada1fe859203c400b0dc806a2b68066000800a0168102005830e0298366043a0a619c807a00e8536010823237a80b207da05e1278cf21db83b60528e5a82f8e8a0598f4201580c257a95be14b8c9d00ec066000800a01680a601a810200e801608c97f664f99460e5807a0d983f2659994237a81f68178ca633a80de1d5996d016c7fe06484a221f400b029806a0408ada019803a00580020108dea01e83660c3820e07da05e25c92868a0832a28d83f234f8d7602c800a059814a01680de1678786042853233d410b2b68cee1fd8ba60ab8acd002c0b2005810201e81f60298672127827a019a2821d9928635d8a3625c806a0d9a05e37a8e5a0c385362b6803a193800201082324eea3e21e3859e28b80de3f78e8e3a28f723d080c2088800a1fa88621e98341030c6ea05540b304080a601a83660fc801619c849e019a2824a189728178dea)) (q (ReplayFast.packedGroup 6 0x91e80722b5804e31f8c8655d8da281c809a018803a87a84ba04da20a06d84160318852284403b0028ad6355805601c901e91e804e31f8c8655d80ee0108d8e35fa0720268da2018809e02b8c76329803a1ae86be00d8446017808a0fe8a060539dfa0c2814a0209949017c0623158d2a03b8042086a0da2368ce6253813e040904a2de807e2758a720c2805d00ec0ee0158072407a47a3558d8e0138c8655d8ad635f8c7e81c809a36880620278c5602b80a2086a0da253813e129904a1b18039028cad6015804201ca47a3558d7e0138c7e55d8c8640780ee082811a03e89ee34184ca2c2897a34e8a1200e82ca05580a102bc10a084821e15f8065027c36e00288a66ac87460339ab616f9aaa10193b5026c04283d86d6026401302c810e1018ce6004403b00e83ca327409b1a59416256843d01dc11224483d901ccd5603b964215e800a1ae86c648995763688e1a576937204ea14e315817256f405701c8a3e2918a3603b805600286ba01b957601d4057527805601c8a3e2918a3603b804e315805201fd636585931a59993c259440575279576368807228d80ee015807e3f3800a1af94b64e58336592407f0158a3e2918a3603b800a0a0806e01dc36e306405701c8a3e2918a3603b805600286be1ae806e0db81ae01d814a5909ab1015cd96315807228f8a4628580ee110800a1af807e01595f652696020cd9379015ca9e0779302015962501fd55e556905e555407328f8a4628d8a1635580ee1109576368a14e01f800a00ecc9e01c9586564803a4b3407301c8da202695b25209ade4d9409b077809a49b85664b4409b34ba0be0a588ee54f40734b995da01c95cd01fcda2853844228f8a4628d8a1603b800a0a086c64b99592576807356f954e2a78055000cb2200040531af800900dc24217085ee01486be1ae806617d836a00d80724c4931a4c0854a4bd800e15da12631180b207d874691386967564073090803605780f209493963f3800e5998ca61db8d9652d8336201405f057939659980363f394b60cd964a00384e21db40531ae8aba2eb402f2ae806900adeea62887e27b9400f003800a02786ba1b18b1204595d9003c07e00d800e37a802a02b8d8100ac2420038dea01f807219382d63ae802a0178fca0f19d0600b805257895da4b99592335a00e2f18fc61f89829017cdea0038eba0358d56026402b01c82d6090800e37a8d560358d7e4e88a1600a809e00286be2c4805d035c00e5a6409b4e8802b024807e0038dea35584b2408879e35f8b0224c89da0408dd605884c23fb802901cc00e360405f078819201f836e3a4811602696164e7965223c827650b87aa3a28f8a0608cbd014c07e0f1802e57895da4b995922468a728038fc63db8e8a1cd80de070817a045402f01f800a36f8db62648f963e98f0634c802e0db8e922578a72026958a4da95b66168cbd00bcdea12c807e05e871e070894612a8a72562847a4b7400f37a8d563868dea12c8dd201f802e2af81a20148c8e00391d9014cb1237a84b2374807e00b8b3624c8abe3558ad606899963258b965748d4228d89b620e8442306803615782ca08d80be05f82ce728821900bc07e2af8dea3558ad612c81a20358d9605580f6260897228d8c5a26d8d3a099825e26b805e269805232f888600b87f207f86de1198b822b3858606e9ca2045809a03a80720528cd256d936a0609b3501cdafa7bf9a2a7c3812a01c40eb3318cda62b80ea7c0411701f81322b78e0e2e440f70358d962af80f607588261de88a903dce9e2dd8d420fb9995035cd9a03580f226b848901fc1b207280f623681520708116049807e3ec831d049c09e37a8d56068800a06486be1ae8da21108e1a323814234a81c62d9876a0498a9a2aea0f60659c7e01881ce111825a07841c734a8dea002844212a8d5638686be0648ad6068836a078827a071830a1b7859671f41c737a800a11084aa09e8d5638686ba0648ad606886d62eb9c7e2a69b4d050e43237a41170728dea3558ad612c81a23688e1a665877a35f8d425748aba1318cca07c823e01840f703d8dea12c871a06c81ca04581c60268e064e781e232f81da3a98eaa3a28f8e8ad96520509c7e6db809d076cdea11084aa32f81b20728116071809a381939e078933625b9652070809e0509c7e0b48fb2585414337a8d5625c8aba2978141071cdea3558ad60688aa23828e0e0718ade1108cbe38684aa0cd81ea579411706c81165768aa203d92e601f81ca37a8d562b584b21b981a2110871a32f8e1a12a81da56f81eb323809e8308fc63a28a2a1bf93be56782421b5411703d807e37a81ca6418d562b584b20028dba38092de36884421c68cbe386936a02781161b18142728810e11184ae4129175050cdea3558e1a37a81ca6418d5606c81ea3638d7e19e8b762de81fa0509ca237a84b20838bfd07ac1ea03d8dea072990606c8216019807a2aea1022ff421737a84b207e81ca6418142728820f1c6836d07ecdea) (ReplayFast.packedGroup 6 0x2938c623dd95463e4947e0118eb2501936a07d82761c3a175001c026018800e03b800a007801a57686c636d95de15e8e5a001816600a805e32d821a07d836605a8a2e4da82761c3833a3a88ea62ef8e8a49e80221db402b00380ee002801e00695da0018166009806236e80d200a8a1628d8a461db81f603682523e985ba34c95b6262936a09d85d900ac00e03b800a007801a57686c615e91963418aaa034800e03b80060098062363864e0638056002800e03b801e00695da1b1857a02280b2111800600991962ae8df60978a05009c02a003401f003801e018802600ac57a8d386f62538bd204680a9009c01a005800e007806228f80ee00aa0ea89b80d291f849e02781662a889120098656824402b0078062570802a91f849d00ac01600380ee007806228f803600a876e2ae803207d865609e804a059819a250878202e81d1012c01628aa3923f18e8a0ae8043090806900cce5a05d801e018811e8d9803a0598be625b402b00588fe00380ee0078062039802710681f5007c00e00788da240891e0598016001c57a00a800602c81020538de20b1401f28987d2396800e00781f6010801a047803a501a1ca0058026127803236485a6059809e57040272ae86760a390ca91b80260a6404300781f61db8a463968fd2406a47a34a8a0e1278a7209082ee26a80168b5836200ec6fa493401f28987d2002800e010803a037801615e80221db804a059802a252801e01b404b07780ed008c00e28d8aba04ba47a03b801a493872212780324ef824289f9012012a0a282e80228168059012c02a001404328980362b08e5a0038e823a2a0762bb8fc62b9807e8038a562948a4a2a981661db897228d8c5a91e89b6006849e57a827a3e0870635285064938faa2b295c22b6812e1e98c5624b8502067866e348403b289803a1db8a9e8038fc22ef804205582420ac9c5226440431dba00e3f187d205980b6181830100ec00e28da47a03b90b212740371ee84f900cc70242a9491001c006053402b00a894a003402b00a815600d888500ac042728802a00e821a2af888a01e836a20b882a2a1806a0de84c20258b7e0e0817a00c81b609b80be031883900ac02a010c006003403b02183822af807a01a820a00e907a221888a20b811a03e89b2408403b2af807a081810e01a80372e3802b717800d006c00a00380ee1ae964200a814a06a81920069ec2019800a00380ee1af86ba010807255c8722396834a0d183660d89aea00581e605d827a00e8dfe5978c06112816600d8aa283f806100ec1e6005800a1ae80ca1af8192052800e5948c06112803601880de015989a28d8aba3f6812211d8d8100dc9360618d0500ac07200380ee357814a06a81920069ec21c486fa00d802a25d9816360876e7ce81e500dc07205281aa064801a7b087121be800e03b8d5e168862a34a876e305901a07d402b2ad8d426ff401b003803a19c806600d82d6003800a03b86be1ae81aa064814a0108002079801a7178aaa1d6801200a9d66023907a030402b17c85be7bda0f67a940130b5800e10e81662fe8e5a0c280ee00280421c883462b683660d2801600480b21a5916650a881e0a4809a013804a22c8839004c08e0fa840641e80124eb8b2a00a81be144987500adae214593f1006c2d60c28042040810633e8d0604388662f38406109802a2b683660058082024916611188b6322818a58a89422c684ee018a44a0378019024d8a268781be6bc40830b7a18a393402b341836e1c8863e8d3a0da018879a00a403719e867202083ea002800e03b86ba0eb8bce01981aa05281e639680360d9809241e802e1db82526f086666d540370db872200d9bc1024c156059806a2ae84b61db8252051408319e800e19c800a03b86ba064814a079957209e8bae0028a9a2ae876e0949b4e17c9b65019c00a00380ee1ae806619c8192052800e5909cad019c14a002800e03b86ba59080920649cae00e867a55c81e6019808201e827a090a4421db8a9a72a85c61cc4093002800e03b86ba0529642014dc3e17c85ee16f9cca6d0a0f672a401702880160248052480409302480a301ca001027c00630140933828015020caba01e401701c8899001d71201080160018c222db80ae15e843a2988e264068081001c01621e8c222db88725c480060108a62266806a02480a20ea809d001c00602c40175c480a62fc91ae0408016250886e3a7806902bc0e204081a638940a328f8d9d027d3b23cb8e9d005c57a005401b01880ee396801a226854600298b601581aa1719c5e62898961a5810d006d5ce327801a0cf409b01883de24289021af925d020ca762b6836e01e407f2898aa23b9407300e800d018c00e00e859d001c06225298be0408bee0e28c2e2988a9203c80060248da629993b24e88a3e4ce406304080f200180f22fb838a30b8a622a0869a01e847e713836e30a835d017c36a089405707d81661e2876d013c1f61db8252059876e343859d00ec0563558d7e))))) (q (q (ReplayFast.packedGroup 4 0x9864e19e81f609e800200a80123a0803200b824200d82460184037002801e5768dae57780060058e5a003a2de06695b601d816605d8c6a402850500ccaba193804272f40131c18d4a1a84003009867a07d827a193800e396801e00695de1c1800a5768db636f80ee1808036000876e28880da0948f9603f8f1a03487d61854003180801e00695de39687060098036003800a03b95da1b18db636e919612480460fe80120008a3234f9f11004c00e03b800a007801a5768aba28d8dba4658b022c58d5a4ec8032014800a00380ee007801a57686c67178ca62eb801200f4047003800a007801a5768a36009867a07d827a1938e5a577870636b800600584160ef86163c88f1e10d905214195b683a8fde018403719e800e007801a00280ee57686c636e91962f3802a28d8aba12480022c58d5a4ec8032717815a2eb807a00480c100ccaba5ee8cfa7bb84c61c8883a0d18079000c0021df402b007801a3274027003801e006800a03b95da1b186024658662093802628d8aba1248d8e28c8a79009c01e006860217f8a4632740230078e5a57695de56d8c6a0bf40070078e5a002800e00695da5778dba36f8dae009806200188da252893e05995b61ea8c6a) (ReplayFast.packedGroup 3 0xcc3a2301402f000849e0018016396802607b816a05b829e00e402b0038002127a47a28d876e357901a07d801e57680da03b40270038002127a47a28d876e357901a07d8a160048062002801e5768db60018016396853e301816651f8a1e3e88fa63dc8d321fa89d208080ed008c00219c849d004c00212786723968006005801e56d800a5768db636f95de000849e3578bc201888323e18bbe004a47a2858a361db89920908155004c0021278d5e2f0806205980222ad876d000c00e0028002590801e00683a25764003007801a002800e03b95da36b95de18080060058e5a)) (q (ReplayFast.packedGroup 2 0x1c801a00a8012002801e5768dba000849e3578006005800e60581f60cb806200880de3608d8e28d802e0dd947e475990263f8cf200998a500bc01200795da0028032003402b000849e19c80021278d5e2f0802a3e88e6a00180d2004801e576802e005800a0038376) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3445:=zb 12 2 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3771:=zb 48 3 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  intro h16 h64 h70 h78 h84 h87 h90 h93 h96 h112 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u77 := (R u109 (R u93 (R u78 (zu 12 1 [13,28,44] (by decide)) 78) 93) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29541 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 51 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1027 84),(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1874,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1874,Z1874⟩,⟨Z2748,(zp false [9,29,30] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u84 Z175 84),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1156,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1156,Z1156⟩,⟨Z2060,(zp false [3,33,53] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨(R (R Z2891 u116 116) u128 128),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z389,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z389,Z389⟩,⟨Z1360,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3278 64),(zp false [18,24,57] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1589,(zp false [9,33] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3553,(zp false [23,33,53] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1068 u29 29),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1943,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨(R Z2782 u126 126),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1205,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1205,Z1205⟩,⟨Z2087,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),Z2087,Z2087⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z459,(zp true [7,37,55] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1409,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1409,Z1409⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3352,(zp false [20,23,53] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z755,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z755,Z755⟩,⟨(R u64 Z1638 64),(zp false [17,23] [46] 0 1 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,⟨Z3616,(zp false [24,30,57] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1106,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1106,Z1106⟩,⟨(R Z1991 u70 70),(zp false [3,20,29] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2819,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨Z320,(zp true [41,55] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1257,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1257,Z1257⟩,⟨Z2155,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u70 70),Z2155,Z2155⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(zp false [17,24,29] [] 0 0 (by decide)),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1494 93),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3432,(zp false [20,29,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,37,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1768,(zp false [20,39] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨Z2575,(R (zp false [9,17,51] [] 0 0 (by decide)) u116 116),Z2575,Z2575⟩,⟨Z3680,(zp false [27,29,54] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1134,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),Z1134,Z1134⟩,⟨Z2038,(R (zp false [3,24,51] [] 0 0 (by decide)) u116 116),Z2038,Z2038⟩,⟨(R u64 Z2849 64),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z356,(zp true [7,11,62] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1313,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1313,Z1313⟩,⟨Z2206,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨Z3176,(zp false [17,29,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,26,37] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1534,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1534,Z1534⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3493,(zp false [23,27,30] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨(R Z957 u20 20),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk107.1.1.2.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2681,(zp false [9,23,30] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3759,(zp false [29,33,57] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 54 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R (R u84 Z1037 84) u116 116),(zp true [21,35,41] [] 0 0 (by decide)),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1887 u116 116),(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2754,(zp false [9,29,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u84 Z183 84),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1160,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),Z1160,Z1160⟩,⟨Z2064,(zp false [3,39,57] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z400 u70 70),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1371,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,(zp false [18,29,39] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 Z1610 93),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3569,(zp false [23,53,57] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1959,Z1959⟩,⟨(R Z2786 u126 126),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(zp true [35,41] [32] 0 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1215,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1215,Z1215⟩,⟨(R Z2096 u112 112),(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z475,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z475,Z475⟩,⟨Z1414,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1414,Z1414⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3372,(zp false [20,24,53] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u77 77),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3632,(zp false [24,33,54] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1110,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1110,Z1110⟩,⟨(R Z1995 u70 70),(zp false [3,20,54] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2835 u87 87),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z331,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z331,Z331⟩,⟨(R Z1276 u29 29),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2178,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),Z2178,Z2178⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(zp false [17,24,57] [] 0 0 (by decide)),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1501 93),(zp false [3,23] [46] 0 1 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3437,(zp false [20,39,53] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z883,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1778,(zp false [20,54] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3688,(zp false [27,39,53] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z141,Z141⟩,⟨Z1143,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1143,Z1143⟩,⟨Z2046,(zp false [3,27,39] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u64 Z2855 64),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z363,(zp true [7,14,62] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1317,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3252,(zp false [17,39,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z602,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z602,Z602⟩,⟨(R (R Z1542 u14 14) u29 29),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R (R Z1542 u14 14) u29 29),(R (R Z1542 u14 14) u29 29)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,17,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3500,(zp false [23,29,39] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z962,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z962,Z962⟩,⟨Z1837,(zp false [27,29] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3763,(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 57 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R u84 Z1041 84) u116 116),(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨bk45.1.1.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2763,(zp false [9,33,53] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z189,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),Z189,Z189⟩,⟨Z1164,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1164,Z1164⟩,⟨Z2068,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2068,Z2068⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u116 116),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z404,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z404,Z404⟩,⟨Z1389,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1389,Z1389⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3321,(zp false [18,29,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R u78 (R (R Z721 u70 70) u77 77) 78),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u78 (R (R Z721 u70 70) u77 77) 78),(R u78 (R (R Z721 u70 70) u77 77) 78)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.1.1.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3578,(zp false [24,27,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1098,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90) u112 112),Z1098,Z1098⟩,⟨Z1970,(zp false [3,17,23] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2795,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z272 u14 14),(zp true [37,38] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1224 u20 20),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2101 u112 112),(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk107.2.2.2.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u20 20),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3382,(R (zp false [20,27,51] [] 0 0 (by decide)) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [18,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3641,(R (zp false [24,51,53] [] 0 0 (by decide)) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1114,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u87 87) u126 126),Z1114,Z1114⟩,⟨Z2018,(zp false [3,23,30] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2839 u87 87),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1293 93),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u70 70),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),(zp false [17,27,53] [] 0 0 (by decide)),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨bk45.2.2.1.1.1,(zp false [6,9,29] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3462,(zp false [23,24,29] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1782,(zp false [23,29] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3712,(zp false [29,30,39] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1147 u70 70),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2051,(zp false [3,29,39] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u64 Z2860 64),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z372,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z372,Z372⟩,⟨Z1321,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1321,Z1321⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3261 u128 128),(zp false [18,20,27] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z608,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z608,Z608⟩,⟨(R u93 (R u78 Z1553 78) 93),(zp false [6,17] [46] 0 1 (by decide)),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u64 Z2452 64),(zp false [6,20,23] [] 0 0 (by decide)),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3517,(zp false [23,29,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R Z988 u87 87),(zp true [21,26,37] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1853,(zp false [29,30] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.2.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3769,(zp false [29,53,57] [] 0 0 (by decide)),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1063 u29 29),(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,9,23] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2773,(zp false [9,53,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1168,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1168,Z1168⟩,⟨Z2079,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨Z2971,(zp false [17,20,23] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z429,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z429,Z429⟩,⟨Z1398,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1398,Z1398⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3327,(zp false [20,23,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),(zp true [14,21,37] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1630,(zp false [17,18] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,29,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3599,(R (zp false [24,29,51] [] 0 0 (by decide)) u116 116),Z3599,Z3599⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1102,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z1102,Z1102⟩,⟨Z1981,(zp false [3,18,39] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2809,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2809,Z2809⟩⟩,⟨⟨Z309,(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),Z309,Z309⟩,⟨(R u84 Z1240 84),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u116 116),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(zp true [11,14,35] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2312 45),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,(zp false [20,29,39] [] 0 0 (by decide)),Z3401,Z3401⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1749,(zp false [20,27] [40] 1 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3656,(zp false [27,29,33] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1125,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1125,Z1125⟩,⟨Z2023,(zp false [3,23,54] [] 0 0 (by decide)),Z2023,Z2023⟩,⟨Z2844,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1309,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1309,Z1309⟩,⟨Z2202,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨(R u64 Z3169 64),(zp false [17,29,39] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3467,(R (zp false [23,24,51] [] 0 0 (by decide)) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z922 84),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1807,(R (zp false [23,51] [46] 0 1 (by decide)) u116 116),Z1807,Z1807⟩,⟨(R Z2651 u20 20),(zp false [9,20,53] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3721,(zp false [29,33,39] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1152,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1152,Z1152⟩,⟨Z2055,(zp false [3,29,57] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2882,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩,⟨⟨Z384,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z384,Z384⟩,⟨Z1325,(zp true [35,37,55] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3268 64),(zp false [18,23,30] [] 0 0 (by decide)),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z615,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z615,Z615⟩,⟨Z1579,(zp false [9,20] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3545,(zp false [23,30,54] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z1020 84),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1863,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3793,(zp false [39,53,57] [] 0 0 (by decide)),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 53 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u84 Z1029 84),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1876,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨Z2749,(zp false [9,29,33] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R u84 Z177 84),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1157,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1157,Z1157⟩,⟨Z2061,(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),Z2061,Z2061⟩,⟨(R (R Z2892 u116 116) u128 128),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z396,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z396,Z396⟩,⟨Z1362,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,20,51] [] 0 0 (by decide)) u70 70) u116 116),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3279 64),(zp false [18,27,53] [] 0 0 (by decide)),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u78 Z709 78),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1590,(R (zp false [9,51] [46] 0 1 (by decide)) u116 116),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,24,51] [] 0 0 (by decide)) u116 116),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3555,(zp false [23,39,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 7 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u93 Z1076 93),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1949,Z1949⟩,⟨Z2783,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z2783,Z2783⟩⟩,⟨⟨Z251,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z251,Z251⟩,⟨Z1209,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1209,Z1209⟩,⟨Z2088,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z462,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z462,Z462⟩,⟨Z1410,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1410,Z1410⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3353,(zp false [20,23,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z756,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z756,Z756⟩,⟨(R u64 Z1640 64),(zp false [17,29] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3618,(zp false [24,33,39] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1107,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96) u112 112),Z1107,Z1107⟩,⟨(R Z1992 u70 70),(zp false [3,20,30] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2821,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨Z322,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z322,Z322⟩,⟨Z1258,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1258,Z1258⟩,⟨Z2175,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70),Z2175,Z2175⟩,⟨(R (R u124 Z3101 124) u128 128),(zp false [17,24,30] [] 0 0 (by decide)),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1496 93),(zp false [3,9] [46] 0 1 (by decide)),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3433,(zp false [20,30,53] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1772,(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3682,(zp false [27,29,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1136,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1136,Z1136⟩,⟨Z2041,(zp false [3,24,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u64 Z2851 64),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z357,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z357,Z357⟩,⟨Z1314,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1314,Z1314⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3211,(zp false [17,30,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1537,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1537,Z1537⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3495,(zp false [23,27,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨(R Z958 u20 20),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨bk107.1.1.2.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,23,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3760,(R (zp false [29,39,51] [] 0 0 (by decide)) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1888 u116 116),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2756,(zp false [9,29,57] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R u84 Z184 84),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1161,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1161,Z1161⟩,⟨Z2065,(zp false [3,53,57] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z401 u70 70),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1385,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1385,Z1385⟩,⟨Z2242,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z3318,(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨(R u93 Z1611 93),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3570,(zp false [24,27,29] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,(zb 62 3 (by decide)),Z35,Z35⟩,⟨Z1095,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1095,Z1095⟩,⟨Z1962,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,⟨Z2787,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1216,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1216,Z1216⟩,⟨(R Z2097 u112 112),(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,20,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1416,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1416,Z1416⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3373,(zp false [20,27,29] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u77 77),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [17,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3633,(R (zp false [24,39,51] [] 0 0 (by decide)) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1111,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),Z1111,Z1111⟩,⟨Z1996,(zp false [3,23,24] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z333,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z333,Z333⟩,⟨Z1278,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2195,(R (R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u70 70) u116 116),Z2195,Z2195⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,27,29] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1503 93),(zp false [3,24] [46] 0 1 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(zp false [6,9,17] [] 0 0 (by decide)),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3439,(R (zp false [20,51,53] [] 0 0 (by decide)) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z901,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z901,Z901⟩,⟨Z1779,(zp false [20,57] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3707,(R (zp false [27,51,53] [] 0 0 (by decide)) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z146,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),Z146,Z146⟩,⟨(R Z1144 u70 70),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2048,(zp false [3,27,53] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 Z2857 64),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z365,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z365,Z365⟩,⟨Z1318,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1318,Z1318⟩,⟨(R u43 Z2225 43),(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3255,(R (zp false [17,51,53] [] 0 0 (by decide)) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z603,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z603,Z603⟩,⟨(R (R Z1543 u14 14) u29 29),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,18,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3501,(R (zp false [23,29,51] [] 0 0 (by decide)) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z971 84),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1841,(zp false [27,30] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3764,(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 57 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1042,(zp true [21,37,55] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk109.1.1.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2764,(R (zp false [9,39,51] [] 0 0 (by decide)) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z194,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z194,Z194⟩,⟨Z1165,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1165,Z1165⟩,⟨Z2069,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2069,Z2069⟩,⟨Z2942,(zp false [17,18,24] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z405 u70 70),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1390,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1390,Z1390⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3322,(zp false [18,53,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1626,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1626,Z1626⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3581,(zp false [24,29,30] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1099,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1099,Z1099⟩,⟨Z1972,(zp false [3,17,29] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2797,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2797,Z2797⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1226 u20 20),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,9,51] [] 0 0 (by decide)) u70 70) u116 116),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3392,(zp false [20,27,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1731,(zp false [20,23] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3649,(zp false [24,53,54] [] 0 0 (by decide)),Z3649,Z3649⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1115,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z1115,Z1115⟩,⟨Z2020,(zp false [3,23,33] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2840,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨Z348,(zp true [55,62] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u93 Z1299 93),(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(zp false [17,27,57] [] 0 0 (by decide)),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z559,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z559,Z559⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [6,9,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3463,(zp false [23,24,30] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R Z907 u20 20),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1784,(zp false [23,29] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨(R Z2626 u116 116),(zp false [9,20,29] [] 0 0 (by decide)),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3715,(R (zp false [29,30,51] [] 0 0 (by decide)) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1149,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1149,Z1149⟩,⟨Z2052,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),Z2052,Z2052⟩,⟨Z2869,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z375 u16 16),(zp true [7,21,62] [] 0 0 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1322,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1322,Z1322⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3262 u128 128),(zp false [18,20,29] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z610,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z610,Z610⟩,⟨Z1572,(zp false [6,20] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨(R Z2457 u16 16),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3519,(zp false [23,30,33] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z1016 84),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,(zp false [29,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3771,(zp false [30,53,57] [] 0 0 (by decide)),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 58 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1064 u29 29),(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,9,27] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2776,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1201,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨Z2081,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2081,Z2081⟩,⟨(R Z2972 u60 60),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,35,55] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1400,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1400,Z1400⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3328,(zp false [20,23,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1632 64),(zp false [17,20] [40] 1 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,51,53] [] 0 0 (by decide)) u116 116),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3601,(zp false [24,29,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1103,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z1103,Z1103⟩,⟨Z1983,(zp false [3,20,23] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2815,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2815,Z2815⟩⟩,⟨⟨Z310,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z310,Z310⟩,⟨Z1243,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1243,Z1243⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z3082 124),(zp false [17,23,53] [] 0 0 (by decide)),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,14,37] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u124 Z1449 124),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3413,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1754,(zp false [20,29] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.1,(zp false [9,17,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3671,(zp false [27,29,39] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [21,37] [16] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1126,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z1126,Z1126⟩,⟨Z2025,(zp false [3,23,57] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u64 Z2845 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1310,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1310,Z1310⟩,⟨Z2203,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨(R u64 Z3171 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1519,Z1519⟩,⟨bk109.2.1.2.2.1,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3488,(zp false [23,24,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z925 84),(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2652 u20 20) u60 60),(zp false [9,23,24] [] 0 0 (by decide)),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3733,(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z172,(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),Z172,Z172⟩,⟨Z1153,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1153,Z1153⟩,⟨Z2056,(zp false [3,30,39] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R (R Z2887 u116 116) u128 128),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z386,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z386,Z386⟩,⟨Z1326,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1326,Z1326⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3272 64),(zp false [18,23,53] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z616,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z616,Z616⟩,⟨Z1580,(zp false [9,23] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3546,(zp false [23,30,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z1021 84),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1864,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z1864,Z1864⟩,⟨Z2731,(zp false [9,27,39] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3794,(R (zp false [51,53,57] [] 0 0 (by decide)) u116 116),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 53 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u84 Z1032 84),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1884 u116 116),(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2750,(zp false [9,29,39] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z179 84),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1158,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),Z1158,Z1158⟩,⟨Z2062,(zp false [3,39,53] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2893,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨Z397,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z397,Z397⟩,⟨Z1365,(zp true [35,41,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3280 64),(zp false [18,29,30] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u78 Z710 78),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1591,(zp false [9,53] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,24,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3557,(zp false [23,39,57] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 62 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u93 Z1077 93),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1955,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨(R Z2784 u126 126),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z263,(zp true [35,37] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1210,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1210,Z1210⟩,⟨Z2091,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),Z2091,Z2091⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z463,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z463,Z463⟩,⟨Z1411,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1411,Z1411⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [5,24,51] [] 0 0 (by decide)) u70 70) u116 116),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3357,(zp false [20,24,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z758,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z758,Z758⟩,⟨(R u64 Z1643 64),(zp false [17,29] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3619,(R (zp false [24,33,51] [] 0 0 (by decide)) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1108,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),Z1108,Z1108⟩,⟨(R Z1993 u70 70),(zp false [3,20,39] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2827,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨Z328,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z328,Z328⟩,⟨Z1270,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1270,Z1270⟩,⟨Z2176,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),Z2176,Z2176⟩,⟨(R u124 (R Z3102 u116 116) 124),(zp false [17,24,39] [] 0 0 (by decide)),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1497 93),(zp false [3,20] [40] 1 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3434,(zp false [20,33,39] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1774,(zp false [20,53] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3683,(zp false [27,30,57] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1139,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1139,Z1139⟩,⟨Z2043,(zp false [3,24,54] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2853,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨Z359,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z359,Z359⟩,⟨Z1315,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1315,Z1315⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [5,17,51] [] 0 0 (by decide)) u70 70) u116 116),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3220 64),(zp false [17,30,57] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z593,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z593,Z593⟩,⟨(R (R Z1540 u14 14) u29 29),(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3496,(zp false [23,29,30] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R Z959 u20 20),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨bk107.1.2.1.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,23,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3761,(zp false [29,39,53] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 54 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R u84 Z1039 84) u116 116),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1889 u116 116),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2757,(zp false [9,30,53] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R u84 Z186 84),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1162,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z1162,Z1162⟩,⟨Z2066,(R (zp false [5,6,9] [] 0 0 (by decide)) u70 70),Z2066,Z2066⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z402 u70 70),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1387,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1387,Z1387⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3319,(zp false [18,29,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u77 77) 78),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u78 (R (R Z719 u70 70) u77 77) 78),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨(R u93 Z1614 93),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3572,(zp false [24,27,39] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1096,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z1096,Z1096⟩,⟨Z1964,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨Z2790,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z270,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),Z270,Z270⟩,⟨Z1217,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1217,Z1217⟩,⟨(R Z2099 u112 112),(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,23,24] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1419,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1419,Z1419⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3375,(zp false [20,27,30] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z774 u77 77),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3635,(zp false [24,39,53] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1112,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),Z1112,Z1112⟩,⟨Z2006,(zp false [3,23,27] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2837 u87 87),(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z335,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z335,Z335⟩,⟨(R Z1279 u29 29),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2196,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),Z2196,Z2196⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,27,30] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1507 93),(zp false [3,39] [40] 1 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,(zp false [6,9,23] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3445,(zp false [20,53,57] [] 0 0 (by decide)),Z3445,Z3445⟩⟩,⟨⟨(R Z904 u20 20),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1780,(zp false [23,24] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,18,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3708,(zp false [27,53,57] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z152,(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),Z152,Z152⟩,⟨(R Z1145 u70 70),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2049,(zp false [3,29,30] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z2858 64),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z366,(zp true [7,21,37] [] 0 0 (by decide)),Z366,Z366⟩,⟨Z1319,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1319,Z1319⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3258 u128 128),(zp false [17,53,57] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z605,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z605,Z605⟩,⟨(R (R Z1544 u14 14) u29 29),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3505,(zp false [23,29,53] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z972 84),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1849,(zp false [27,30] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3765,(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 57 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1045,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1045,Z1045⟩,⟨bk109.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2770,(zp false [9,39,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1166,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z1166,Z1166⟩,⟨Z2076,(R (zp false [5,6,24] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨Z2946,(zp false [17,18,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z406,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z406,Z406⟩,⟨Z1391,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1391,Z1391⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u116 116),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3325,(zp false [20,23,24] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z724,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z724,Z724⟩,⟨Z1627,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1627,Z1627⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3582,(zp false [24,29,33] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1100,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1100,Z1100⟩,⟨Z1975,(zp false [3,17,39] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2807,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2807,Z2807⟩⟩,⟨⟨Z300,(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),Z300,Z300⟩,⟨(R Z1227 u20 20),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3395,(zp false [20,29,30] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z814 78),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1742,(zp false [20,23] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3653,(zp false [24,53,57] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1122,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1122,Z1122⟩,⟨Z2021,(zp false [3,23,39] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2841,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1304 u90 90),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2200,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [17,29,30] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z565,Z565⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3464,(zp false [23,24,33] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z908,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z908,Z908⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2649 u60 60),(zp false [9,20,33] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3716,(zp false [29,30,53] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1150,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1150,Z1150⟩,⟨Z2053,(zp false [3,29,53] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2870,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1323,Z1323⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3266 64),(zp false [18,20,53] [] 0 0 (by decide)),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z612,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z612,Z612⟩,⟨Z1577,(zp false [6,29] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,23,27] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3521,(R (zp false [23,30,51] [] 0 0 (by decide)) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z1017 84),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1859,(zp false [33,57] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,24,51] [] 0 0 (by decide)) u116 116),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3773,(zp false [33,39,53] [] 0 0 (by decide)),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 8 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1065,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1065,Z1065⟩,⟨bk109.1.2.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2779,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1203,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨Z2082,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u70 70),Z2082,Z2082⟩,⟨(R u124 Z2975 124),(zp false [17,20,27] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1401,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1401,Z1401⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3339,(zp false [20,23,33] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 Z1634 64),(zp false [17,20] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3613,(zp false [24,29,57] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1104,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1104,Z1104⟩,⟨Z1986,(zp false [3,20,24] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2816,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨Z315,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z315,Z315⟩,⟨(R u84 Z1246 84),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z3094 124),(zp false [17,23,57] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,14,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3417,(zp false [20,29,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1755,(zp false [20,30] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3672,(R (zp false [27,29,51] [] 0 0 (by decide)) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1128,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1128,Z1128⟩,⟨Z2032,(zp false [3,24,33] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2846,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2846,Z2846⟩⟩,⟨⟨Z353,(zp true [7,11,55] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1311,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1311,Z1311⟩,⟨Z2204,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨(R u64 Z3173 64),(zp false [17,29,53] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1530,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1530,Z1530⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,(zp false [23,24,57] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R (R Z2653 u20 20) u60 60),(zp false [9,23,27] [] 0 0 (by decide)),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3756,(zp false [29,33,53] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1154,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1154,Z1154⟩,⟨Z2057,(zp false [3,30,54] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R (R Z2888 u116 116) u128 128),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z387,Z387⟩,⟨Z1327,(zp true [35,38,41] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3273 64),(zp false [18,23,54] [] 0 0 (by decide)),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z617,(zp true [11,37,41] [] 0 0 (by decide)),Z617,Z617⟩,⟨Z1581,(zp false [9,23] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,23,51] [] 0 0 (by decide)) u116 116),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3547,(zp false [23,33,39] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z1023 84),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1867,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),Z1867,Z1867⟩,⟨Z2734,(zp false [9,27,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 51 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 53 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u84 Z1036 84),(zp true [21,35,37] [] 0 0 (by decide)),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1886 u116 116),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2751,(R (zp false [9,29,51] [] 0 0 (by decide)) u116 116),Z2751,Z2751⟩⟩,⟨⟨(R u84 Z181 84),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1159,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1159,Z1159⟩,⟨Z2063,(zp false [3,39,54] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨bk49.2.2.2.1.2.1,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z399,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z399,Z399⟩,⟨Z1367,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1367,Z1367⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3284 64),(zp false [18,29,33] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u78 Z713 78),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1592,(zp false [9,53] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3563,(R (zp false [23,51,53] [] 0 0 (by decide)) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 6 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u93 Z1088 93),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z266,(zp true [35,38] [32] 0 1 (by decide)),Z266,Z266⟩,⟨Z1211,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1211,Z1211⟩,⟨Z2094,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z2094,Z2094⟩,⟨(R Z3021 u60 60),(R (zp false [17,20,51] [] 0 0 (by decide)) u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z474,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z474,Z474⟩,⟨Z1413,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1413,Z1413⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3359,(R (zp false [20,24,51] [] 0 0 (by decide)) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z767,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z767,Z767⟩,⟨(R Z1646 u16 16),(zp false [17,30] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3620,(zp false [24,33,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1109,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96) u126 126),Z1109,Z1109⟩,⟨(R Z1994 u70 70),(zp false [3,20,53] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2830,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨Z330,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z330,Z330⟩,⟨(R Z1275 u29 29),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2177,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),Z2177,Z2177⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(zp false [17,24,53] [] 0 0 (by decide)),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1499 93),(zp false [3,23] [40] 1 0 (by decide)),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,51,53] [] 0 0 (by decide)) u70 70) u116 116),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3436,(zp false [20,33,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1775,(zp false [20,53] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3684,(zp false [27,33,53] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1142 u70 70),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2044,(zp false [3,27,29] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u64 Z2854 64),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z360,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z360,Z360⟩,⟨Z1316,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1316,Z1316⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3237,(zp false [17,39,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z597,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z597,Z597⟩,⟨(R Z1541 u29 29),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,17,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3498,(zp false [23,29,33] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,(zp false [24,53] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,23,51] [] 0 0 (by decide)) u116 116),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3762,(zp false [29,39,54] [] 0 0 (by decide)),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 9 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R u84 Z1040 84) u116 116),(zp true [21,37,38] [] 0 0 (by decide)),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1890,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨Z2759,(zp false [9,30,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u84 Z187 84),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1163,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1163,Z1163⟩,⟨Z2067,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),Z2067,Z2067⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z403 u70 70),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1388,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1388,Z1388⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3320,(zp false [18,29,54] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1617,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1617,Z1617⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3575,(zp false [24,27,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1097,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),Z1097,Z1097⟩,⟨Z1965,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨Z2793,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2793,Z2793⟩⟩,⟨⟨(R Z271 u14 14),(zp true [35,62] [32] 0 1 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1223 u20 20),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2100 u112 112),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [17,23,27] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1425,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1425,Z1425⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u70 70) u116 116),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3378,(zp false [20,27,33] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R Z776 u77 77),(zp true [14,26,62] [] 0 0 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [18,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3639,(zp false [24,39,57] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z88,Z88⟩,⟨Z1113,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),Z1113,Z1113⟩,⟨Z2017,(zp false [3,23,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2838 u87 87),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z341,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z341,Z341⟩,⟨(R u93 Z1292 93),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u70 70),Z2197,Z2197⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,27,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1510 93),(zp false [3,39] [46] 0 1 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,9,24] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3460,(zp false [23,24,27] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R Z905 u20 20),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1781,(zp false [23,27] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3710,(zp false [29,30,33] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),Z159,Z159⟩,⟨(R Z1146 u70 70),(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2050,(zp false [3,29,33] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2859,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),Z2859,Z2859⟩⟩,⟨⟨Z369,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z369,Z369⟩,⟨Z1320,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),Z1320,Z1320⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3260 u128 128),(zp false [18,20,23] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z607,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z607,Z607⟩,⟨(R Z1545 u14 14),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u64 Z2449 64),(zp false [6,18,54] [] 0 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3506,(zp false [23,29,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z982,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨Z1850,(zp false [27,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3767,(zp false [29,53,54] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 57 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1046,(zp true [21,37,62] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨bk109.1.1.2.1.2,(zp false [3,9,20] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2772,(R (zp false [9,51,53] [] 0 0 (by decide)) u116 116),Z2772,Z2772⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1167,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1167,Z1167⟩,⟨Z2078,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2078,Z2078⟩,⟨Z2965,(zp false [17,18,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,35,37] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1397,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3326,(zp false [20,23,27] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1629 64),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3598,(zp false [24,29,39] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1101,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1101,Z1101⟩,⟨Z1980,(zp false [3,18,29] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨Z2808,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2808,Z2808⟩⟩,⟨⟨Z308,(zp true [37,62] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R u84 Z1239 84),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,9,54] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u84 Z1447 84),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3399,(zp false [20,29,33] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1748,(zp false [20,24] [40] 1 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.2.2.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3654,(zp false [27,29,30] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1123,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1123,Z1123⟩,⟨Z2022,(zp false [3,23,53] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u64 Z2842 64),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1308,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1308,Z1308⟩,⟨Z2201,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨(R u64 Z3162 64),(zp false [17,29,33] [] 0 0 (by decide)),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨Z579,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z579,Z579⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3465,(zp false [23,24,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z921 84),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨bk43.1.1.2.2.2.2,(R (zp false [23,51] [40] 1 0 (by decide)) u116 116),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R (R Z2650 u20 20) u60 60),(R (zp false [9,20,51] [] 0 0 (by decide)) u116 116),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3719,(zp false [29,30,54] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1151,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1151,Z1151⟩,⟨Z2054,(zp false [3,29,54] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2876,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1324,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1324,Z1324⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3267 64),(zp false [18,23,29] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z614,(zp true [11,35,38] [] 0 0 (by decide)),Z614,Z614⟩,⟨Z1578,(zp false [9,17] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3525,(zp false [23,30,53] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R u84 Z1018 84),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1862,(zp false [53,57] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3774,(zp false [33,53,57] [] 0 0 (by decide)),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1067 u29 29),(zp true [21,41,55] [] 0 0 (by decide)),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1939,(zp false [3,9,53] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2781 u126 126),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1204,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1204,Z1204⟩,⟨Z2085,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2085,Z2085⟩,⟨(R u124 Z2986 124),(zp false [17,20,29] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1403,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1403,Z1403⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3351,(R (zp false [20,23,51] [] 0 0 (by decide)) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z750,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z750,Z750⟩,⟨Z1636,(zp false [17,23] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(zp false [24,30,53] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1105,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1105,Z1105⟩,⟨Z1990,(zp false [3,20,27] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2818,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2818,Z2818⟩⟩,⟨⟨Z318,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z318,Z318⟩,⟨(R (R Z1251 u87 87) u96 96),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(zp false [17,24,27] [] 0 0 (by decide)),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1493 93),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3418,(zp false [20,29,54] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1756,(zp false [20,33] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3675,(zp false [27,29,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1132,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112) u126 126),Z1132,Z1132⟩,⟨Z2035,(zp false [3,24,39] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2847,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z354,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z354,Z354⟩,⟨Z1312,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1312,Z1312⟩,⟨Z2205,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨(R u64 Z3174 64),(zp false [17,29,54] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z589,(zp true [11,26,35] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1532,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1532,Z1532⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3491,(zp false [23,27,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z936,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z936,Z936⟩,⟨bk107.1.1.2.2.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2654 u20 20) u60 60),(zp false [9,23,29] [] 0 0 (by decide)),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3758,(zp false [29,33,54] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z174,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z174,Z174⟩,⟨Z1155,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),Z1155,Z1155⟩,⟨Z2058,(zp false [3,33,39] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R Z2889 u116 116),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z388,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z388,Z388⟩,⟨Z1333,(zp true [35,38,55] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3274 64),(zp false [18,24,53] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1582,(zp false [9,33] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(zp false [6,23,54] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3550,(R (zp false [23,33,51] [] 0 0 (by decide)) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z1026 84),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1870,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1870,Z1870⟩,⟨Z2742,(zp false [9,27,57] [] 0 0 (by decide)),Z2742,Z2742⟩,(zb 51 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
