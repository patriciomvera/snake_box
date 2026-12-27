import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 6346436649659320827928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 8855446067257749012544) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 7674638249566820237332) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 878296495940796446) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538393350157) (lf 7600833264370896437278) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 140752454975524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436235982) (lf 127557308317776) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9346855575561) (lf 954870335600754742) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030833297) (lf 8855301938875533361192) (lf 132503030833297) (lf 132503030833297)) (node (lf 1990867) (lf 765686707470549000) (lf 1990867) (lf 1990867)) (node (lf 140753999134952) (lf 140748628918310) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 119307280490633) (lf 7822131135164449013776) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064487979) (lf 927847081589604398) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 801717703512834060) (lf 2056415) (lf 2056415)) (node (lf 3309861) (lf 1071961172301299772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 837753097467314200) (lf 7046766629) (lf 7046766629)) (node (lf 15503794375) (lf 8855446078252865290324) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 114360215797796) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 1080971123556745246) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 7084387480700872769566) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 122609505796156) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107241) (lf 6567806592340562624548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97316511015053) (lf 900825489529700416) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089971177395601554) (lf 954857684640055340) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 7231979435594699227144) (lf 974937) (lf 974937)) (node (lf 140754267570412) (lf 140748897353770) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 12550660251) (lf 8264916043329066860560) (lf 12550660251) (lf 12550660251)) (node (lf 4362575931) (lf 837769591349788726) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401323098192) (lf 666610814203101198) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359035) (lf 140753461166140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 107212047761424) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957412) (lf 7600896311467144855576) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 140751649472524) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 114360618450986) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270329483274) (lf 878304193461829676) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026049810447) (lf 1008893184392658974) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412305) (lf 5460866824533992112136) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506789224625) (lf 7674647265562168016932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 303125) (lf 864785691555921964) (lf 303125) (lf 303125)) (node (lf 2023647) (lf 90169349013516) (lf 2023647) (lf 2023647)) (node (lf 17248952513) (lf 882802288551755824) (lf 17248952513) (lf 17248952513))) (node (node (lf 999903581552459926) (lf 7822257235954015617040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341815) (lf 8855364996966898057270) (lf 4228341815) (lf 4228341815)) (node (lf 1876131) (lf 765690006005432334) (lf 1876131) (lf 1876131)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 107212584632344) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 1080947480969445400) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 15570985064) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 129754318340146) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863667727) (lf 109964249595950) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605713) (lf 837761893560336424) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353743) (lf 114358336749576) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007253) (lf 8560226089090658467876) (lf 2007253) (lf 2007253))) (node (node (lf 3691241495) (lf 684626311284719632) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161174) (lf 8855392013067104190508) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 8707601870102859120652) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 8781713125362212110384) (lf 3293455) (lf 3293455))) (node (node (lf 1026915284316102818) (lf 1080943082922934288) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105565935550622) (lf 8855392020763685584954) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 90169885884436) (lf 6778560549) (lf 6778560549)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 7379454317788934766616) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 1080973869248512072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 878304192522305566) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723173) (lf 819741997224280094) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 116010288382000) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 17181573200) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 1080971125167358006) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607889) (lf 927833887450169384) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632900) (lf 8707628889501600137224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864818904) (lf 7674638261661448142890) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 972861642219094152) (lf 756683905322778640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665770) (lf 927851479636181038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 1062926485121630220) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 1044942872669356092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 927825091356901400) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 122604673794056) (lf 15503777927) (lf 15503777927)) (node (lf 16175145129) (lf 17181212708) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403029131) (lf 107213658374184) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693907596) (lf 8264979101420431556638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297806) (lf 17181597756) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 8560054952304818077732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844559503) (lf 927848738507571264) (lf 114910844559503) (lf 114910844559503)) (node (lf 417829) (lf 819749695282135084) (lf 417829) (lf 417829)) (node (lf 974919) (lf 8707745983091911983112) (lf 974919) (lf 974919)) (node (lf 17181868268) (lf 8560172049193664806954) (lf 17181868268) (lf 17181868268))) (node (node (lf 1261716) (lf 864770297587679248) (lf 1261716) (lf 1261716)) (node (lf 1423172670715281452) (lf 7379562420672666271798) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 193520556769360) (lf 104463134605326) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277117) (lf 8707800059272789360708) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221798021) (lf 864780748316999696) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1071979316391034894) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 134151828045866) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 107213927055404) (lf 11610988683) (lf 11610988683)) (node (lf 35737416622125) (lf 8855446048566051340318) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388905489) (lf 1152998479547695112) (lf 44535388905489) (lf 44535388905489)) (node (lf 8892402629997261095088) (lf 855774093315112996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 123156241842252) (lf 1220629) (lf 1220629)) (node (lf 7852236837) (lf 8855301941074556616748) (lf 7852236837) (lf 7852236837)) (node (lf 2023575) (lf 9395732492) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 1098975073886765104) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 7600923328666862616592) (lf 303139) (lf 303139)) (node (lf 34638307647519) (lf 864793388137316410) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 882783596854083598) (lf 1892515) (lf 1892515)) (lf 3359055))) (node (node (node (lf 40133852209157) (lf 878307490654584856) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538393350187) (lf 8855392002071987912728) (lf 33538393350187) (lf 33538393350187)) (node (lf 7181279307) (lf 1004393987374891044) (lf 7181279307) (lf 7181279307)) (node (lf 7584210991) (lf 13959299132) (lf 7584210991) (lf 7584210991))) (node (node (lf 87420906365063) (lf 116561319460910) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446953) (lf 927833887449923624) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085524113) (lf 17180983304) (lf 123709085524113) (lf 123709085524113)) (node (lf 974963) (lf 8781695104366632828964) (lf 974963) (lf 974963))) (node (node (lf 12282175639) (lf 7379382255796850196496) (lf 12282175639) (lf 12282175639)) (node (lf 450601) (lf 100060658843694) (lf 450601) (lf 450601)) (node (lf 1777865) (lf 1153012773467504652) (lf 1777865) (lf 1777865)) (node (lf 3375385) (lf 936846584397135922) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 8855391997673941401616) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260913) (lf 7822320312737077985344) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 6715389545532692463640) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276696404162) (lf 8855446071655795523656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 1098959680723976212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261177481) (lf 89620801486878) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292645) (lf 1008893184392413214) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322785372643846045710) (lf 950373882396278832) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856716849) (lf 17181802604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398541) (lf 102265520750650) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080969475564863632) (lf 8265096200508301541416) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102762974726246480931749908) (lf 8560081958509419560968) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 8707664936990316838954) (lf 2056427) (lf 2056427))) (node (node (lf 2080595987) (lf 7822176171160722800656) (lf 2080595987) (lf 2080595987)) (node (lf 105015911211163) (lf 123151745384494) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021966727823514) (lf 1153025967607234572) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3244331) (lf 1062963868517138492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 14966423564) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 114360350015526) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 900827139132686376) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 7600923336363444011038) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 1004417079266902084) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 792723698397610020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114910844559497) (lf 1008913531800387648) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094058517) (lf 8855256905078282829868) (lf 4094058517) (lf 4094058517)) (node (lf 1777875) (lf 1153049057083326472) (lf 1777875) (lf 1777875)) (node (lf 210014640652350) (lf 8781587021274110623786) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302559) (lf 1008885487811018768) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 8855301946572114755638) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589668560) (lf 134149948997646) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 8781695128555888640080) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 954852740864573456) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 8265006119719660945432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 14966620196) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 114361021104176) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774698310208405636) (lf 954870334929666092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189333009) (lf 7084324435803647606824) (lf 26941189333009) (lf 26941189333009)) (node (lf 62128917192777) (lf 7674512142180183867400) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 1071946878650122276) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 3691405351) (lf 8265042159511796252716) (lf 3691405351) (lf 3691405351)) (node (lf 5973385289) (lf 127552744914956) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 8560172052492199690288) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 900799095412162576) (lf 1368227) (lf 1368227)) (node (lf 106115691405495) (lf 8855301948771138011194) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990851) (lf 1071934784022216718) (lf 1990851) (lf 1990851)) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 927848735823216664) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 7084306415907579953182) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 116009483075620) (lf 15772246155) (lf 15772246155)) (node (lf 7449731119) (lf 16375513148) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124955783) (lf 837769597188259894) (lf 113810124955783) (lf 113810124955783)) (node (lf 91882494582086001678942224) (lf 7084369471799921393704) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229322158224) (lf 738665109706276872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 1153055656032239652) (lf 2023655) (lf 2023655))) (node (node (lf 12282224791) (lf 8264825971336519286800) (lf 12282224791) (lf 12282224791)) (node (lf 3691323417) (lf 1080963973643681838) (lf 3691323417) (lf 3691323417)) (node (lf 1007709) (lf 7674611223571009454092) (lf 1007709) (lf 1007709)) (node (lf 3440927) (lf 8707718984583891894322) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 6862900447727854010392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744817) (lf 954868679756578880) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547845) (lf 6493992585651732906004) (lf 16443547845) (lf 16443547845)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 7600833261072361553944) (lf 3288670245) (lf 3288670245)) (node (lf 1026937276495052932) (lf 1008922871206674508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145191) (lf 96768029491236) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379454313395251101828) (lf 1008893184392323102) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7379517371482252951582) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 140752455073840) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454063665) (lf 747687702123823140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605750796) (lf 1008908582051905594) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3959873587) (lf 837764092583591980) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 1044909887320457224) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249034485) (lf 936842186350624810) (lf 17249034485) (lf 17249034485))) (node (node (lf 1269899) (lf 6862963493724590800912) (lf 1269899) (lf 1269899)) (node (lf 1126004372998078634) (lf 1008922871206674478) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843423) (lf 1153049057351761932) (lf 1843423) (lf 1843423)) (node (lf 3359023) (lf 1071984262045827132) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 734170311808974864) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 8855256894083166552088) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 1004399483322499084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 96768432144426) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 94568939110444) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 7600959365160463040542) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 140753059438696) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347153) (lf 9002803831672416895012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936845489248256136) (lf 927851485340483656) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852154901) (lf 7822257251347178405932) (lf 7852154901) (lf 7852154901)) (node (lf 1728711) (lf 1152999579327774732) (lf 1728711) (lf 1728711)) (node (lf 2105537) (lf 1153051258388316202) (lf 2105537) (lf 2105537))) (node (node (lf 1288063580368977934) (lf 7822239221555506102288) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592303) (lf 8855337975369133785142) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1153011674090078222) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 8781713156148537688168) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 13355786375) (lf 13355786375)) (node (lf 129204227498123) (lf 8265042148516679974936) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443769540) (lf 14966718512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 134152230699056) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789811215) (lf 107214597963822) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688721) (lf 7822194198753371848744) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 96766150443016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852564565) (lf 9002866882067200196644) (lf 7852564565) (lf 7852564565))) (node (node (lf 954846693886673028) (lf 1080987066810892384) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322675) (lf 7822347323339725979692) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 6493992581253686394892) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 9002947953457562779696) (lf 3178765) (lf 3178765))) (node (node (lf 3020234789) (lf 8855337954478412857360) (lf 3020234789) (lf 3020234789)) (node (lf 864796144299327646) (lf 954865381221695546) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 8781587005880947834894) (lf 7047258181) (lf 7047258181)) (lf 3539285))) (node (node (node (lf 92918464454791) (lf 1080953530968047640) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 774706000413687838) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 1062965521542905892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796814) (lf 114362363281476) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394321764490) (lf 900827140072210486) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 97318390276241) (lf 7379562412976084877352) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898621072) (lf 1153011673687425032) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17249001705) (lf 882796790993616934) (lf 17249001705) (lf 17249001705))) (node (node (lf 1677910025) (lf 6715326490739862650896) (lf 1677910025) (lf 1677910025)) (node (lf 4362412057) (lf 1008908577555300398) (lf 4362412057) (lf 4362412057)) (node (lf 614427) (lf 7674638245168773726220) (lf 614427) (lf 614427)) (node (lf 3178789) (lf 1153035865762168882) (lf 3178789) (lf 3178789))) (node (node (lf 819747502366670982) (lf 7600770210677578252312) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1597507) (lf 8265069192104676802624) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 7674584206371291693076) (lf 7449944167) (lf 7449944167)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 756688303369289752) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 927851479636213832) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 801722101559345172) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432581) (lf 107212987285534) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477755949) (lf 7822194193255813709854) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114897932) (lf 1004399485067329574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877774) (lf 129756331606096) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 26939175854093) (lf 1008906383028650038) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751733905) (lf 900812289551695912) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 7231889363602151653384) (lf 1728659) (lf 1728659)) (node (lf 140753999134936) (lf 7231979452087373643814) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 84122707067016) (lf 8264852992934283558928) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638576115755) (lf 954868679756480558) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 882782497342455820) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 1098982770468175932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 864774695634190360) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 1004392885984198664) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 127554355527716) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885787659) (lf 774711505823563816) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 7379535385880762466334) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 129756532932668) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363565) (lf 765702100633337892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114908697059469) (lf 900827140743299136) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 1008900880973807660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 8560145008904202862600) (lf 729111) (lf 729111)) (node (lf 17181917428) (lf 8707718980185845383210) (lf 17181917428) (lf 17181917428))) (node (node (lf 12550627467) (lf 8855211853688846254096) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 7822257256844736544822) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401323098192) (lf 90169483231246) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391803) (lf 140753863868476) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 878301992559493136) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 7822257240352062128152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 14161133582) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 127554758180906) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 864785697394393132) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 8265069173412979130398) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434513) (lf 76974940848136) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419117745) (lf 8707664933691781955620) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 113262784528460) (lf 12013707411) (lf 12013707411)) (node (lf 958501) (lf 7600923344060025405484) (lf 958501) (lf 958501)) (node (lf 1826967) (lf 91268860657676) (lf 1826967) (lf 1826967)) (node (lf 17248821441) (lf 936845484885508144) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552459918) (lf 8264979093723850162192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576082975) (lf 8855392018564662329398) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 792711603769704462) (lf 1925351) (lf 1925351)) (lf 3490121))) (node (node (node (lf 13356032135) (lf 837759151089598488) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 8265069170114444247064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443753096) (lf 15571083368) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080994218402152620) (lf 134152364916786) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81605370723237347941498886) (lf 13086851118) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62126769446957) (lf 864783491727212584) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573265) (lf 127552476479496) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547861) (lf 8707800041680603316260) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 6715299469142098378768) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 8855446056262632734764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 9002749775282748817420) (lf 15101272265) (lf 15101272265)) (node (lf 3375377) (lf 1153051258790969392) (lf 3375377) (lf 3375377))) (node (node (lf 8412490009117514285188) (lf 8265069165716397735952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015844192414) (lf 8855446063959214129210) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906709733) (lf 93468420816916) (lf 15906709733) (lf 15906709733)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 8264898033328603856920) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 7822347338732888768584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1153019371074240532) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 864780749256523806) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 837756396002197534) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 122607358148656) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946225) (lf 129757942218856) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44533509398543) (lf 864793393975787578) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446778294416) (lf 954855485617045544) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762089264516544363790356) (lf 792708305234821128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 8707655929791062081578) (lf 2056315) (lf 2056315))) (node (node (lf 118757524684936) (lf 7084306408210998558736) (lf 118757524684936) (lf 118757524684936)) (node (lf 94905178124558541550665754) (lf 954873077803057198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 1071933684510588940) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 1071964470836232252) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 954846689523777560) (lf 7046766601) (lf 7046766601)) (node (lf 1646665) (lf 140751649439752) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 93469628776486) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476770955) (lf 878301994170105896) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 8855274911780210950174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125265038) (lf 17181696060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074417) (lf 8707628904894762926116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97316510998665) (lf 954868685058244672) (lf 97316510998665) (lf 97316510998665)) (node (lf 417813) (lf 7600878308063751618604) (lf 417813) (lf 417813)) (node (lf 581655) (lf 8781532959386884407304) (lf 581655) (lf 581655)) (node (lf 210014909153390) (lf 8707746001783609655338) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 1261708) (lf 900799095143514128) (lf 1261708) (lf 1261708)) (node (lf 1564735) (lf 864791189114060854) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909264) (lf 114358739402766) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 878307490117713936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 864774696439644184) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 140751649488910) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 17181261866) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 927836092177694764) (lf 9731940485) (lf 9731940485)) (node (lf 26941189365777) (lf 774711497971826728) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 78074452492296) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107209818288) (lf 936838887815741476) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5704458261) (lf 123158389325900) (lf 5704458261) (lf 5704458261)) (node (lf 7852236821) (lf 900814488574951468) (lf 7852236821) (lf 7852236821)) (node (lf 9076798002143725928598) (lf 104463000387596) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293443) (lf 140749300006960) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 7822284257551779889168) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 7600923351756606799930) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 936826793187835918) (lf 1990891) (lf 1990891)) (lf 3408207))) (node (node (node (lf 22541666230281) (lf 900827138058944536) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131661) (lf 8855446045267516456984) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996939) (lf 950356289404665892) (lf 5167996939) (lf 5167996939)) (node (lf 62129856700463) (lf 15570108476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113809185431687) (lf 123158389325870) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695639569) (lf 954855485616799784) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178546321) (lf 6125057697579801018376) (lf 132505178546321) (lf 132505178546321)) (node (lf 974951) (lf 1153049058962374692) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 684626313297985552) (lf 10671546515) (lf 10671546515)) (node (lf 450585) (lf 927841584031383598) (lf 450585) (lf 450585)) (node (lf 14564270233) (lf 6494019602851450667020) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 1062947375842558002) (lf 3424537) (lf 3424537))) (node (node (lf 88858040197222780681601030) (lf 8855446040869469945872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592305) (lf 8265042170506912530496) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 6862963498122637312024) (lf 2751782921) (lf 2751782921)) (node (lf 954873085387358340) (lf 954876376337989708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282160193960349040712) (lf 140747420958740) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110512261243017) (lf 107212987531294) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292621) (lf 1080950779504082974) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 1044957720908464176) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695761) (lf 17181818990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398537) (lf 107214866579514) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564830864) (lf 8855392010868080934952) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 134704738771141) (lf 1153018270757289992) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 8781451913285289263146) (lf 2056379) (lf 2056379))) (node (node (lf 3959676955) (lf 8264898028930557345808) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610987) (lf 954876376337989678) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 7674728317161321299980) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 1071971067906097212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 7379517368183718068248) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 950349690724188172) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 127554489745446) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 107213658619944) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060971) (lf 7822284265248361283614) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 1071972723750453328) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347177) (lf 7674638258362913259556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 792713258540826760) (lf 1080969474624847936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7852236851) (lf 7084387488397454164012) (lf 7852236851) (lf 7852236851)) (node (lf 1777863) (lf 1153051256106614792) (lf 1777863) (lf 1777863)) (node (lf 1720442135784570942) (lf 1153035865225297962) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1288046537603203086) (lf 1080943082922688528) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592315) (lf 7600959378354602573878) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564909264) (lf 17181032462) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3547567) (lf 1153049061915164752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 954870333050617872) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 8855301930079440338968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 14161362986) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 127555160834096) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 7379472340983537303592) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750363153) (lf 90169080578056) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 1098968476816998436) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295441557) (lf 1080977173353726030) (lf 14295441557) (lf 14295441557)) (node (lf 4228309031) (lf 927836086473424940) (lf 4228309031) (lf 4228309031)) (node (lf 5973385241) (lf 129751768203276) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 8560226095687728234544) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 7600959357463881646096) (lf 1400995) (lf 1400995)) (node (lf 106115691405471) (lf 7600959380553625829434) (lf 106115691405471) (lf 106115691405471)) (node (lf 1597603) (lf 140747018305550) (lf 1597603) (lf 1597603)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 954870333587488792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 7600815249972386922526) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053955576127045770) (lf 122606552842276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110620845065368920025317422) (lf 2097212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 711647915559436422) (lf 878304194132918326) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91882494649641645491191824) (lf 8855256902879259574312) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080978823360086160) (lf 7231862342004387381256) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023607) (lf 792724797909237798) (lf 2023607) (lf 2023607))) (node (node (lf 12282159239) (lf 8855121781696298680336) (lf 12282159239) (lf 12282159239)) (node (lf 532521) (lf 864793387331960878) (lf 532521) (lf 532521)) (node (lf 761883) (lf 8707628891700623392780) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 9002866889763781591090) (lf 3473695) (lf 3473695))) (node (node (lf 100616656707719) (lf 7084261376612771282968) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953567408) (lf 1008911876090331200) (lf 12953567408) (lf 12953567408)) (node (lf 16443547813) (lf 6567779561946705330196) (lf 16443547813) (lf 16443547813)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 7822194189957278826520) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 1080980466318344268) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 97867541135396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399558) (lf 1008895937332641822) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125901) (lf 819741998700740638) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858300559) (lf 122607492366386) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 8560036937906308562980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389090457605750792) (lf 1008913531397734458) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 864785690750468140) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098997070630109332) (lf 1062924286098374664) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249034477) (lf 1044928579018129450) (lf 17249034477) (lf 17249034477))) (node (node (lf 1532059) (lf 7084324422609508073488) (lf 1532059) (lf 1532059)) (node (lf 1126004372998078618) (lf 1080980466318344238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 1153051256375050252) (lf 1827023) (lf 1827023)) (node (lf 3178801) (lf 140753058463804) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 878285499884830736) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 7084387477402337886232) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 116007872462860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 11408998442) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 819749701120606252) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770743847) (lf 7822320294045380313118) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434569) (lf 140753327775852) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347121) (lf 1153018272636338212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 936845489248239752) (lf 927851487487967304) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 499749) (lf 8264979109117012951084) (lf 499749) (lf 499749)) (node (lf 2023635) (lf 81373255860236) (lf 2023635) (lf 2023635)) (node (lf 17248952545) (lf 801737494722134064) (lf 17248952545) (lf 17248952545))) (node (node (lf 10551816850382935736334) (lf 8264961079325340647440) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 954863182198439990) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 747675607495917582) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 1153051262549065832) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 774708756306296856) (lf 10134610055) (lf 10134610055)) (node (lf 837764100167843978) (lf 8855337958876459368472) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7969930299079227113608) (lf 1728572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177957) (lf 17181311024) (lf 16175177957) (lf 16175177957))) (node (node (lf 43433863553039) (lf 102265520603182) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416605737) (lf 8264916056523206393896) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573321) (lf 9127297032) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007283) (lf 7674728330355460833316) (lf 2007283) (lf 2007283))) (node (node (lf 1237015) (lf 1080987068958376032) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 8265069181109560524844) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 6567779557548658819084) (lf 15101272277) (lf 15101272277)) (node (lf 3195149) (lf 8707908134668730171440) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 927820693310636048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565935583414) (lf 1008908577555447866) (lf 105565935583414) (lf 105565935583414)) (node (lf 7047258149) (lf 1153035863346249742) (lf 7047258149) (lf 7047258149)) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 1080971123154092056) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 6715389548831227346974) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 1062972118612672548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436268774) (lf 127556503011396) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 927828394321764486) (lf 100066497495094) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030833321) (lf 864783492532666408) (lf 132503030833321) (lf 132503030833321)) (node (lf 696403) (lf 6494001586253917896712) (lf 696403) (lf 696403)) (node (lf 17248985321) (lf 936839987327369254) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677893641) (lf 6862900443329807499280) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 1080966172666970158) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 8707655913298387664908) (lf 1007643) (lf 1007643)) (node (lf 3195173) (lf 1153055656971763762) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981128999074) (lf 7822131139562495524888) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 565315) (lf 8855365002464456196160) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 6715371531134182948888) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 954873077803089992) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 7010564470111323176980) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454789) (lf 819744752982736926) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 8264916051025648255006) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1004417077522071594) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 130855843250256) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 1008913531129298998) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607913) (lf 7822320299542938452008) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 7674611221371986198536) (lf 1744981) (lf 1744981)) (node (lf 135256306680024) (lf 1153052357631524902) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 972861642219094152) (lf 8855148803294062952464) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 32439015923739) (lf 1008911876090232878) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728715) (lf 936825693676208140) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 140750239547452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 900803493190025240) (lf 3288670217) (lf 3288670217)) (node (lf 15503843527) (lf 1004399483054063624) (lf 15503843527) (lf 15503843527)) (node (lf 15638241449) (lf 129753378816036) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885804043) (lf 878296496611885096) (lf 2885804043) (lf 2885804043)) (node (lf 792728653582860428) (lf 837756397210255390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 129757338239036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 7231889378995314442276) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 97316511015049) (lf 105564055633984) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273685835922) (lf 6863008545114027376684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974931) (lf 1153025967338799112) (lf 974931) (lf 974931)) (node (lf 17181917420) (lf 1153025969620500522) (lf 17181917420) (lf 17181917420))) (node (node (lf 10403094669) (lf 819734300642885648) (lf 10403094669) (lf 10403094669)) (node (lf 4094124077) (lf 8264979114614571089974) (lf 4094124077) (lf 4094124077)) (node (lf 193520556802136) (lf 96766553096206) (lf 193520556802136) (lf 193520556802136)) (node (lf 3506491) (lf 7674728344649111994430) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 837759150552727568) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 8264979098121896673304) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 14966439950) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 129753781469226) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270329483268) (lf 878307491996762156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 8265096195010743402526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 630578718649188360) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445818464107210014928) (lf 9002812838871671652388) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 116559171977292) (lf 12013723795) (lf 12013723795)) (node (lf 958485) (lf 7822284272944942678060) (lf 958485) (lf 958485)) (node (lf 2023623) (lf 93467883945996) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 1044931877553012784) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552427150) (lf 7379562399781945344016) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 8855446061760190873654) (lf 4228341807) (lf 4228341807)) (node (lf 1990887) (lf 1153018271159943182) (lf 1990887) (lf 1990887)) (lf 3391821))) (node (node (node (lf 7305658333200028598407) (lf 878304192119652376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8855364980474223640600) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 15839518828) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 12751192124) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 113262784528430) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672337) (lf 900812289283047464) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 129751499767816) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443547861) (lf 1153035864822644772) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 6862873421732043227152) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220062870) (lf 837769590141796398) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843417) (lf 1153011673955860492) (lf 1843417) (lf 1843417)) (node (lf 3457297) (lf 1153052358302613552) (lf 3457297) (lf 3457297))) (node (node (lf 1026913085091496068) (lf 8855364976076177129488) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1581121) (lf 900825483691229248) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 97866467393556) (lf 16443580645) (lf 16443580645)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 8855193843688383250456) (lf 3288670247) (lf 3288670247)) (node (lf 125908377215173) (lf 8265069196502723313736) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 855765297222090772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001391241) (lf 878307491057238046) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 864777994169073694) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197523471) (lf 950363986791481392) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913489) (lf 130857453863016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175837705) (lf 878307492936286266) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080969475564863656) (lf 1008898681950797864) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632852) (lf 7231916385199915925512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 1153018273038991402) (lf 1007675) (lf 1007675))) (node (node (lf 118757524668552) (lf 7379454313390888255504) (lf 118757524668552) (lf 118757524668552)) (node (lf 94905178124558541550600218) (lf 1008916274136809518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 1098955282677465100) (lf 1663131) (lf 1663131)) (node (lf 3162411) (lf 140750642249788) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 1008889885857529880) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 140752454746120) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638012073) (lf 96768163708966) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624254603) (lf 864783498371137576) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693858444) (lf 7379562407478526738462) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092016033906830) (lf 1071972722542493758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363537) (lf 8781415881189735350308) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 114908697043081) (lf 954870336271843392) (lf 114908697043081) (lf 114908697043081)) (node (lf 958515) (lf 7822239236948668891180) (lf 958515) (lf 958515)) (node (lf 974871) (lf 8707800026287440527368) (lf 974871) (lf 974871)) (node (lf 210014909153342) (lf 8560226092389193351210) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 10335977612) (lf 927820693310390288) (lf 10335977612) (lf 10335977612)) (node (lf 35738356244535) (lf 7822284278442500816950) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062288) (lf 127552879132686) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375425) (lf 8707908145663846449220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 900827137522073616) (lf 1006706695) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 7600923333064909127704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 140752454795278) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 11811651632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11611021453) (lf 927848737165393964) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688749) (lf 6715389554328785485864) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 639585917903945736) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818463007429755056) (lf 1044925280483246116) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268876947) (lf 131954482479180) (lf 10268876947) (lf 10268876947)) (node (lf 7852040213) (lf 7600959372857044434988) (lf 7852040213) (lf 7852040213)) (node (lf 1777753) (lf 107761535320076) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7231979457584931782704) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 7822284280641524072506) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1044913185855340558) (lf 1925315) (lf 1925315)) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 89620398833688) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 6346436652957855711262) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 1004399484933111844) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 15838576700) (lf 7449960527) (lf 7449960527))) (node (node (lf 113810124972175) (lf 131952334995502) (lf 113810124972175) (lf 113810124972175)) (node (lf 62126769446929) (lf 1008898681950552104) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353681) (lf 6272631650169745866760) (lf 132506252353681) (lf 132506252353681)) (node (lf 974903) (lf 8781713118765142343716) (lf 974903) (lf 974903))) (node (node (lf 12282159251) (lf 7600743184681767469072) (lf 12282159251) (lf 12282159251)) (node (lf 4362526761) (lf 954863182198259758) (lf 4362526761) (lf 4362526761)) (node (lf 1777817) (lf 6567806579146423091212) (lf 1777817) (lf 1777817)) (node (lf 3359007) (lf 1098976173398392882) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952419553314) (lf 6346391613663047041048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575921) (lf 8855337980866691924032) (lf 4362575921) (lf 4362575921)) (node (lf 15906676933) (lf 134150351650836) (lf 15906676933) (lf 15906676933)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 7084324427007554584600) (lf 7046766631) (lf 7046766631)) (node (lf 1026930679425286276) (lf 1008919572671742028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040680) (lf 91270471270436) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 6198790635083801870468) (lf 927848736225869854) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 6863008537417445982238) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322920481182758518798) (lf 1062965522348212272) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722695729) (lf 17181868148) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035244958226898321416) (lf 927848738104918074) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8855301943827363070096) (lf 8855446054063609479208) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704470204565) (lf 882780298319200264) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 1153019372550635562) (lf 16846315707) (lf 16846315707))) (node (node (lf 1302683) (lf 8855193839290336739344) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 1008919572671741998) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 8560226075896518934540) (lf 6510321741) (lf 6510321741)) (node (lf 3326251) (lf 140751447654460) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 107213658325027) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 819738700165857304) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 1004392886252634124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 1008898686447255592) (lf 13624500363) (lf 13624500363)) (node (lf 26941189316623) (lf 8265006123018195828766) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1071979320820219984) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 8560081973902582349860) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936828446616682632) (lf 1080971125838446656) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3422855189) (lf 837764093791649836) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 78074720927756) (lf 2023641) (lf 2023641)) (node (lf 2105585) (lf 8707908131370195288106) (lf 2105585) (lf 2105585))) (node (node (lf 1288063580369010710) (lf 6863008529720864587792) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592311) (lf 7822320307239519846454) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 738668408241160206) (lf 876647) (lf 876647)) (node (lf 3195205) (lf 8781713142954398154832) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 7600959361861928157208) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013001) (lf 14966669354) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175177963) (lf 129754184122416) (lf 16175177963) (lf 16175177963))) (node (node (lf 43431850270731) (lf 1008913530458210348) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416622097) (lf 774711499985092648) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843385361) (lf 91268592222216) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 140748494700580) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 1008922877850550356) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 954857684640301100) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 17181016076) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 8707800048277673082928) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 7822320309438543102010) (lf 106115691372703) (lf 106115691372703)) (node (lf 8929278100447367282850) (lf 1153025967741452302) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597))) (node (node (node (lf 79791760605869319544422404) (lf 1008895936929988632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898317) (lf 8264898036627138740254) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 1004417077119418404) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090831) (lf 114361960628286) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600770206283894702214) (lf 864791194952532022) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91882494649641645491159056) (lf 7084387486198430908456) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670224) (lf 8560027915313891016712) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880247) (lf 8560081975002093977638) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 6346391609265000529936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532505) (lf 102259682132014) (lf 532505) (lf 532505)) (node (lf 1007699) (lf 1153014972490792972) (lf 1007699) (lf 1007699)) (node (lf 3490079) (lf 1153025970157371442) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 7379409281792660979736) (lf 127005875314855) (lf 127005875314855)) (node (lf 17181450430) (lf 1080969471202000960) (lf 17181450430) (lf 17181450430)) (node (lf 15369543845) (lf 738671706776043540) (lf 15369543845) (lf 15369543845)) (lf 3539297)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 8264916047727113371672) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 1080987063388209228) (lf 5302198343) (lf 5302198343)) (node (lf 15638257865) (lf 11006345252) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767399556) (lf 1008893184392585246) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 8264961087021922041886) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 1099000916571226162) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488242360368) (lf 8707610890496253411364) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605734408) (lf 1080966176089964602) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 837769598262853778) (lf 94563100639276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729171) (lf 1071931485487333384) (lf 729171) (lf 729171)) (node (lf 16846332141) (lf 1062942977796046890) (lf 16846332141) (lf 16846332141))) (node (node (lf 10671579283) (lf 7600833256674315042832) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998013082) (lf 1080987063388209198) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826975) (lf 1153052355886694412) (lf 1826975) (lf 1826975)) (node (lf 3211569) (lf 1071986461069115452) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 878288798419763216) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 7379535382582227583000) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 122604942229516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 104465013653546) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652990688889487364) (lf 878301994438541356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 8265042151815214858270) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523123217) (lf 140753327874156) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057660081) (lf 801730897652367396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 954873085252239432) (lf 1204243) (lf 1204243)) (node (lf 499733) (lf 8855274919476792344620) (lf 499733) (lf 499733)) (node (lf 1728663) (lf 6051198665889813790732) (lf 1728663) (lf 1728663)) (node (lf 17248952513) (lf 7674647272159237783600) (lf 17248952513) (lf 17248952513))) (node (node (lf 105014032031887) (lf 8855256889685120040976) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148527) (lf 1008906378532192310) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 7010510423617259749390) (lf 1990885) (lf 1990885)) (node (lf 3408201) (lf 1153052362060709992) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 878296495538143256) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204834) (lf 954846689524023320) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560226109437932765320) (lf 1826876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823917) (lf 11945869362) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789794827) (lf 107214866432046) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941055115281) (lf 8855211866882985787432) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595529) (lf 104462731952136) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662549) (lf 8560172045895129923620) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080579607) (lf 5829855753602429288464) (lf 2080579607) (lf 2080579607)) (node (lf 855784546461073558) (lf 8855364991469339918380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 738667308729532428) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 8781695110963702595632) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552453) (lf 954842291477512208) (lf 95119098552453) (lf 95119098552453)) (node (lf 864796144299327646) (lf 8265069188806141919290) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315693637) (lf 1153049057485979662) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 878294296917508126) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 6862963501421172195358) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 1099000915631702052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796814) (lf 129755526299716) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394254614662) (lf 107214598144054) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766673) (lf 7822284270745919422504) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 747672308961034248) (lf 1745107) (lf 1745107)) (node (lf 17248985305) (lf 1044926379994873894) (lf 17248985305) (lf 17248985305))) (node (node (lf 10330573011789929414664) (lf 7084261372214724771856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399027) (lf 900825483422728238) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696388744587329562) (lf 9002803818478277361676) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3227941) (lf 882809985133166652) (lf 3227941) (lf 3227941))) (node (node (lf 1035920284480454790) (lf 8264852997332330070040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 6567833605142233874452) (lf 7449927719) (lf 7449927719)) (lf 3178857))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 7084306412609045069848) (lf 2751782949) (lf 2751782949)) (node (lf 55530505183301) (lf 1008916274136842312) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 7674647256766074994708) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 878301993499017246) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124849165) (lf 8855211861385427648542) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 140752455024682) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946281) (lf 134154378182736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 1080963977066709046) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030800529) (lf 8265042157312772997160) (lf 132503030800529) (lf 132503030800529)) (node (lf 64327135043605) (lf 8560054936911655288840) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036632) (lf 792726996932493354) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 118757524684948) (lf 6346436645261274316816) (lf 118757524684948) (lf 118757524684948)) (node (lf 94902964506261946789871642) (lf 1080969471201902638) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056403) (lf 1044912086343712780) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 936856480001851452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 83567984361496) (lf 7046832169) (lf 7046832169)) (node (lf 13893165191) (lf 116007604027400) (lf 13893165191) (lf 13893165191)) (node (lf 16175145161) (lf 134151425392676) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 92369915854888) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907620) (lf 7822257243650597011486) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191291231262545068174) (lf 134155384815676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107185) (lf 7674611236765148987428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114908697059465) (lf 107215269232704) (lf 114908697059465) (lf 114908697059465)) (node (lf 499763) (lf 7084369473998944649260) (lf 499763) (lf 499763)) (node (lf 679959) (lf 7674728314962298044424) (lf 679959) (lf 679959)) (node (lf 16779215084) (lf 7674728333653995716650) (lf 16779215084) (lf 16779215084))) (node (node (lf 10335977612) (lf 837748699420803088) (lf 10335977612) (lf 10335977612)) (node (lf 4362575917) (lf 8855274924974350483510) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 9529950222) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522875) (lf 8560172060188781084734) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 878304191582781456) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957384) (lf 8855274908481676066840) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 1004417075643023374) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 130853293113386) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 94568939356204) (lf 9731940491) (lf 9731940491)) (node (lf 1450033) (lf 8855392005370522796062) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 7674476113383164837896) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107210014896) (lf 1153019372147982372) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013756563) (lf 116561319460940) (lf 12013756563) (lf 12013756563)) (node (lf 4093943829) (lf 8265006130714777223212) (lf 4093943829) (lf 4093943829)) (node (lf 1630359) (lf 96766418878476) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 1062946276330930224) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 864770298393133072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 7379562422871689527354) (lf 4228341791) (lf 4228341791)) (node (lf 1892547) (lf 8781451897892126474254) (lf 1892547) (lf 1892547)) (lf 3457357))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 8265096191712208519192) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 15973736558) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 13153894460) (lf 7584211023) (lf 7584211023))) (node (node (lf 113809185431691) (lf 116559171977262) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416572945) (lf 92364077383720) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353737) (lf 134149546344456) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 8707908128071660404772) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 7084234350616960499728) (lf 10268893319) (lf 10268893319)) (node (lf 532535) (lf 864791188308672558) (lf 532535) (lf 532535)) (node (lf 15101272217) (lf 747674507984289804) (lf 15101272217) (lf 15101272217)) (node (lf 3522833) (lf 855781789896507442) (lf 3522833) (lf 3522833))) (node (node (lf 1026915284114751620) (lf 8265096187314162008080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592317) (lf 7600959383852160712768) (lf 4362592317) (lf 4362592317)) (node (lf 15638241477) (lf 9932603412) (lf 15638241477) (lf 15638241477)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 774702701878804504) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 8855365006862502707272) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 936830091722719252) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 900827138461597726) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 900806791724908574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551622) (lf 1004407182319927344) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856913457) (lf 17181769832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361882121) (lf 900827140340645946) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080961228892078224) (lf 1080956277062467624) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974708232082422267924) (lf 7674638242969750470664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056435) (lf 801734196187250730) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 756683907336044560) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 116553870311470) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 140746884087820) (lf 2056347) (lf 2056347)) (node (lf 3195179) (lf 1044949469739221052) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 1080947480969199640) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 14161117196) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 11140562982) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 878307491728326696) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 864777994974527518) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 140751649882174) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 1153014974101405732) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 114910844559501) (lf 1008911880586788928) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094058533) (lf 8264961094718503436332) (lf 4094058533) (lf 4094058533)) (node (lf 12618104419557378146326) (lf 8707908112678497615880) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 210014909087806) (lf 8707800044979138199594) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 1212556) (lf 954842291477266448) (lf 1212556) (lf 1212556)) (node (lf 35738356244527) (lf 8265006136212335362102) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668568) (lf 130851414065166) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506497) (lf 8707908152260916215888) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 107212048007184) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 7822284261949826400280) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668906181) (lf 14161313828) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749317144620) (lf 104465416306736) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988677) (lf 954857689941966892) (lf 11610988677) (lf 11610988677)) (node (lf 35737416622121) (lf 6862963506918730334248) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418129) (lf 1152999579059339272) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 1062939679261163556) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 954876383787122766) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 114358605185036) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 7674728336952530599984) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 8855301925681393827856) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 8265006138411358617658) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1062927584633257998) (lf 1925283) (lf 1925283)) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 107212584878104) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 756691601904173086) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 1004400584444756004) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 15972810812) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955787) (lf 131954482479150) (lf 113810124955787) (lf 113810124955787)) (node (lf 91882494649641645491191848) (lf 1080956277062221864) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898670280) (lf 6493992579054663139336) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023667) (lf 1153051257985663012) (lf 2023667) (lf 2023667))) (node (node (lf 10671546503) (lf 7822104113566684741648) (lf 10671546503) (lf 10671546503)) (node (lf 4362526745) (lf 1008906378532012078) (lf 4362526745) (lf 4362526745)) (node (lf 761931) (lf 765688906493804556) (lf 761931) (lf 761931)) (node (lf 3408159) (lf 140749434224690) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 711652307095502872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702576) (lf 927847081589702720) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 17181081620) (lf 15906676901) (lf 15906676901)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 774702703892070424) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 1080977167783411788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 93469494558756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379382255801213173892) (lf 954870333990141982) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 7084369466302363254814) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920480632667160590) (lf 140751649767472) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722499121) (lf 6494001601647080685604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389073414974177288) (lf 954870335869190202) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 819749693805674540) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 936823494652952584) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846250171) (lf 882798990016872490) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269907) (lf 774698303832293392) (lf 1269907) (lf 1269907)) (node (lf 855786745484361882) (lf 1080977167783411758) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 8707800028486463782924) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 1062977062656868412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 13086605347) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 8264961083723387158552) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 950356287794053132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 17181229094) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 1008913530189774888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 8855301933377975222302) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 140752455336016) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057856689) (lf 8707655926492527198244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845489248256140) (lf 109964249628744) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7852154917) (lf 7600896322462261133356) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 639588116927201292) (lf 1777815) (lf 1777815)) (node (lf 2105569) (lf 8781713122063677227050) (lf 2105569) (lf 2105569))) (node (node (lf 1288063580369010702) (lf 7084369458605781860368) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738356146207) (lf 8265042165009354391606) (lf 35738356146207) (lf 35738356146207)) (node (lf 106994141370981130044981282) (lf 8560027918612425900046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 1153052360450097232) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 1080971122617221136) (lf 11208302727) (lf 11208302727)) (node (lf 129205167038635) (lf 7822320290746845429784) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 14161412144) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 130853695766576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603766799) (lf 100066497314862) (lf 25840603766799) (lf 25840603766799)) (node (lf 62126769446959) (lf 7600833269868454576168) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 93467615510536) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8707718976887310499876) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 1080980471888609364) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 1008900880974053420) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288921) (lf 6272631652368769122316) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 8781587024572645507120) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 8265042144118633463824) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 8265042167208377647162) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315726437) (lf 7674728318260832927758) (lf 7315726437) (lf 7315726437)) (lf 3473749))) (node (node (node (lf 84122371432583) (lf 1008913529116033048) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 8855193846986918133790) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162573) (lf 1044957720103157796) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058063) (lf 130854635290686) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927820697673220230) (lf 878307492667850806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106114751766697) (lf 8264979106917989695528) (lf 106114751766697) (lf 106114751766697)) (node (lf 8855446076609906933904) (lf 8707601867903835865096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 1153018272770555942) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 711647909048991760) (lf 1253401) (lf 1253401)) (node (lf 335897) (lf 954865381221548078) (lf 335897) (lf 335897)) (node (lf 1007691) (lf 792710504258076684) (lf 1007691) (lf 1007691)) (node (lf 3522847) (lf 8781587025672157134898) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 711652309108768792) (lf 127005875298439) (lf 127005875298439)) (node (lf 17181450416) (lf 7822347334334842257472) (lf 17181450416) (lf 17181450416)) (node (lf 1892455) (lf 7010501419716539875348) (lf 1892455) (lf 1892455)) (lf 3195235)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 819738698689396760) (lf 2751766537) (lf 2751766537)) (node (lf 13893181639) (lf 8855446074954330406990) (lf 13893181639) (lf 13893181639)) (node (lf 15638257833) (lf 104464611000356) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 1008913529518686238) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 8855256897381701435422) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 116012436029500) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312604388730732592) (lf 6494019616045590200356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 79724190736521) (lf 1080971125435793466) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 927836086473179180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729159) (lf 140746615652360) (lf 729159) (lf 729159)) (node (lf 17248985325) (lf 1071950177185005610) (lf 17248985325) (lf 17248985325))) (node (node (lf 10671579275) (lf 7822194185559232315408) (lf 10671579275) (lf 10671579275)) (node (lf 1126002723126591642) (lf 7084387493895012302902) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 6567707501054132387854) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 140753326932028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 89619861717008) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 837753098675372056) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 1062972117002059788) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 107763548586026) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 837764099630121004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 954849988058906654) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 140753462091886) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 7010564478907416199204) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422724115) (lf 1008916278633300040) (lf 3422724115) (lf 3422724115)) (node (lf 958525) (lf 7379562415175108132908) (lf 958525) (lf 958525)) (node (lf 1827015) (lf 7674512144379207122956) (lf 1827015) (lf 1827015)) (node (lf 17248952545) (lf 1153019372953288752) (lf 17248952545) (lf 17248952545))) (node (node (lf 999886538786652302) (lf 7084387473004291375120) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148511) (lf 1080963973643862070) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 8781397854696597929998) (lf 1876163) (lf 1876163)) (node (lf 3424585) (lf 1153052362329145452) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 89620398587928) (lf 13355835527) (lf 13355835527)) (node (lf 1053936882281627786) (lf 1008889885857775640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 14966833214) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177901) (lf 114361155321906) (lf 16175177901) (lf 16175177901))) (node (node (lf 43432789794823) (lf 107215269134382) (lf 43432789794823) (lf 43432789794823)) (node (lf 62125695672361) (lf 819747494782418984) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858284177) (lf 107761266884616) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007269) (lf 8707745998485074772004) (lf 2007269) (lf 2007269))) (node (node (lf 3691192343) (lf 6346364587667236257808) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161190) (lf 8265096202707324796972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777877) (lf 7674584201973245181964) (lf 1777877) (lf 1777877)) (node (lf 3293453) (lf 1153049059767681072) (lf 3293453) (lf 3293453))) (node (node (lf 774711505958748292) (lf 1008885487811264528) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105565935583390) (lf 8265096210403906191418) (lf 105565935583390) (lf 105565935583390)) (node (lf 7315693605) (lf 1153051256509267982) (lf 7315693605) (lf 7315693605)) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 774708756708950046) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 7084324430306089467934) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 140751649669156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957436268750) (lf 17181474884) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1187857) (lf 927848737836482614) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 8265006128515753967656) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (node (lf 1153056760913527000) (lf 1071947978161750054) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 84122774184073) (lf 7379409277394614468624) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399019) (lf 105558217064494) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827019) (lf 1153018271025725452) (lf 1827019) (lf 1827019)) (node (lf 3260709) (lf 1062953972912341052) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 8855148807692109463576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 8855392024062220468288) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 792714902304587796) (lf 16040927463) (lf 16040927463)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p26235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4204850430fa1f62b320efd10721722b6c84281df159a1bcc381855f15b23f4c3f4882b10521c04394872307ea0fdc35b870b0756428c18741df83be29b488390b921de2b6a0efd107032a43140ef510b8e1e1c8a883d10715a1442627284aaa20f441c1ba8a00a20f42142b687030de60d9c56651058de61c0a881c62121a21752880c52b02f943fe036817ca1fb101473c50d18caa1c443904fd78b3a0f4c7eb47f18f5a1ebc41587f30eda1fc486881b4a1f70d9c56850f9a14a057487bc7f5036a1dde3d98776a1eb39c41a18e1ca1e70f5c7eb50f1824e062a877c3cd0ee9077e84281df21db163c39141df959a228c87481a903562b3c86a803f06323dbc7bd81df21d70d2476350e58fda1dae410876aa1b31bc437785d48eeb421487290a9105220c441587f30fd21dd486c85731f9d438638690e11fc242a2874c7130e45439e3d687af10561fcc3b687f1036a15cc2d250e5a10a15ec2b88fcf218e4362841d0831051431e863876c8cfb127433e50e389fa146a86ccfd30b4a2b642a6855709fa4362870c1612131437e1f68e4ea1bb13f428b50db8fe61fc286cca0121af054c28d50d582860c72869c15d21310276211854a8137026c004809ca1a3148c2d250cf80da10e2864c14b0a1942c618c8f66a13f15b40c35085a1622b3c38686e115b2427c8428a6d078e064c84d90c915b5428e18490a315b94336334872ea10b1b8456c86d7213e16740ca9084a19716742b681651fd2062c0538053214143262a790c2a18f20ac3f450c58b3a0f540b881c0a18716943f490c1905642fe3b68829211d42f60418ff6a11715b484540e982de03a2072c19f01ca06fa858c19b0dc22b6484f86d7213642c285dc5690c4e1c1a85cc5990aca1d0a85bc7e9216b20ac41450b38dda0ed43965085a10a42c656d9095029206a2857c7e91fa542b60a981a8a1570cf40be50a98dda0f3439650a787ae05c47eb50a58aae1692851c72f0cd22b2a850c151029a009284fc593213916be2cc85aea13b2b6c84dc5992109424e2a984fb0b26424a84cc3b1032606d2849c14b21251d0e3a185ae8fa710f43dec7d3104e1ef284bc56d21191f5641087d4a12b13ec2a790938a1a42467f98fd2a11f3fac0da50858aca4212846c165030d422e0b48186a1131b6c36f85d4a10f1fcc3ba50858e6e16ba841c82b0f5942065658ad1037e03944c3809906160b542238c570a9541fe0b28fd688e311c42c850178b32405a0edc03503b541f62ae85188f0b01cc3c288230e9d182e30586090a95051e2e585cf028e0c8a83dc5cf0b86015c0fe50798bc6198a83bc63f01560a6c130507581661642839c63f04b920360ea880ca0e318dc16080a504a141be30282352091204602d854a8f5320443d4506d8bfe19ea835c0a5057a0942834c1d506aa07ea833c6f320cb15a43168704a0c702bc12f50618f1a1de282fc1d50d9e0c8282ec1d50da60c823dcc7e70f71416e4028778a0b30a4c055825aa0a31a1c82850578846009282ac0a30185414e0ea801506414146319864e9fff15742a54709808e3ffa380c7010a6a1c223c8c7910e9240523a2c745000d202632385908f37207c40442f58f360bd27e2c1cf1f8907960e785e903c9413e2f7904d839e079220cc3fd0831412e2ff862e8f3b1e74403504980ba07f23adc75b0f3b20943ce50478be607860e781e0a037073c80d480d828640923a6c74d1019201641187848f13073c02485f503c91d1e3c28747100a193a3a4c7490f111fee2db874d0ff5093e31a824ea08b18ec31e8590a0871b4c39342ef85de1e6e3c288230f3541062008590a07f1e6c17841e7839e17cc36781e7001a0c823c7c787104a1e3a818c22d039e40fc0f185b90b7640c281fc009001607f42e1825ea07b18fc12f503b839e002c0f3503983360e6a81bc1cf03cd40d61fe80490bea1052819c1cf0bd207823c6c8230f1940c60fe801304bd40be7fb81ac8ca7194c061902d90161d7e3f3875ea057157428d50298eba409e40f87b6a04b1b3c1915023839e077a810c1cf009217d40f1501f90121df640f877ca03b192405a8260a03717cc3678323001a079a80cc64504bd405e2ad85aca02b073402882bd03dd404e3b180fb90561db207cc0f9002603ea808c1d5032e066c191500f809e17ec0f7500d816a1642805c5d50cee198a804c0af0c7e098a3e0c81b0f81401e2cc856309d216b2074c0e91fd1401617682d5145d400e108820519e940062cc85650e7e16ba7f4c195037d113e2cd8fe88883113c220854a8e2f191c12f4463873e1c5c38a85d488bb118c299845c9fff0ff428a85f108313ff60e785f503cd190632186410b213fee23685910c8212b27fcc56b03113fde0cb819900493fd62b5818a9fe71fac7f8c8270fa502de0cf80b69fdf119c23e4fed88de12b27f5c52d0e593fa620f84aa9fcf1c4c39346818c8a098a33fc6810b8619fa7f2c56d03153f8e3968fe18eea1fcc418439984b6097c0c6c19b0c8e19242c84183831a14dc0c143978732163c1cb4fdf8bf218dc3394fdd8b8616e47edc0cd0cc53f6632c86610ba93f5e0d081c09fab024c22f4fd38a9e164c2d24fd1832a07027e7c16103693f3626b8fcb8aae16a27e4c595099a3f1e2ab85a0815302a405685909f8b01140f34fc382860c827e0c1c903b5) (q (ReplayFast.packedGroup 6 0x42562018405212a2cfa84ec667091d4256316845ca0e71b8486e506b8abe44c450a86e10a36055c1b58415164e1894828c6f30e09403e0a5850aa01742748955003829628527fdc41f08b1268e33284aa905700e401e8518904f05cc412c0590a9505b60b68024888b05a4222440d89fa1032411c63920150e660e983989043164c84a481f8b363fea40dc0411ff9204e16d89a2901f166c88441db8bc2076a403c5d720a1200e0e990728ff3072c83547f3841e400a3d9c217201d093e0e6824e83d7072c0f541ef839607ba0f6c1cb03d909460e68250849b07341264253839a094a204c3fb0811102e1fd840a8a1f13ec287450d89f61432284c4fb0a11144627d85108f4f1ecc3d347df8fe61f7a3e1c7f30f851d4e40f87528fc720943f147b5904a1ed23bdc8250ef51fde41288068f8f206c3e3476590361d92297c8210a5d1f7641387dc8f8b209c3e24797904e1e5a3f0c82b0fc11e8641587a08f3320ac3cc47ab8f56204a3f3c7ab10051eee3d587ba8ec31f9c3b047558fce1d523a2c8230e891f96411880e8b6f1fe42db47e38fee16da2bec7e50af91f863f0857c8fbb1f8c2be452f8fba14ba3efc7df0a5d420638681932101451e2fd81f1839607c28a2c38f04ba172c12d801b0645450e0ca81c182ca070286bc56d21ad441e2b59106a1ab075486a507f8b3a41fa83ec4fd20f91d0e2cc8742a0e30734838506383a6418a824c1d1209103a62ce80e89fd316747f4500983a64022812c1d520491c5e0e987169fdb166c7f6468183a61a02208c3fd0821105e1fe84168dab140436a41e3839e078a0ffc1d103fd08060e8820084b7074c12d45b18b3216c22d6c5990b5907f60e881fc83f707440fd41f983a207e228cc4fd0a3111ce200847288270ff4209441587fa1052253c59b094d16ce2cc85b284c7074c131425d83a60972130c1d304c1097e0e9825e8953166c25444a58b361292255c59b095512b62cd84ac86470754191432583aa0c92190c1d506410c760ea831c863f075418f4fc383aa3f0a89fc1691fc907162ce81c4837f16740df41c18b3a07020e1c59d038540ae1eb902aa0ef074c83b506f83a241ba80ec1d3203940c61489030a277023c2b6913f2276450606580c7227944fe0b38ff4a27b00948508163030944ee186813a89db1664276873b0b6144e601e8094a2071c0c38090850dde440a89bc149034d44c68988a14a26b02e408e41c78b3a071a7e8c59d1fa144ce333872ea2630ddc0ef512f8842152a896c59d01d2031c08f802502d63fa2895c1b3225315e42485127883e137c23051258ad21cd431386fea193155c36b86e1168a13ec2c990c8a2470394012451794fe2b6c28b8b32a243032c0ab81a6a23f06a40d58157029e44760638024a237166c20f854a81cb16740724447888e152a3dbc6510f371e6c3db51198dae1c0288bc16903111ef63de8436a22b05740da50bf897242fa889c7ad07dd4446388870f0ba9443e2c787268f7f20843df510d8cb619542ea510782ca023c0c250fb89622d5a414c82b10521cb2222c6f30ada394462b84451fc943ce38683c10dda1cb2861d0c321df148c2908fe2a1af1bcc38350c58172120228bc70d0a2d142e27d850a8a2f1cb41e28b1a881b145c2068662a17f107421d451b8abe146a854c405086d1d2e2658b40800f001c3f3874aa033074c80c50a7879a3f3a851c22b19f142760708b1a8ecf1ecc3b347c990561f224d1c2e905ce268a81ec1d3207916ae39d85aa8a3713f428d481990362062842c6f10c321bfa28dc6e10a3542061e38fe2a05716740b881a1038d1116222854a86bf15ec396435d86ba15241af4fe39fc606d256ec15302d215840c34adb8b3a429a56cd08307dd2b5e041807700492b5639e830907ed2b4e27e902a8f47209c3d14ad189f610142844acf806e03423edc82b0fb614ba566c57b215129b627e81530ac2146a2d5c59909ce158c2d547b18f661ec2500c82f0f9b206c3e6498782a2229605380d0861f42dc2d241dfa13a077c39c830e91470f3c866476d832a43122d0c55509a21682220c4fd21ad0c3e568830f14da0eec4c38a0102ba11042af856915b22b4c2c98fd30fd21fac41588270eda1f1484c81b5159e063c2bc81df210a1cd43898add03561c9c26880b90c96120456a477580da3382220c9871402155c1878a6d15a20eec3ba8acd1146229456b84410a7a05b40b98adb159e066c38981a9035600fc633c0a900492b6e38681932186165456a444195a20c3c53683bb130e110456bc1df0e6a2b742cd8ad70cce19fc633444183be1cd456e8775159a1bcc84287051402155c56d8acf0e1a064c85f90c31056164c3f48ad90b5213f428b84d108822b4a56dc19b0e2606ac0d48727007e178c331863d0b22140c27e8158930f0c3c53681df15a20eec3ba8acd114622940b48fe5211605240a98ad90b26425439a8add1596261c18a82ed067e3932565c03900ee3fdc85084a3818e06aa187cad10b3a0c3c0b88fe91fa243cc1d58acf15961c3456d8a010946157c2b48ad915a63f4c3f4882b10521cbc3388ad701da261c185809b05aa01b466c44a38b3a0c3c0b88fe90de6077c39a8acb15a22b74186866905ae315c72b854b094619fa56dc59d02e23fa43798195210a228c452856d1fca422c382803900a6) (ReplayFast.packedGroup 6 0x1c3486151a1808240da8cfcfe123111f5606c87d5092546763168706a337036408b5189832646228ccc1e3001207f28aec7bb0f05266e3148700918b17b420a48c3833e03bc0df415ba136056a0d9c16122b905e64cd81b282b7056c0bc856102a6060c415919302f2056c2b08153030620ac46188c500fe465e7fb90aca32b436c2d2519382a615848b1519182d2062a8c7c41f094946360b38184a31715dc2404b33a1b6169a238c1510ada2ccc59386df0a9214ec2a086f103164224888807d21423fdc238516b8086104a5a3c56d164e2d162a48186966715b45994b4181b206da59fc41d22952c9e2b686290e0d05e60bc8b3f168e2d1459381491682454e2c9854f098a1014891513b81d60092881d16b0a192cce39a9102964f2d140bc8b3f16822d1c2c9854f098a168c3f490b502b6422c5998b26a2633fdc0d450c9a18e168a84ac16501ca03a48504b33a2b243cc599500380ce060a18dc31b0da93d662fa841882f33d640bc4fcf82ca3fa27acc8c3118a189c39a870121761b6c36f86f12222175432a87249e7b3a04718820b1c412d262a4818a96371f343f74a7f82ca062a4cdc52b09211116259914a82f305e45a24315877e064c7e74179968e2d240bc899b09ae056c46188c51e7a022c049807f1fee077c18a82eb088a29fc0b281bf163613d407790a101a2069a58dc8c3118a3fdc0ad8b1b2142380605381aa888b2d240bc899b09ae056c7008c59088a2c9a79ecb4702f2266c0ad913f164e380453f81651fe938065a484d70b26153c2d18b43a14e1fa258dc15b211645647008b271666408c18c8eb31e7a0d3418f86db1eb128560b3913c8fab15e40d9474b883e13d20bccb4102b6023c89f8b2716921d2c2c9854f118623142d187e90fd642d47f887d50292142c0bc8b4309be425489d47d582b6023c0c147d38c72198a0bcc15b0cce1bb4879873116660eac1e6907f14fd056e84d81790fa6056c89887350c521b843804179968e2d140bc899b0faa13345a047d5a006164c3e985a30fda1f4c0ad91310e6a18a43ea47d3942a155c84d8b468dc71f34417873082b7426c0ad443b880a165c3e9850a82b72d1c0ad8b4902f2266c50a8b1b0dc210ec59f806d22a61efc3b5916e88772854898906706d62c9a0adcb45142a05e44cd843b0ad22cfc0368b4716922c6c2c985a30fea1d9c3f6876b2006056a21dcb4702f2266c50a8b491636164c2d187ed0ed61efc3f58ff10dc62cfc03690c9200610ea8c4c3c7222910ee286817d0876057c3079051164d1b8e5a48b471636164c2d187e901f642d43f58ff102f2285489890c90c5a419c3828b270a7615040af86e321e62ccc38991590356461e054803f01a146160218414a26f02e489b5173a2e620ba58dc4af02f2266c26b84d5168e440459f415b82fa2c6c0ad518381e23fa2880c5630b5910ee21e843b0a0e44028c0c1f50dee18328bfc03d012d4466316862508291f5650a85530faa4464286517d83361c4c8be515d8326457204ec7cd0ee5016e02d809ca2fb1c9439185910bd618f4331517b8a8a1c1a8bcc5770e5545de05480d0a14f03ec85a8acd959a429a8bac55b0b651fde31985d70c2e19443fb87fea2e71f342495171815e40628b7c55f0a361b840a490dd02fa100c320c52b0871128632084a108e545b620f84a6a24f036c6ec5085a10a444439147e3883a124230ac6150fc61ffa807c03d08252c6e069811b05b22c6a0bcc179095e403c5a090070b622cfc39d84c7169105b60b9816ca01f05e45a38b41098a2cfc2579131012245b431584b3168628542ab845d0806449c2ae8b45168216542d287eb1fe2403a7f9cff30a1145b65a381790e962d228b5cff10fd616928b2c4050a1611ec3e387d6a01703a409180c70196402a8a4c49514021cba891c50b1fe21fac2d147bd8b2e10143de850aa0d7032c0d74179a13605e2805cfe90a2f05ac0124179968e45ac50a85171f961fb43b5855702f2019c093815b02f905e68b28a150aae230c4629149168a055c0a78fcb0fda1dac1b58b27224629fc0bc815d02f905e646288c302ae053c50a85171f960dac593912314fe44c43f487c901f6157c0bc900b0dc241ac86e500b8abe137c31690671686145422f841b2015448e07481712245459628b9131118623148b28079010a04b48175165a2ca452650a85572262164c2d187eb1fe2143428586d70806452459f8405168145262b4862d2292117a8b5c1492006459628d8b4482b7056c0ae8fe914fd1b8e0c7819b032a2ccc53f83bf0369145e84d91651bd2145c3718b44a2cf050c72f46e3942a055c1b58b270de6459c371903722d3388419d8e68a2cf157c74390dd0e0a0d0c2f390371c4145968988a1502f605246708091010a145c5a2855f22c7146487190fd8be2105228bcb4722c643f42c98a150aae168c3f487ed216a1dac0be852d02be057428b8b26a2c72d1c2c98a150aae168c898806721fa1fac7f8850b212a2d0287ec505226228540bd8ce1010a024487e8b3ea2c31cec2d850fd9682104c87e515f8aca16b28aec70d077e3f8a8adc5db1f8145660cd81a8a2af168c7f9850c8b6f001c2db51558bce10527fec0491ff9454e3f685a8a2a303ec8a7c7e90b514536389839aa297119c24751498a8a1c12895c0470829442633483cb0e61))) (q (q (ReplayFast.packedGroup 6 0x4b461f68c98a59f31741f68c58a59b07f400c85d4a5971d7c05e41f783ee0d8a964c59323454b1e2ce8b73078e2a32962c3df06c14b0e02792b0a58316ec13152bf8466015c30381fca57b16741ef41f1809e07c295ac59b0b3a4ad207cc0ff01f14aae2cd859d01fe044c95552bb8d1e4ae62fc8616a56f014416192b0a56b047c07c52b380ae0092958c5fd03dd4abe0578680a36f169c2d4856f236d4ab63f48ae8a55703e462351b78a3e1242574c54f236d29be2cd859d14de036457452a98c2e1f9c3c552a78d0a19fa952c607209141868308250a54702bc02e80fc8b5f159c2d74c938ada1c1a63bc33d06823b4a0bfc17f19260884636417f8432089c63b417582fe05d2950c02d1f814a7e31f829520c54a762ef929b203e194291dc5f90bb648ec94d467d8c72181c352867ca53700c47e0475b889a40d205fc2f10eb602fa94cc6710e5d4a5e20e84b909213b0633584bf0925303e6078c090972305a703d2971c0e0d04760529786520cac6fc529589964a5225dc4b50976301a94ac4bf09a2300a607c4b3098a303a839c55f20e502de07780b6a33712dc8cd52938aaa12e42d152918aaa16a2866c70d219943de28f852b21ee168a247c4bf0cce427439585210a52168c58d848ea13b20bc41887cd21b6123c28f85a28dc7199c84e86ed0dc54a3e0a985610a32438c2f89121034e031c20a808f251b28540c2528b9aee3ac41458f46a513097413180ab05591896312870488a300f42f3845108293a8631f85ef0532198a74bc1530a31360640c87ee99f70aec46d4ceb8bda17c4394422999f60874108822919d533ee74b8223041633ea6b6cd6d1b023d2a74bce9719dd360675d82871afd35f675c82871af935b66b68ed504fa363a6b6c27b050235926adcd5b1b023c3c1438d6c9b0309bc1388d809ab73a8475e82751ab549d693a8eaf1aea0a1c7905275a4ea09d41378d64a4eb49d476a5287a50e3b2c1388d84a50f09d41378d5ea50b050c192526da50a49b46b782731ab949b613c926ca50b362476782711e394a0e9418275050e3aaa941cd7304de3582940cebf06fe3a8293fc2791f2149f6090812f094d49ee2f781e29e4b0e04792527992b6250425d8950a2af153c8ab52778ece1fd28ebc54f23ad49d66c782711e4149ce6a2826f1a8149c67658d8504fa3d0a937c24b1e4149b61458ea2a4d7010481152698496392a74bc2171d2d499e11c9022a4cb17bc7e252638bde0782930d261099a135c530526192e6132c4b5525f892649762b785a2a4b716542d1525981e203bc0125257820e36ca92ac6cd093a1b1a929c045009214625a1cb430b4947ee8fd87eaa3bb15748ee5251833606aa927c577091d49367ec8724a49711bc01252498c7a11ca923c55d08c10ac615882b91c8d491601f80430a3141ae0ab906aa48706540d552419fee447a8fac04123e948fe05380f6a47b3ff4121512d81da04dc09c80cb225948ee30b92398fce1e0a91bc4bf105148d63868828a46706840e140eb884e03ac253505b8bb63f0482d81ee9ed30e947b452138122484a918c0cd035d485e9189217066a0cc470e52319bca39741a38e1a9f8f431c7e351038b26440a88ec0cb223948be0b58fd6a45b05ac7e8522b8c2e48a603987551001489e24e84f4a44b119c24952238cbe1c92910c6670e61145e0b78516a13b131c233841d2139487e27185b0a43b065c0d4521b80da0e9466d5219832a06a290bcde7065e37826d8c1071b61485612d9210a0130a9480482aca42718ac275845ca423484490a92131e0e0a1c6b5521584ce09f413d8d6ea42709bc1388d76a42348447588d5904ea3a7a908d2111aae0a04751521184d609a46ae4175828205d2907c045241b17cc81b4a89a41a2a241e783c515292a2654483c716c948361e583c1079a2a2a905c00b00360562904c65f054d481e0238418a40b15c42d252038e6242dc2d152018b2e1432301c6030c02152a8ffc5930a1910ee263843aa3fb153c2a9855114b147ee3e28480a39b0e947b750eb8bca47327d1c1ab032a0f8a7bdc26f04f63c32778cef11ef643ac7b74f7b86660cdc76a4ef19de23dec7d14c9d993a329a8fcc65f01a147de37688299052168a64ecc7d066632728fac5ef054640da653ce71194e398a8f9c159007e06aa8f8c4050a1547be3678fc2a3db0e6c38b8396a3d7002c12f51e98e261c948f3839e994f0cbc7134c9d8692386a63ecc7d1cb9326e27085b098fb0cdc70e4c6f98de329c6398337193531be63e8c9d069231ba63ec333065e31f28f3c29b20794796389839ea3c715cc2b88fe29ef70cbc7bd51e1886639fa8efcd35199604346d251dd883e137423051db89ae169a8ecc09302d23fd283ec40f02ae41f28dcc6f3237120a641487e8a3af431c8db51d58ad2189c22c51658aa245928e9c6690e61474616c86690d39473e0578024a39b178c39451cb8e1a0f1439651c1a3821ca28e4d18903260f1c386876f0ee21e8c3b590ab82fa42ac8e3c32b07154716055825ea3872d0c7e951c18d6e1c028dfc03d083146f686d8fd2a3771fd43b3811aa3731d0485d51ab879e46aa8dbc5930b4546d616c91b381ae046a8d8c60f0d3946be2028f86a19b0f1486651ad879246ae06b81b8a35316441ce91a78c9202d412f51a5878606da8d1c193078e) (ReplayFast.packedGroup 6 0x4ed602980f2a767054c74b8183012600f48c953b1a16a1cc27acc0491eb14ebe209916b275b011c0d753ab880a290a9d4cceb08210e6e389819b07a20e6c79153a7832e0c929d2c0a701e54e8e0a18322a74317042e78662a73f11344158414a73b06942c8539ba16a44229ccc0b504c53ffe2118ffea72f1c7c64e539584f63bba9c9c63f04c1120e0e781d3054911fe23f856f0905455622591548737050c1cd539181ae0b6408c538f893616429c6c63f04c5495e67492571cb54e2e06c8490a713014c04a53879bd605ec6725385852644ea9c1c5f12703010c20c435786b20d5c2a5537f88ce12cc338937da13a1cc29bdc67101b648929bcc42308c14dde1cf87b324a14dd62f79036a27702ac06840e781ce44ea9b9c4af24954dc62dc904ca6df17cc826536d9e423c3413d8eaea6d70e9473953698b2a16929b3c3e307e54d9605d80d705960462883d095220d4d8e2598bfaa6bf06549af8fd0a6c303b47f4535f8386029c0b7535d920e2424012474b88be1d2c22e535b8bda481a7f9c4c5080a3fcc2d15359899a496a9abc4c513b14d5606b81b6a6a7108c99b438d874a092c1c6535180f61182206c55d08194d3e87c872ca69b1654852534b9f86417c2de85cb0cc61c9a9a4c14922b14d1e1e39234a68b15ec0db5343905606129a0c19b25b947ce3359224a317204c17081de9eff0ba417181de9ee315c48c54f6b829e055c0124f23a3e606a2788c199019206aa1c0cf111e463dc41c08f7e9e233dac78e837d1e213dae1c1837f1ed528561ff84ff0a9514de29b8a14884f109c2774b458a6a2d1299fc58f034d4cf60ea81d106c54cee1918362a673163c0d5533788c2116c99ac5e7083111062b08440a667014c01b80989ef33ccc7bc83811f29278e26784cb096a278a998c82d0f460e2a997c4fb0b2e1f72996c6670e622804912532b82d202340c54885910a221c012532982ce01fc0c244419d2e054c22085f1034e491420a53278ac6136c2d652df89c616b42998537094e16340df51f18b2e47c20b7c16f02820092966c1d125994a76145929c8877154421d47bd8aa21ef258fc63f163d4aae08392aaa58f4b7c9634c0fa52a303a25dc4bf097544263769108a2af164c8ab4c77868a31da8d6c1612359105e2f8841682eb01540ba40b788de02da933c03b24cd076e057825a839307240ed505983a64162891c54f0b26448a992c1651fad14662ad85188e87159c3a1524f8cce493c397530f87161e943d19087105a4c3a925c4ab0952109c92545a18b4213443f788190d3d3ffe27e8ffea6471644250c0b109414bce0d081bea52f119c94b448f8e1a123a86fc3e721bd4bc61df8fdb878623627d1c73907ed174e56a85d324a21c4c7ed87390e49174e56a85cd0ba2174c2e385bf0ada1ce497983f707ea4bc47d1812b031605941f1532181da12b298fc0b9035d4c76233848ea637156c86e5319880217341ff85c709c64c5298bc59b25fd3ec67d78f530d163ec298ac67b09494c4e33d84aca60f08e40f14fdb8b9a16fc7ed52f38b9a16fc98392f30e493bd6066865f1d3706ac2c7872499ff164c41447f389d64bda114c2291dea1fcc74d821b19fd4c461fe83ff0ad6117a987c193261b0f1c84741b58a5a06d2985c3050c52091a984c2fd07ed4c1e2c781a8a60b0c141fb530383ae49b4144928287230e442c853018e261c927eac56b07fa0ffc3158fd4a5ff100427f92fd83361c4c2c84b41878e2d0297dc4af23aa24ee97d84b3098a24ea97dc943097224da74bc5611d2d4be620084ff032a16428fdc5950966119c8fd8ae8a5ef0ff41ff808f0ad6116a8d7c4b1235d3bd61148d111d6a082477a51d587fa0ffc8ea52f5847631b2979d2310cc54bc62b686f30e060f440b490d7227e20341b182372599475e2b684ff07fe1bcc0b4854a9ff7475c0da4b1f852a198a540d03705ee413253cc927080a24b24cec4dd1ff5105e28a841687131b848744387871215ec1c349978b3616744cb8a8114f2036c4ba4997932e2c7c06b899c932f03844cb52efa16e43ca4cbc0d9132d43e62b8857b21f1430e2bc90c2a5db002400980d0a5d7010c974c5ed083132864e68bf309922faa63acc75190a09bc6504c87990e09bc65551998b36166427a4c7b80ce0472624c605045a17a48cc4c3f84b609740058c54987b03843388c48986b31ec61e8c35051230fa8f3c1d503a60e7a3d9c0ab23cd072e0e587b2a4f7074c13085cd0049322e020927a98ab16ec0f14c5198aa3142639c0ab04b5315662c826718a931b62f4804103c531966288c6504fe316261ccc6d187230f413d8c3498db322c636828118e5322e13e8287191522d645b88b515ad4b9e0c99114994b17a411e803b03c531ee63d828b050e3292972c5c30cc531ee639828d18f54b469688caaa5c7036462252e18c6a094296fc59d184a0f3c1e28aa0a5bb03340d54c8380ba07e2612c3b918492e5e2cd859d13662a4c06c8b9698d318cc3284c258b3a0ecc1dd8a8a984700e404c417f82fe0864103821f184905fe0bf820318da08341128c692446308a612c20302fe320c9118c24a5b7015c0fe52d980ae07e2911c0570c0a07f2539c581244529be537859b0b3a036c06b8a7283671bb40d952d78aaa2fa296ac37b07bd4b4e1dd83b507662a52965d2cb0f01)) (q (ReplayFast.packedGroup 6 0x191e3238260a3830fdc17f83f523824c049dd545ba43205940a8949ea4470f449114f6986323da2a15c1830316054429e854302ce50aa9bbc19b26ed2a060e7945b15014be62ce92f883b30e9418c81d91d794eee91183e2a3830fdc8e08ad507ea1c7435b8c9321ae152429d8541168a05448bb949f2775528e84a9218a9431f2485a8492a93f065492188a5037d188637886ef0baa422431053cfa16a1f2433893cf0e55527680c801303f9526e2b68702a93300ec0f2405180a20ad40f7528b9c32089c71141c3832a070a767cecf251609ec13e8d88a5173b3c6bd828725153b3e144828b04fe35da6aececf1aba3564146928a9abb0a0c6ae4ecf9d6e35841408ecea92f08641108e52a92b191c12e5493832a4b72a10c595099a169a8e9c3b923a546b62699420a193133486491aca45f06541e9922f22b245e6791924302ae4d7a249c495092614a48bc52df81da4b7aa48c547037d15ee0dc81b70a5614b42bc857b092e2804399548f8fd2507aa46c0290bae11e4a45c4330811522614c9374a90f2ccc884548581fe509c5f584d51801488e2b68169227e422c37990d7220a203411f922306c5520e31f90629faf06542ce83d31fae14f48d4c713235152068ec81dea8ff064c1d881b6a87f0eeca1f547d82d251b6379933ca1df064c38690ef0b5150fe85a80fb28d9509639a90baa83f06e40db8523283d1f563e480fb0fa9497e3b9925f27331f3428f8494a6670eec994c4c1013b50fc3f4809ca2a3454497344a18b1a12828ffc54f23fd1bd62a7942486371bd418d51f18aa247c2963c11f266530962b59328968f309496346498c924e62238c471168d22d604688b4a48341ac920525d80da42aa5a0c3c7032603642608b40a1ef187437f4b41968243dc92e54718aaa51c28e3c3a5238d51ee2948732a8e3134c06c9470a8c7157ca31547980ce18b422f5345879e4d12a31c7390dc244128bdc53322f54c360c990b501f61c3498654478776199c0da538b82c2511a9a2c0fb268a518a04ec0d9098251a42d485730ade147c0db809d27154d1606b9344a8ef054c28d54758a9e0cf419f91029eff3dfc3fa5473a14e517aa38c41d24b9478e291852123c543061dd90c0a8df1304a1f546d836e06e42bd8feaa8d7134c94854698982169ca1f87e8a8cf15542a78c0aa40b052c8ab41b581f642d439787310af606d2873c3bb0f5a1ebc87390b521b648147f554658552413c1525463a16a03ec1e78feb235535761428d5ca8c31bc4383545f8fd2169aa2ec02300220562a2dc0110ba92c164c8806d1609516630e8706a1cb43940be5457a41e499439354558e260e72a29c5030a020c82927c7310a52493aa28c6d71041513e58d8490a89b0f3c33490f90e5e20c4a25d0db210e42942b99114a893155c0ae83cd0dda2d0c87c85731fc5511e3768fe2a88b189c22e4b33966620c2a16c54f2859510e1e79298a883006400f83ff01e6129a310c6210e0150fe3e480fb01b244a60dc81b70a5644a2a1ec15d037150ee16a89bca79f12cc9e750c7a18e4d32a1cc14927b150de06e866f0b6d4f8e02093e29347034c4d14d2582023492a1ac0cd27b150ce1e18b9ea08313fc820543184ea3c32a17c4d70b5131ee05c8c7aa85b1b5c8ff53b1a7621fa2a15cff70b21509ea1389c509ae2fb2a14c1692589509e26984d1139d50962c98508a8470b8417381de8fab03643ea852b092946960c991a4a84301b408d525d8ee603ec3e687e924ba12420bcc4c10b2a168c3f480fb0f9205e2a0fc5730b4505e623380d902f1497e3b980fb0f9a1fa492f51a581ae4692a0ec425101d506e8fa93d8a5272c6c9494c678a7a059c63354198ce22e1aa0bc4250a9550567f081baa6ff16549bf536389964d8a5a4c5351691479e0cd91e6a82709cc71d54119c52081471b540f874e39ca20bc047082d50360f98064a697050c9a5540b89a216a2a04ce5b07da39caa03c7ab0f15501620e92910fd21f242225195a32a1eba9d5d3ab147d431e86392e6a80733a471482091c6d4f0606993c0a803360434e43eb841e4b0a1f3c3e707d639329ffcf6b15a5437e86f8e64a7fb07540e98396a7f701149b753f9883a12c421c53f7879e2df29fac58d0355204602f8810a6a3415c9a853f380a60092129c2c104a5315602080ab052e315412f5013a026046a9f8c2d50235462e2df80249eff1ec41f748139026462c7bf8994a7df064c5a053ed815211ca9f5c05d01e52cfe2588b3ea00b40144b082d712e54fa616b83eea3670b548d953e785da26926e2cd7f1a2604046e253e585da2e729f1c29722754f8616a82e715d94f7e1329176a7bb1c2487453db8bda10429ebc56b02a641f49948e9707fa4f5a7fcc16901263fe29ecc19b03594f5e7fb928ea7ab1cec2709174a7a711943ee50a9898e42a22d9c56309b616ca862c2a7054a192c86253d18c9211ca7f7c4b71fdd4f3e294914aa0af0ffc82b53cd8ec6046a9e5c0d705b21d8c08c53c9819205b29e3c2671da940368068398a65f119c99747858396013c3c253c595da0b240ef53c38dca198439353c189be113a8f9c4b501c247ca9dfc4b501c206ec04e91f28afb1f342be53bd80824dba413c1990b1205a499e8a15104e4282989c5c707fe17342009312a77749441f153b9895a1ab425353b7814e) (ReplayFast.packedGroup 6 0x20ac5e18bbf070a2ee420291c10b3e13e44de84cd275e39e22bec0bb16610e1641591c10ad61d0c54f9325211a2dc45d3870d02ca3fa40698bbf137a13342cf8bc30b2e13ec483890921aa2d1407780af178213d433f84670ce23cc49128f77070a15f25a2c14d02a215ac850905722e601fc27a93368e8720ac3a18bc290572efc8e089bd120e24240a993b30ac22bcc8e3859f099a20ac6128b44905726f45dc84f9105601bc67047438e862f142c992838e06468c5d352239e0e0fc479051c1920e24248e0921b8ada031c06591cd00ee2b5c8508163213d473629b818aa38f42e45e251c18356241c484858d0b1e065c0cc8ad70ada50aa80ad3d723250d760ea81d106b93c9e2ec948a8ff317f431b82bf297516d6402878d202a16d43fc4d059e4e10cc6824edb88663b6a8cbce391c9a09bc70c51838cbe1cd49804ff581263fd28b9c1672305407680e863f20ea09828b1c501064540a623d8687086d3b3e0b281be902750ec76742df9026056c16f8b0105ca262a16fc2dd05be273a058c0b101ed40366a3810119b1030e81480c29fbb0654446888b1fed3db60b388249d3f4fb42c84b6784f23a7a1dfcb73151a0efc5b34ca782d205941ec4c6782c6319a63ec6c3062106f60de938e9647426c5914a9183360e4c806473f8e7e16ba428c121037d1b463688b7907a21c0e42891588da30fc436882f726d62c8a368c6d116460e9438146d195da1b445b7870d07e2488c51683d515221bcc1d582fd05fe26c45ce806b25ce33a43bb809b250620cc2b493b50e5e1c1c332866708ae113c5ca46d18da20da457646d18da20c641bd834f0db60c7c1f882f7239a2c8a5a2d07d232d067e0cf81be93bb0f4c1ea83248e070fc473946d187e21b4459182f715da0ddc516922306d22dba368c3f10e0209943818b05168a27743688c7c968b31dc7088ca70da31b444f44b05847640ca381c3a521d22de2368c6cf0da20fc43818569171a526c516870106ee0dac5768b6f06060bdc11f83d113622c8c90d8b7893d3050c7e183d1064527761f889dd145a060c8458b4516de324c1b4823f15d927761d5837706d62bb45b782f707aa0f445918a9116f20e9438681932312379c3b787a3238d27567ee92509397177c145929a93830adc33949b982ca4bca395c67101b645cc39549af8f9242d48a585290e55267e379836090a700fc9af439b873645623f8c4cb0b4d0e361c691590fe2272c1c6885313030f444b7c73907e9214e3f889cb071a214639c8713260243a436d8fc326ed0f0e3868193078e4c3a1c6c9dd071a26e41e189c08f4b512c41890cc878727a44d787f1139653141e2896f0fe2272c86688310eda512c4c0438d93721fc44e59163135e26e44e087f113961c341e18193237227543a086f310a621441c6899f0cbe0bfc39487a512de05742ac92e70ede1dc43d1876b2156019c582930b03ea18a484487070d8e1b342b2867509e11e963f889cb0e8206c48e0438d8fe2272c38683c3032606c43a0838d0f4a421c97391c112dd279e38683c113cd26e64ee89b906d625ba4f3c319266243ca4eec7f113961ce44ee83f527760fda4eec56d02ca061c0c5803902ca214c428945b1fd2053478893f2932319c4233909d25311fc67b689dd21361fc44c889c093bb426c4f3859513b946568ca83eea99b14a424b406380c607f2a65c2d7075e0fbaa62d0b913cd439e2b385aca1bf52843f4499193ce53144ee899113d2132c86f85a693231bcc39a837506e625bc59389908fe353144ee89e70b2a0dd44b794c91302532c4f489af06be1c4c87383a70fe1439e1f782c90fe3267c32f87350e490d7e3d690e70fe242d4290835ea99727742ca84cb0b4e1fa40da8669135d53261eb9142a98f0f6c8a144718e6a11c2a62c3671371180639187010e06180488854c38e7253067b783291da952fe0b3807f1fe9458e3b68980a1df3e7c76a82731e41437e3f490b5219a26ba824d0ef261a1fa27b6c3b9135d20ae41591629d8b178c38043e787ce437a3c8c7910ff1382630290489bdb37b46f383451ce137b619e833f1bd92c16582807100d62752701c475086210226f9c2650cc51366344848909b10cd62f3938086630cc419a8e0306920cbc70443319be60cc476983391d790cc6198834b1d8937ce6f98df5066637ea701c3351c060cdc7084335869a0d1c19a8f6ca97b04146a352838026002c04a526da4da4a0c14682771aad1d863448c6881c7029483880e30ec21e4a3c5c78b0f2a52ee0f7800504a152e63f490b5219948fe029923ea96f1f147f8847c833b06740df4c2380a6308a64dc73b19354cb625a932ca96b26cc3a584f8a967347c2198f8ca963108422f54af803e004406854ad803a003c06854978be246124d9c5690aca13e2174c46d09590b9e17482e705d62e1a174c9b305d226a29e2c015003603da9a1c31d21aa05140c2528b854e1c9c7f3871104c549de93b811885b7525c945424da78a0b3c16d8b2283db09343c781eca317073c8c5904c82ab15840aa9342a26f1b3c18f447d880a47c489b847ca95706542ce949304b65254072853d201945e68a18195243248b48bc54a9809a00a40808072a94f175c2fd84350d26185a3c3c5d9039610243da8786a94b38741338e3aa7cf02bc1314ecfa7ce2dc26aececf1ab9)))) (q (q (ReplayFast.packedGroup 6 0x56c9b080e5238e03a40ca8491166e232c4668b5d0de62d143868b590742153c9b487e90fd61e843e28ff106721314a128b4c8673153c2ca91fb169a11f48a98ff30af20ce41c551fb8e6a13ac7ca4491896612443e487cd0fd220bc92d852126fe1cb43868b188923119c2598595244a1244338851f0a5248d458c51c781d206542ce871325fe456492891e7007e44749af850302862a441cf51c1a016490a59fc82f0f9a2cfa8dfc4af22bd46d63768bb8a3272f0c85750cf880a433a889d30d222543fe26190fea25342d43e486670986493a87fc3bb0927199c24980d90af52b6656c872ea1f7156487f50dfa4a648322a2c6270ada324c2a2870108b2118437086df237d432622b84f893d327a48f786ef29350f460b4836307a22032858ce3304423852842c0d928e251bca474f778de218643834f7182924c7a793c3cb07822c621b0c32306c139861e883f49c9316548644e43805e3c9a10dc21b1c2938fe28184fd0b123c8a71ad0730dc233ac8424e2b89ba463a6f5c1952486527c01f81a89bc7498c82387289a9b119c5ab4d43967e2d5a69dc4772539335e1d690b096972d2c25c90fa96972d442598b4a903718e4353866280eb464c03a864b2339079e2f3918480eb079c03a82770c9609946a2881b1ccd1e1e2fc86170ffa201415f81ca8c9b1b0c71441e780ea09b413b91930c9609948ce8d451c9a01040f38203047208ec1168cdb1cd638bc32682bd1b4e029c09080d08c9b17ec219802f0bba1e1c0e5864d2551079e325919303ce46723a8c2652045079e132926b1a8901d68c98e170c9601d40f38e3a8e8b09947fe41e7867e39220bdc26524cd04fe097831080eb0994823920f0be648348d08203004e012401d87511eee335c582822d02f639146f58e7d22523a2c9c38e35039a028c1fd85fb009e01d43a788050e8a07c409f834f03ce39820bdc2791bc638fc7218e2b086652340bd804f0f761d5c03a47518406099469d8f711aa635346618b05045a17746a88d43086617ec027817b00ea1d443ab87b50fce102432686169a8b437c6a48d4504ee354a8cece171c4a09dc70e5197808610545698418a0f341e48c9c289282541e6722826f1cd9339635b907899af339413c8cd6a2d700ec983515d8a8a1bfa8a4d1491c2e0a1c71d514984ea09c470e51299d1610cc73e51039c8609d473550dfa1be391413a8e6ca1bf0a3413c8e3aa11b4234861d0c321be0a041358e3aa1bf35241348d44a187423471c8d4704ea3932846d08d2186465c13494a4989f315c1338c4ea187423471c8e1704f638ea846d1f51fd73fac8468e4504d239b2846c28304da38ea7f6c6d306453fae71c8e5504ee39327bbcf77050a3f8e13c8e389eef39141358e549ee3351c6a9826d1a893cc60468fe4978b03a488e4bc3877606d25e0d1930825149e29385251fc5124e3bb88330ee61f3406c8667092514ee29d8fe111452efe416876f0e1a3fac84c4bb18f961dbc8944ba78ad21bcc8ce440b8bc2102c8ae81c896e31b847914b459ed6146a40fc81f23e12cc628b854a95e74d143b191b48ac3054c2b08188953f107425e8494947319c48a44a01a1be2ba22bbc577299926f616a83ee9213065485649079fd2006400f80f6905745cc07790a12431207e3e887c9167d204e500914a8afb06842c84541885610142648d4f22d639e229dc0d7079e06da29ac6030c5d12ae93b85a689030edc9aa438590261b9c1c28bb1120e24242408a9f077615045988bc30b263f4c8d187e9174e42d49a78a390a6a12ac4de4535a4364942255c38517620eec2a088130dce2cc45e18fd30fd242d49a78a39036a1994a1f80d30b26468c5d3819b0dde1bc42cf85450a7614d4483890901fe51a45e0881f09563fb484485d509f23f9c3118b450bda428403f845e890312042a0d09b1789120641588130dde1bc41c28bb1032a1b9c2a0853b120e24245df85950b4e1fa43f590b50f8a2bcc4de8f3116e20ee48e5872d174e15dc385859108da42242ea8fe70c9619842be84809e632efc1c28bb110261b9c5e08b7117730ee49bf4af390261b9c2a48fe91fa203b41d58bc126fe2dc2415c8130a922bcc4de8fe901da20aa579c4cd177d20ae5e084b3177d204e4158a9f070a2ec4483890915e605947988bb9213e42544094f31870a3cc4186949306253cc60b2856d070a241c4848187031642540a8814d00fa0c44788935c97732bcc2b6882b153e05947f4859d070a241c4848c570a96017c90c81651fd2450c85080a724a20f6a598d47715e520ae84d882b14722d145df83851762426c5e2882b147251dc5e1859323462e9c2a7814922061b5c7f3864b029a05447e987e9287e034c1dd8b3101724942598cfd30fd206d433287eb0f8a164c483890923f62cc49b98bc0968b2f14a3b8bc30b26468c8ac8ba6966312047b890c295e728e4415c38506ea2ec2239c64308e50e168e3817d153e2efc2ca928282fb05f4483890922f105f61c28a3921722f142ab83ab07a62e9c3868bbf0b2a20ac4de84cd10521b9c296817d243126462b4911a82fb2f145df89bd1f921fb43b58557029205f4033806d00d62ee4579856920ca18b4384874a9057241c074890921722f141e98bbf174e1c345b883ab0e862f040768fe902d6447492147438b2a12cc4c84385a38e) (q (ReplayFast.packedGroup 6 0x12e4956892c8a4f007c00c816514fe06fc09380f6892b1ddc41987730f9a199c1e3947b09290eb684d873f075a23940ec88d7092e1c3423381930b2e149a46bc8e512951cfe472837511ae426c43b43ad83b2239444f837510b21cfc4508019003e0044011859923ae22141d683e506f617342e3867907ba199c73b48e583b2239c47283fd11da41cc44b8fd30fd242d447f88a10766217a47fc7350e1a0ecc39686e7164e0dcc43e48ed8762076482491a3097e4bec2c988cc91cb0dd447388590762239482448e786ea07641fe907311ae21cc38683b311ca2ba43f490b525322182472c1d9097e4bec43d48d78b3a0f941bd91d7298d23361fe907312ad1f063e093f8918f0ff4839894d118e251a464c3fd20e6215c1c688c7a5f63fea293c3b3177e149c3ee46d189d64752327c3fd20e63f4c36885a88873107425c864f087217641bc8614912b4784747487189ee449a42fc70d22651b4697d8956892f0ff4839895487ab1c4c1ea41d9892e21c40ec837512511b0607b81c4892f1b044a8885f11fe125c44a859903661b4242fc6c112a216648eb46d1a5fe245224bc6c112a205947f48497120d1b061fe8e97129e164c2a7885f0d8222542ce914325f2475c1d5870b23ee23fa360c3fd1d2e253c42f8ae90fd203ec85a81d912522b348c988ff23ae1b044a9866911c91b0639a90d725a21b0465b43d58b3a068482041d98e721b4447f85d10046398419181d9112a0f540b8899e83b307644a7909b12a2164c36888ff0e7239848d18914917708f4a4c46d18da242e44a846d183b20dac438894f0b26153c2cf885f0da21fa485a8b4321e62254992891490bf4bec4a984cb128520fe83c919c8dff1bcc2ce817114291b464a78ae912a1193e2aa90be85ff18cc2ef864f203e4a820b7c16f07a60f5439c855f0dc2146c83983fd008e1c8c67587290e1e4a1417f91110de21bfc30e88c485ff073c778416f82de0bfc1ea838511de23b40ca92190356432c42f416f8da20f540b788bb108220fc4d2836b12c2065490c90cb035522f639c8e72917722ec1ea83d3032a48640d5814921aa22f43f487eb216a3fc48798b6d23fe1b5c39c83f71de21c04394829f160922f626b8fcd15d223a447390cb145522ee1ea83d302de0eac4d38b6516ee135c376854f0b261ce457488290fd61c2c7f892190e460524a1646d1a1721b447d148b9a206354242fc36b145d21760818cc28a8f151c501806d15c9151e035806f14490bfe17f8741260a0f4c1ea8b6511ba236c57092192486432c1b88a2085ff151c3a083f705fe425c2b68165031600e498283d513d2408c42e8b17074a530a42ec741260a0fdc17f90970ada05940c5803920460c647b7885b86763b1a2a3c741260a0f542a38a1f06d2280a2a3c3d50e824c141b5837715bd11f62a381d987fa41ca0b7c1d902de0f5485c836b16dd07660b7847d213628b20b7c47d10b6217c43083d3144207641ea819502de524c90c81ab049a43548058a271ed244b42598a2890b70dac0ec45478abe38d20b7c30305fa05ba0ecc3d511b2235c1e98b6508fa1ce42a3819501d24864a5581d9248244dc7918f7916d20504259936116d5151e1ea83d30e724c2438083f722162c1418f8ef088fb059423e909f0ba6425223ec3d511ae11f41b488a6892f159c87890e683b30f5446b88d9238105be1e9824d092e05bc0ea81cf114e076446d4497849a16fc00888a903c60f4c46e80230ba227740ec416fa94606540b7800d22423c8a0b7c3d302de28841b88ae082df48640ca80e9223e408c1a783d3049a482c86a816f04b60e9418c8ebd1e1e356c13388511e7512468f6825f0b960c8223ec1651e610936126849102b6426c0ca91c70eda48640d580cb018e125c45d86ed10ba151c0b2847d02de234c45f88c710b61c342ca84cb0aae20a223ec6852136171c2e6840111aa19ec990847c90bb1bb484d8fe926c2034c45e817710ba22e499688c9294522e646988c726fe22e245ed09b08fa28449968b5a9177426c59788bb117a528c28b936108f9125e1d58f271fa222ec45e816e892312441d983b9238e2c62248c491092d11f68e388cd08fa2c92466c70d14221654466931d14312336265870d0aae0dac92d8b2b0fd2232e33389ae8923232c46691c707ca0f6c0e180d301da1244508ca1706d62ca2466d1c702e23fa49b080d309220dd450b449189220dd450c48cba38e0f948a183db02ca1674a36908b23ae425224bd09b11a623541ba94a314390f2e16b8ad886130f2c9bf424d849a0c2423e909b092e234c46a94a30671125e1b5885d092e231c46494a3142d217646588cd2946286224bc59521e620c486d84b30b4d11f68e3909b16762cd459b8f270dda4dfc58c43098612093219cc36b14390c269b0816b02ca03a4921836b10ba216c88e424da38e426c1268b2f117a22ec1c28b29164a528c508855726d21fa419c8b2b09ca03b489681c306120f6a19cc70d279e2c5a126d1c70b3a426c0b8876d1fd23f449b0815b01a60eac19c8b6316ae2cec5918b5b0e6a1c3433886f31a9a4a6441787cd1a86489424b8b51095e106c2b48627174e152c230824d024a325a19cc1711fa20eac9b080e5238e03a419c8b35118e232458e8b530e1a2d1494c8b55237a20c219cc1711fa20eac7f480d30eda) (ReplayFast.packedGroup 6 0x11ec24a94050759125636887a511c111ee3688893280a223a109d29117861fa206cc21301b10eb63d288e2856319c444140d98562006400f80f50e82167c04e81d907fa0ffc06c84f10ad2189c22f80670a3a0eb423d8888875b1cd41fe9073075a11ee39a8c4d25fd0eb62608913122e2ba43f487f50faa1d9c332919b023602ec163864f118103661fe9073098247541d680d91bae311c97f8913122e101448743d1880a23821d6c3fd1126222446b888f080a32c497f42b183b21d04260859f07fa0ffc27a82b107a2036444988a1111a235c17683ad15d2223c3f786670ad2116440c91b087a3167c27a8019003e03d40ec8741098202742e685c7188e0f4433c86671bb10f4697f891e85631ce42cf84f50032007c07a81d90e8213041e880d9056222821e8c4c11bb5084e1ea8212864b18542ec85d708f5084e1fe90730022008c24a809d122616743a081d90ba2008c8eb832511e6084c48691b511b9084e2ce91d704260f423b9c56908bd1d0642787410ee6215a3d2c0e10ce20f3c92f857a8ee7076404e884709660ff48398735071a004400f90e926021b5c8fc943922ad1d060ec884f0966167c1fe9073071a0ac43a0873910951d062598ae90fd21f2433384450a522ee4420451d81b2147239fc6d111dd1b06376888d1142235c1da866727622ba2327c65f0d8d149e78c8f0904f63a9a28ec0db110512560ac9218875b12fc57487ed0f7e1fac3e285930aaa1074233840520525012191cf211e9609b47cf417d8eda05f217ec54f1fe50ac60ec85cd0b8e1a14333867909ea3eda109c0ff03b2173400f85c7003205bc06d86710d0603dc100821282f3156492e409d80460dec2e88323213602740088179092e14140ac809d213621dc0a582b101fe076400f8019243203d444f80d91b3e0c9c6d0417983b20ac404e83fd0022008c839815902f221cc2a785931682486442c41798aae0ac404e802300220ff4839815903b2130438683ad05fa486444b8193078e4fbc0ae80d902f2125446342fd8aae13042c98b41240a0bf436b92f9111a1ce439142fd8982164c90286d700460dec2e8832305fa4cfc19891f50e52249c39a877285fb1ce4394933f23ea0cc2158c09d21360eb40ec870d056224c4434884b0aae0bf4446851d11ee1bb41e0893103b2249c2ca9237126a1b4449d864e8a3b24c438681710dfe15a4491841d09723f447f483ab01a628e446f42fd813a0eb415888692136147449842b18562149c17e88830eda236217ec36b05f9193e2ca88288ba7165c24b452785fa0ac484d88eb0a3b0f1c0c98557222a03ec3bb87e91066076442f864e85fb0ac404e8860856314742e385cd0d06007c0ec809d0032149c07e86710a4e17341bd801f04c6391c6d7824b01c20ac444082fd1cad149e0ca83fd004641cc791451d8a4e147441e4527a136215404e883b078a064c3d2815d119114763b6809d10760dac42142139b8e0d446df41ffa60649b204ec1ff013a084c28e837b004617441a783250a4e22ec64e45278b9a171c0ff809d042614741bd80230ba20d3c192856d0b7e29fc64e8a8126cd14761bd80230ba20d3c19285cd0b8e16fc37d83f7150213de18c885b2985084e0ff82130a921ce4649421383fe174c04e837b069e241c1f1896e83ff02742e9909b075a07641fe89311096130438686ed07823a5c496854f19fd071659990f2813b174c2b683ad03b2007c00c809d109623dc8eb86ff111a03d4971409d8ba615b484d837b03b2173400f85c700320714109809d23ae1bcc37f81ff01ea098c341852709ee147493c84b9098212fc4ec4527812618b4988451d996a311c642866705822e5a04ec3ab03b200442e68023003e171c00c8905108613041b08385013a22140b2816f0cf23fd407b866710e10d863a09304842707142e9909b06f607640088023003e00641098905108613041b08fd507a223e444283c721090d860ec909b06f6174c0e28213120a210c26080110b9a008c00f85c700320e14473888502ca19e47fa866709ee3a12109c5d10046084a0ffc741164d07162e9837b0ba2008c0e283d103fe084e0b486f306c107fe2e38019115607fc10943d1803e00640b286c08427210c84d890503b20044011801f003203d444292f101b213046de946f042608349e641c5838a1d042e9909b03b20044011801f00320eac1e889051086130428e854902ca42ec442908511f114762e981c507a2210c84d8905075615b40ec80110046007c00c870d1fca02648ea88fd0a3a22140ca85268a3b165423384c1032603645d881790a3a1f721e8c7410ada00442e3801902d21bcc8dc9105013207f41e88188838b174c2b6909b03b207144ad8855120a130c37f88e5113e0eac24941c58ba615b41bd81d90022008c00f80190e7e23941c288ab1086130c17588e7110a059453f81c500ce034c33394a12799239e7ed809c91cb17342e885c70b7e05a437992cd06c91cfe1d581d900221734011801f0b8e006439f83851086130c04e888502de19e407b866701b636ba39fc5d10046171c00c81690de607f499d45d3a1360eb40ec85d30e7d235e1fe9073112d1cfe1fe893120e624b42c9873f12461fcc4938773926a119c247473f92620ff4839892d0b261cfc85a8773234622323b9c56d0dfe43cc47b473f9262))) (q (q (ReplayFast.packedGroup 6 0x1a1c3fb48dd91ba042c0898cca91bb33640848da491b33944670810d1a9d235e1dc83bb151d23262ed82231f81231e2dc92e4915730442028c208dab1b6c36a478580521e12454c55f0a9517a62f4823b0c5d0eb61d68d4e8f2317ec3c84885849e4e8c64e48839f0a3dbc1c18f20863f0c7c7b7487183ea0d923fdc7fb0f1521861a08ebe846708cc189485b8656384a42bc04503c9211e70e83291cb9210e28191629083113480746518d1618cc23c8650907b08bc96d48378b1206aa298c53d0a62062a028c5fb00a120d601e92e8904f176c10585fb0c2d1fce215809a87d70adc1f547dd8d7213e23edc03709fe140c05393f289b3042423a84d88fab17f495b8673a80e19ca3e7c2691b111e963d28fe31ad609dc6bb47a59af63c2c13a8f468f1f1e3c13e828504d63aaa3c7c78f1ac2099c6b9478f84da09fc6ab4741a84251ac602473f8b7216ec33d473b89a6135c604471989fa164238ac019003e03ca337c55115a116dea1f87e88acf159c26784cb13ad159e4e884d7180d127e2cd8539093e1642127c24f18ee37d41a18e10849f31dc19d833f1bf507ae0f5878f049d0e4e37983e084a318dc15f80a325861e3c128439187260e4226cc64f0862409c3e784d889c31bec39343f387e60b549f243f393620b5c4f543d185aa4d1406b93cc813b01a404e83d109ba238447183fd20e623a420287351cfd0f461f988eb013a138404e88e307fa41cc39a91d511d20f447d544e191c613148ea88e089b7326c03443f380d2027427083fd27aa1cec2d588e311d223842028fab0992487c420409d813a0fcc85c88de87e701a404e83ff080217342e3867b094a136c47088e30b6e210400c801f0ba203cc1fe801107e6218404b806d25f2337c674840511d21c6498d43f387e61d8c85a809d0b6e006400f85d101e601a42cd81650ace2854373914325f20eac385872c87e702742db88ef0cde01a41ff84010b9a171c33d84a5095e210400c801f0ba203cc06981190172490a1b6c4331a5902761b6888311d601a42cd88e30b2a468c04e436d86da01a407685d086db01a420085cd07fe171c1b684f926290dc600f801906e10db600f801906da0dc607985d086db0db40b78371058e0fca1b8c84106da23bc00f80190ba203cc2b488eb09ae0ff41ff816f0eda070c8a188d901a621847e687f50ece0dc408d947911511b060b7914286db23ac42088ef09ae0ff4360836d1f9a2ba44308e9711d10db62b4867911be21041fe83ff003e00643fa87670ba2034c079811b0dfe019c46c845f06da18b445446c191d6210433c88ef09ae238423d87f50ece1744420801f0032034c079811b235a019c0db88608d074c5c03446798cf224d446f82d9109519e633788ef05aa215a337c2d705da21021afc6b1244d0b061dd835e81c70b0407143bfa5a60efa336c3b1209111f639a847c881700d4205464f8bba380a17ec59505f9174e2ca85d28c2b047c9db448b8802122a2e8d31300d116de98c80688943161425045a3853a4bd22bac2a3191502d605a93d089670b54165815a892b15648b744938b06209a246c59722c9122ea20806888f71554a0544458de2181464944398ec61d9407d87ef283d0c6e38a831a886f132426a8650880f010c975924711890fe62ef8fc087ab12cc4f243ad9d0611e473c43258bbe4a82158ce2f1c9a0adc73741d99d263a243448e90836f15b453f40fd81c20edc0db40dd8ce20ee43984069a13601a206cc4c30925027697f88dc80d301a406c889f013a246c0ec85cd003e171c00c92ff11d603f43418c3c81b301a484d809d07aa246a034c06901ba03640ec809d0966165423383fd0562427406f8731075641cc48b8a0101a6070a158c67111b9036606c806901ba0764259859508ce0eb41fc86ed26fa1bb41d682b10966165433384070aae057c2d188290fd215d43ed841d0649101e15884070aaa12cc2ca85a30fd21f2494b80d313722182203c86111de1fcc47043f985622b6c46c43ad87560ac42598595246641fc43080d30aae168c3f487c929424a5c33383258e7e2382158c4b30b2a19c406f937f075648cc0698191a942517a06fc4b30b2a148429485a31636452a06ec09d07aa244a034c06901ba037c47181d9129a12fc3d240df80d2076425980dd01be1e9447740df83b2037406f84b30b2a169c3f49447096616542d387e90f9247cc46f40df8b9a171c33c81d90cce1ce474940dd813a07642e685c71112228406e86790cce1ce465f92fe81bb008c0088019003e0374442889303b212cc36040dd9142076444980dd111a12cc33388d715d21fa43e484450a522ee444140dd813a2604444406981b20764368893b075a0ac40ec80d90da224ec1d68ad500d20364368893b01ba24dc47c859528e503760ec86d112761e9494887e9214e2362034c6d10d0a0fe423d8557092a037410187a50cde19b41dd90f90b52512c3f487eb0fda20c4a1f90c10f8a1efc9a780df091a122c2b981910dd2238441b88e308720c940348437080e50da06ec55707f219bc33683bb21f216a4a2587e90fd61fb4418943f21821f143df934f01be0374246848b0ae606443748379116622c441a8325087201a42db8407086d1476113822119dd11ee23d84958f4a237a23dc47b0f4a218223dc56d0f4a4cac1b988a8875b) (ReplayFast.packedGroup 6 0x189c4ce4577877219c406e857725312c2e585902a96bb0ae45e14b5582ce01dc0c54b53895e46c258dcb1b1ed9018e2a5860b00c52d361e5896096972afc5174b41a5de3f4a0fac1f504811ef616b9194879719a41dc83ca883b107425887bc966b17b422e45079bce399c2838e7096670a9c54082a896570a9c9de82a8946f0d9c51b4b2985aa2a4a58ec14928a12c6e2c481be962f036c760469d8c221a72587c8c301e2009254fc0db153d2c2e058854a95e33a441508d5495cb059c0c54adfa8421fa49a28b7695b31a5474043098dda0c22474c1930e1a0f1c4744ad1a61a1fa4a1785230a42420255fc3af13792976379949a89db13b48ed43b589821bb41da91292442199c3f4882f273250ba51ccd6d128f1ecc5084945895a01a23a0c4d7290d151625f94a0897352e47e644258a8a2fc421284b88a8b151455f874114ba3f3c0b28947128a4864a518deb1e22428402981b68e83151455f876d06d62eea2a2c5450e822eec21288238ada1ce4379913f0e0e0fdc11f88f2901f2b2c89f4741884a06cc5ec4545a13630642128bd903260f1c52e91890ee21dac3b787a302ba155c386854518362b541b0838d161601ac8554545884a2f648c4877710661c342a244258e062fc42128abf15b61d02381c7390b0b398438143d3a64a0f4a28fc3cf0cd206d225ccbd9074212e2276c2ed1efd12e63a084b917b2109456d8abe8973161460984b9071a1c341b38bbb15be30642608425157e05c41d984ed1fd216a45c780d30a3e28e22c2d09b0b091d061b38bba8b0b30641b38bbb09720e341d9870d09da1d042128abf02e22e3c16a8ad90cca19a42b486f31836446c2c28e2a89db1fd43d889bd171d12e62128abf1046301440784ed183212e460980ed26c23f3c0b88a5d06de2eea25cc70d076612e494887e9216a4a645c744ed89da109455f82e329262d52407c823180a203c60c8425157e4b7c609870d07662b6433384ed89da306a407c70d0766109455f855507de2b643d7866521b611ec2d48c1b0972203a411c425157e251c4a2910715a110962128c1b06ce2eec84d8c19104629745c7866917861fa423d8c0506e647645854823884a306c84d8c190776512c87c88310a8b228c5c7442586ce2eec4a389450e6a10945ec90e92602195430c90d715a11096212873506ce2eec37983bb03262efc386837507421e8c1c58a5d0652435c5938e291dea40ca212c735213630641c6842517b24c341ba866d0fd2297425785450e81109684d8c1907760e349948c130e6a0d9c5dd83e5128e25148c190e926022d5436d86df0caa443417083a710461864212918106163d2a570c65f1fcd2b7e39b85af15a30dd452e480f901e304a566c0b5072115f66398d5c893f0f1c42f43d3a45e0f4c9fe40b180be14e42c8849f01610c862ce8321063a514c369857c951f19dca0e4a818082079253fc4c5252109e66c78f9f04f23c82515d0890e512816515837506ce2812515caf106d6281a407c0ed09ca12a4407858d2921286650c8a2b04f609f46c64a2b9afa3d2250cced31d720a046b14a179be20d2c75c45278a4e28641378a16943328647654a298196023c2b5914127ae4d4a42dca29064e216a514cf6f067a382a17ac65b20e64364023912511890ad69ba920d0e51014615a82f500a1287e02785fb245509ae1358f4b286235fa3e7c4010f9d09ae1358f21050235d250cc52704d23aca50bcf1904ce3d0a50aca15142e09bc13d8e38942f38641348e16942b387471d82671c9928469b68a11278e3d2a508cf7b04d23aea4f4c3ff0802129403449e58c8e1c924eec7132929098605582608a6714cc8ae49d984be02cc0d5466f8b2e19ba4dcc00b26dd26be40194950e491b2e36585ff0d99269638786dd0e4525be5a58b5b16a613145a647cf87fe25bc034432b8f9e0cf41958f3a8f9f37fc1938dfc84d709ac1348d8e8f4b1e944d289af04d61f3a4d7c9a51e3a0a046b949a585060a141368d6e933f504472d496f89ca129a310c56d1eee4224310949a92af131c202847e91c701d44ab88e31ca9255e03a8e4491c7099c712478f8f1e238a4a9cffd12a5097612e825b0b7640ea4a9d0df21b91a8631c86a120d9238e471895305162d9a4a9cd5904e635aa30cc619211125460a591528be717cc8d0486192a22184702495186520cac6fb448d88ce12324a7ce8b1cfa10bc741494383360e7249dd0b1042a081c711492989ae46ec7e642c589ae49dc7e6424981a60924162491589ae1a7a476d0b722110bde17b896f07e223b217bc2f711e7244c47988fd101a23fa479c8f31227245472e891306760cfc70d93fb1cc52456194832d064e0cac7388e1d27f6379a489ce5d067a3792487c19b0e2606ac149839c920f0e5c82e839c91ff23fc70e83411bcd23fe19d833d1bc123f687a833f0676389a47cc8f9132a132c4c748f989ae133458748f391e637b4812800d26dd23ce02293a30b7a41320c3d0a1030d23be76488ef06860d047c1880d1c1923be76483291ecd23b692882a1260123ae10f82251d691f6606d8a388f4f1e9c3ec48e9894a129c33280d3282a1cca473c7e9284123960b781c091c71e3c75b8f0b04e235ea1dfc25f234e09740d18590877b0efc47183bd07922a82471d433152d23863438c6891bf177401984088fef)) (q (ReplayFast.packedGroup 6 0x7e42e2905291cf4d144734e5d8aae057487290a48c8319043f64e57a8021692723c51f16311e9e3d391fe9c8b147c5104e2785d6389a3a0cb7d0e822ea271cc5c70b9a19ec4f4419181b6064271ac6f32849389e16c8ae2888f1be42234d618d0e3d5a515c6f1225d241e03582eb125119de03389288323130433881908ceb19dc33a8a2a8923124448348cb896a232a6a1c68d1ac10bbe10782ee83df082c0f74c77860e31da133c2671a85303e2a890a890834e7c420419d833a303a2b3c0ff0acd35ae2818d6a999f175c6674c4782e6503208fc11f188d193e387864e860b077c182815a83ef074c0fb4b0b82e22c2a50fc217143d28a697b8a288c431cd431040b18a7e02c23c2c2170f09335e1d08cd69bfb0eec6fe42c187760b02187c30f21e50c5e1e183172851388e4af899d141d386e2608bee9c2f099490a4a8d87662a326fec3ef05831eb416080fb216a15cc2b8908e83873fa46fe81c28f7b0edc3de4e138a9e4b5a708c4d3099a2f92664c227041a38ca03ac0751d210d161a2866e97772eec6644e0da67a4acc0604e0b81a245dc053853d1fd1127e0c9849e951b0f1c5464e0595660f1c5e64e0394760f1c4f94dfd82e20f6a6fdd13f07b537de3388a64951b0f145464df5859225826d7d3450f5a2672405c47710152636266898c897736bc25d4df18296448a6f6c3d513d537ae25b84cd17f1379e08f923e9bcb0a6c5674c0f981e304460e84b1183d35ae0cb8590828b051418e44bb9f1e345c2198f86833b4a5425d416b82d606725bbc3ff08022dda61dc63f1ad502d624d80b4959f02ac567427d98e2322413e8c3a90134cfc391479d855e072a345c5eb1d8919468a48d4885e7133457d42b98bba0ae43458285020619443ce82f285170a2c6c742e790120b9c6854de18c0e52726edc26504bd373e6e7826d1b810b9e1738f42818b03147264dd99e3249fc6c248df864a48e446f4825885613e202ac0551049375e0278d889b8f336c6a4810f1cd107860f090230b7647aa321c5ff0cfe19ec39f864322da412a6dfcefb1e320afc7c9456789aa159a6dec30d019a0c4a2a3ced104e63c7a038c54700e225826d7cdaf1f1210d468a4daf885e10c468c4da1899213345834aef95de3e5a68dccf11a3609cc6804d9fa5da029c9d280d11b1b00fc90c4995932a3e42577cecd04e63c6a454c4fd1151265678c82731d950b9e0848dc285a3265416782e705a2273a4cac99515de2c02598c59d166135be28b8fe8838f145c0e348099ade345c0858ccc818b20246d340c182da0d8a001c0c1000603126c4c02900e535fe0888ce09afb065c0ac409b8132026c2b68f6c9af718cc3ea47498e9217f23fcc1131cd10fae3c687f885df0fac15b82ee9013041c66d44f3890a10ac27945fd856e4ac20edc5f90bfa3bf20d0c1db20c64fac0d088089ae710ac20a4d6f8226041c6e54cb581fe03ca339c5fd0ce64b0a138c271196935ae4018713077d358e322879a9ac310d42a14cb5806241523cdc29323891d863b080350f361022470c0ab0731202e2eb88e1196a202c001875f0181356611b81fc9a9b00b496588c880a31a640284d43843a0abc0f7c5db0bf6209c3fe87ff100a1dec0f780011f8134b635a90c893c31a943e949d193a21cee266873a87ab0f544f04cff855e17ec30b87e70f1533be3a383ea99bf0faca0389c0999f1a1c95c4ccb8416209c91c89ca997f17bc14f916a818700cc0618408996f09949ba49d193a2132c9ab4cb5818a40b43b04cb1a1da06aa4e8c9e109a22742649c5ed2309322e1018e0886a70d4c8a342cf87ca0b3a642d3f7155928de1ba8a3698ef0244909862b247931a6402903e98cf09940684c47806e4e2261ed4b31f3512ee25d8c0d098e305260dc4c713bd199e334866680df259c524806f140d01c64d58071131130660a585532401304e31f864920ea098a555cc13156e0ecc5554c1387760f1c5e8449f8e1a4cbc416849e8c8301b42ac87bf0ed61902323c2651fce1c9c32388e2981301d47364c078bda301a58dce6d163638725cac2650621199e3338b9482ff05fc0314c07a08a198a602c3cd27152e5e9a28b8697032e044c5807113892e06036806b15f121c643886690cce2e02438d41917f5190632090fa863f269418f46f78dee21c25b2c06901da1f3c2e8442789fa3ffc213854a8a8b199c2a24aef85aa2bba409d1d321062e5a232c46516c90b3e16782e681bb03743388812938317f44e04bf193d2492a470c5d711c1136601784d886bf04a41af48df842e529a464c02d11911b5623c88de8c9f1bbc36a457f805e193a250c57f09412f662cb94b68a8314142a04787833646a22a1c2170f0d124e2a18c66837b166c0de41818302124a3fbc5f90fed21768ef900d020e2172594c2ed16512efe82b84608fab122416187d49777040c6674a9f8ce22a7a5dcc59b0dee505a5d8d2930fc7119c3f1494585da2da2390c3ff0802251217ac6e10a361cd4868871305ea1c825cbc3b927d12e3e03484e513d12d765ae943e8fc712c43f14b0b834216743798b0a967f19c459f929881bf19c406f8bb896ef129c03441f784ae09542ea80250dee07da5b5c3b7059246525b4c3bb22252d9e031836496cb034c2544b1b85163522587c1650b3a230c5878b1b004926761dc89bc8c4f) (ReplayFast.packedGroup 6 0x61a126d06b202908de38986e120e61c9c83388c483bf157c4a981cd8dc223f20e0c19b28a9062e3709073032a167427e83891fce1cd4603415b89a61904a35411582863272076c6c1090e056c08a854f0b2616943f487eb0fea1e8485a8ff10f6203b438683b30e5a1cbc37386eb0dd207042b6824d02ca0e841f78373213e062c0ef81491042142c36b86d906860cb41fd8705070e329411b81cd056618dc3fd8e14849b121c0ad872b022a153c2c985a50fd242d487983b3110221fc53d816906e6077c2388f31150e1a744ba41c181da1cac243815b0cde04542a785930b4a121c0ad87f50f620dd41d0824d1c4503b608a854f0b2616943f490b50f921cac243815b14fa06540e08a1306de2c940b881bf1632034c2bb8b3701da16820e0c72b14fa065445f88c1022a121c0ad81c1075609344cc869d167a11c475c472b890e056c08a854f0b26468c5a186c1164a1cac39a83751426422c58e8a5c8e5704542a785930b4a1fa48d186c11c8e2cf2360c11522b21c4ca2b89968d3b164ca3a84ec8cdf0dd44f645a18cde121c2d0466f822a153c2c985a50fea1ec4243815b12be283ca3a899c89ef464ca1f86652781121e08a83f7a8ea22f2182c70d0dda0c1219cd08702c2064c0dd84870fbd0c160b0819327a623a20c4cd9f2485045684d8189143a1f640c48115150a0fdc182815a822b045412689a0831304544d088d311aa06240ca91071f9e4a3c5ab8b5101a603b40c38b5b12de119c3f18bd90f95062619c81151342234c46a880f067204544d088d311aa2b2c597856d09ee494459d81892686056c1ec8cd689ef04544d088d311aa486a248c3e109210ce608a89a111a623540d780c7019615b494688d311aa04544d081af018e487456b4115822a2cbc19c86c0822b13dc542833902b6045459d866f0de6422c89f814d02a215b41d9870d11a623545878b2316b64a6441787cd153e0dcca408b508cdf0ce439544f78672056c08a8b3b07ee06c437983a1062d0ce627b83390eda0c145424339965e0ce427bc11503132cec0c481510e761ce418e82b509ee2cba0c4d08b213e051439c885a822b1c0c0ad811506ce2cba08ac18916ae20ac50e8b23022a054c0c38597029215b40ad88cf150a03fc6d7934506e60cfc3e881df0cde14445a884031c6a12ce316874a831320ac50e8b23022a05444678a8501ae03fc38992510c2a0344621869d0151045625988cf150a035c4158a1d02d215b40c4806727b202e408a93450ec5233e4158a1d01fe3f3c8ac898724a120ae0bb872b02ee3f5c54283050fb30dac597472b943a16861ba815a87ef0dd450e4305943a168459d8b230e1a0f9439c83f7233e228c5b18377060916861cd8a1d06ea518c0ad457ba8863f842bd456f8982155ca50914e832313041dc81910ae215bc3ec85290e550ebe0749240830f061c84d8b5e830f061c2d08a8315b62cb41d786c186ce056a1d7c1870b423f5c54141878b422a0c59c8187049a0e320c3c1871436168454183af02b61db41b58b2c875f1b041d78b208d83061c50d86c10f5e436c7e484248d830e844de8b20830f16845418fcf2286059406983ab0d82056c415838d16c22d3c0c38b590982233c46883ef1fea508a468c6c10742056a467c7ad0f5e1f2486d91b6830f15ac2d08a8302ca3f3c46888cf22e603bc0c34b618d82056c415838d0b422a0c7e780d311a2233ca3584d30fea1d9c5b08b5922e603bc59090a120064fc25b0c82b071a1b040ad946b0fd242d43e485a115063f3c0698577164120ae2d08a831f9e034c46888cf220e03b45a784251cee2ec45ac46c18b422a0c0b2876d165a43cc41787cd0d822d3c7fa8e248d83233c46885a1150609341c686c11f9e2a7c4158b588b4316845968b6103662ce25b0cb610b420d9c59645a19d5e16845b0837514352d86381815a8b43168439d815a8b43168439a8eb916c22c8428f87e908f647645a745a19d5e1bcc98090d70c96183c75c8b27174e2c845b08b4f05ae39dc2d04eb986e6077a757cb391c8b39dc8d14e2586d2077a6b0c2c71c4a1a42134c32304d20a0c79c4cb9a1de32e477782771d5d32e613782891e7130b66408cb9044630b2346c68d1ea63d6c3448f5c8d1b3584349868d1ec135866b08f548d233ec434886971f71389634786991f6905560b481549a83350414482871aa535066a0828d1c4937de6fb827b051239526fbce19050638924cbc8ff163a23f234ec997188915f62be88e28ca34524939865084ab39143f441a3834609548f242d385a61a72060c00d0046050c0604c1ba3e22f6a2b3c56713a2275c60d89ea980b37dc51746038b0e160430191109303444492648ed91da50ba411c57118091cee4c0882287a71a0c1e942f78e720bda2b3c73b0acd3ade809943c9d6b05748e445678ace30442648c1c9b8b033c9e4495792ae3dc48f84c25984a42b217bc2f707ed2eee6e28bbb020e043469c4eab8c3e5182647c08126f12b9603e8ae48e2b0ffc20080690e2a4ee2515c56914550d96378856928b1018e1b28c8f191a018a29aceeb043e34c2223c4470a6939f610a8e2c9cef16542c984249cc719647ec90d921ed0cde7b38ec9066e3e0a612c15320fa30947fb431da1aa487418e4b2b9cd21a6473549b99656098c4dc92889cc33c947ba45c583f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7a413b826f064e0bdc0e781d527423b0a0f4c91d0b9e074c0e785c903aa19ec46d86691d5a0cbc78941e383a607541cb891d0b9e172433d88db03c619a478f41e383a607541cb891d0b9e07442e4867b11b619a47c082bb1dfd071617b80ed03a6073c0ea83a5038a078c75e827307024e5c44141e3838a0bdc07683a503a607541cb81cf070623ba0e2c2f701da0e940e981cf03aa3c3c1948ea2834f3c440764187819a03b2091d23101d903ce00881d3239d0346931902300820dc2061c80d20864e8a04ec1990945025e008856d24362d540c190bd034d01a600887290d1615943004023a1e620b43d183c105ee03b41d28319003e0e1c0c7824b11c9007e1d289e680330ee43974011802200642e685c70cf50046008809713d204a43904011803e008c04b80190b9a16fc33194930d0600441ef83e68047006434183fd20e6004401189351262249c486892d0996061c574401f812e01a406682a90b9a007c341826280d3173400f825f1fd603b2008c019012e17342df82f70cc601a4008840107fe027493e830303c611c204ec019012e02742e881231c71027600c85cd0b7e0bdc331801f090d008e04b806909c6457a00cc0691936030c0118019012e02743e780d316ca0344498888d124e0f3c2e984c51f8e50f2068cad5012d030e00c809701862b5449840c3804600640348097013a2d94272859b07fa030c8eb8e9715aa0f8447b892714f213147d283c91119030e04b801915aa21a2011c019012e1b4456a89228033025c5c7866516ca1b441fe80191282223c120919310d63a5c49e401981860f9404b809d077200640688b8f0cca2d9401140d187ca030c0348097013a0ee400c8555171e19945b2859b0ba61314109920310b21bb48eb888680470ff443788931d2e464c212401980d2025c04e8b8f0cca2d94272859b07fa008c00f85c7003221dc44f91d71d2e034448282ab04020f844aa894b02c21ccc27d84050aa220c47818fa50fbe07a421688b51a41030e04b809d0f9e034c5c7866516ca15641dc80c3113e50f43bb88330e5e034638686831235030e04b809d07722e3c3328b650482224c2e985a50fd242d4397870d0d06222204bc097018615dc0e240c389b6030a04bc09706ea071204bc311038a155c06180f301a20ff42e6801f10962234839809d125a249c34184cd26b24be448682630fd21fb438583c5216a1efc04b86650e6614a437688f70dfe15a48678922812f212c2ab93590fea1d9c03483fd0022100400c87211c56034c04b892300da10148d68d03056634aa188c1c50aae03cc120884b124e4d643f480fb23121a0c48642418aae0eeca2590f910621cbc33289e90e4212bc06985b70b510716068883b01e621a404e82d507fa41cc341909b10e6219443b83b30a9e164c1d09194818703441fe80c310f641cc341909b10e6219443b8fd3030f1fa485a90cd0139030e84d80c2823710bc69140c38a16030c4ad811b099a253208dc0c3119a030c4ad80f3126a09042c98ae90fd203ec341891f21a6228437f81c50709030e07986790a1615dc24b8553285e1fd43b3859309ae0c4413285a10b4e199472b85d7030e047408d80d301422ddc27c842b0c4e030c6f8462788f237c20c3c50b0aee135c24b85530b26169c3328e570c1e1684a1787f50ece09041fe806700da1d2ca5a893716ee034c08c80b9030d169e2d0850b0aee125c2a9942f0fea1d9c26b824107fa27a439084f901a624a4483811900ce02e43a5862d1166061e23c8187224516862858577092e154ca1787ef1032135c1fe89150d36183c33289e90e4252d406986768aef03cc1ba8930892f125c285824101e6155ca1787e9216a03ec1fe90730d0624b448b90d3112e1bfc97c89010e1642ca285c0f306ea212a27fc14b23e109062af856909fe0e340a5824089ff15a40798375290a248c036856901e6248c06880110032025c2af83fd136629e469343118b9a16fc33180f3295e0c44034859b0022100427f8023003e00641b892fd24f5122e1448eba890f097c17b80ed002216fc81b878e81e70bdca5780d107fa41cca2e81ae81a300442e685bf01a203cc17b80ed206e1ce44ec927481e70344034859b23ae4944a63868301a201a420085cd07fe007c2e3801901e6122c13184ad0cf61ac4352837088e3173400f825f03fd0dc63d282a901d90c8e70f826f1c7909a613483231e1a09dc7b1432d864e0cb473842ab8dda2412114ce770b4d034611480d10e2a0dc2068c011003e034417b80690b36475c20084ff05550906427838d10aa454c4264229803e0044068856d00d2166c1fe84ff07fe0064238862704820264114848709150906034856d07fa007c00880d108e2189c2d78e9705ee166c8eb85c70032080404e862905f609048fa918324aa0f6c7e783e7109624c444688f7124e384c724422980d215b41fe801f0022034423886270b5e0bdc2e380190b36475c10084ff00460ffc8c580990452121e0b28b490a9508a600c8011013212bc034840107fe007c07984ad0cca1ac43548229115e22dc43e8213116111c617b80690b36475c20084ff06e20aae8a192fd07b507fe15581ff01d90fee1fd8a8b07762dca1fdc3cf07722a821c4c4030a1614240a486d7035206bc975910e83bf525c0d74187829206ba076c0ed03be) (q (ReplayFast.packedGroup 6 0xa4614880ec852b0a540764293852603b212bc25701d9096612c80ec81930324076430b84ca0c2a186c2650619096e132825a8983195c0764301860203b217dc2fb01d90ab615680ec89231984076440d8cba03b2152c2a501d90e66132839885f30be407643f3a1ae29741b285e50db61a2a18bc55b0a361b8483989a5062e1c8c39480470e222314341840c86531a2c076431799d61b9498d417da136008a073c0e717e1008e011870302fa1ce4011417d97c6008c17b936b01d9008e600817d062e06c4011431786522b2418b8c01077610b4a3b89eb173a30846d79345067a0cfc3e8849109650c5e6008be307421bcc5f18317159109761328f0718e6200c12e8d5c86531d2c600417d86ea29aa011cac900460654600873302fa5324874925122b24c04119d1ef0f6647920bec02322860f6c5f1870d02ca30045ce817d07e61bcc89f90d714ba422c45d880d065208cc1b1417da2860eac0b2895926c2175460f8c1d167e3042011c17d098229ac992802317c513061b5817c892314141d0837506ce0dcc5f18a6b070a2c542b6842d183a124404988aa896714448f1850e8923141460e85970a22100c25988aa819b1ce40c4801f019a51dc21682d0819b1c4c216925122b2265c06680c928ad10b6a3e83cd8c02494219cc54f0b261e3a066c00f0a1651dc2b683bb05822b9406642d1871a2e6c075c8e70849033616883ef06e651d4589401f8e6e1ce40c48c0128ee2ffc00f89cf1fa62e5c3f4401f8e721cdc600947717fe164c2a784fb001e06240d884c1029a03341c283cd003e2f440cd9341013a1242066c1890e7213040078577227d007e0c986ed003e43cc9a380ed106212bc19c80cd27ea10b40758bfa89834564845923117a20e140768193003d062639c87a124321ccc39b8c010f42003c7e780d302a205340a985bf0cf62ffc4e78bfb098221c450040979f9e0bdc04b81888f431ccc39c8ab68d83003c28541df94da3a5c0a986c103bd1cce3a5873315260ee439b94770ada2b2456387a1130a4cac1b98a768f43164c2a78b290f1f51d48ca439d833645643899251073a45343d991ef1fcd1d2e1b383848e670f948a18fcf0e660f6c00781b7a2b249440a8814d0cf6379c0db4733801e3f3c0ca913f2116014c700850a8803003c200419f833e0092395c6630e091c861d18b688e2b313c62940d184ca034237fc2f713b11bae6a382831aa51ba69c989e48db30bdc823926324d6443c0d543eb900a0faa368cdf71cda387413f8e4c802300445e243af80220eba360c01118491aa60088dc48c070044301468b80222602341c0111cc519ee00892588ceb004433a46798022383233bc011166119be0088d6e838f00440e342f580220bd20fbc01103ed186600886188c43004431046638022436232fc0112219190600891cc81cf004407345178022145a317c0111689189e00893fe8c03004490d44938022124a2eac011220d174e00891788ba3004488e45cd8022214a29bc0110a6d17260088f6a82db00440b645c7802249022dfc011212916de00891308b4f004489e45a1802244422bbc011159514d60088ad68a17004485044db80224222251c011205d125e0088ff688c70044231448780223f62241c0110ba90096008802488e31f147f88956885b004404e90a0812f0044007809d0ada2d54850809688030044a5143ff922623f48f788fe87fb0ff4773826f1e690ff614482771d510fc629a822121450f5617b91c48793285c75840d1987e03421c5ca0506d20dcc1bb8a30870f0bdc41f80ec870710ac31743818c160d8a1aed427290a2732194cebb06523cfa1a1c56d0e090c4600885171fa10c0e46b8c8485770bdc18180ec85170a2c76a8d65051a3bba145c2bb05163e7a15dc28905750c0e7398e2904de392a15dc2871b350aae6a08b1a855310cc3c2401d8552007415584b709823072155cded0553278c15484bf0986277a154c9e313b6097e26b8c14803b307c1ea84cd182d005e37983da801f007412f800f03c6005c44594c7003a097c007886706d623d2100c65f01d9005e12f801d03c6003c47a8201002e24aca3b836b10cd005e48583c7032606c447a8319039e075400b82a907ba1c3475f838b06861e9a154c8f5121606c418c81d3039e07541ee833b2501005e0a4890b078e06c40e781d507ba2182007c01d04be003c0f1890a801f097c00e947d001e005c1548fdd039e00840ea8b7119390aa600e81b125aa0d72153d20901d9097e12f83a1039e0754423425f83c60dd4431947d06ce23c2120c6bd03fd080684d820084270e845b44201803a24bc1b3890306ea51f443a41e983a6073c241921101d9071615388e301d9007600e81cf03aa07a41f881c506760c9c76341e985ee03b40e981cf11c628440e781d5272d078e38991e6838b073c0ea94c0803b074c0ea839703c600740e290b91231007639e82f701da074c0ea801d074a220a00ec1d303aa0e5c00e873d05ee03b40e981cf1e4207a465c401d83a607541cb8ad5108a0bdc07681cf001e0074100821323f224446ad80bb065e355a109c73d05ee03b40e981cf197108060e981d5072e0bdc07681cf03a209dc13781e91dae33ec74e41e995aa211417b80ed039e003c00e91f91222485426686bd250d078e0e981d5072e0bdc07681c503c6) (ReplayFast.packedGroup 6 0x18847bb85bb09ef172c27b425d85920e8c125825c8c3f080417d86290e6a1b1a258c5950fe10846007872a80d31cdc03440c180360302028c21100a10d4e94481c483eb187c0fa40ed805e03b210ac21506a51236258848c8873074421c45d1a4220a92041c08300ee125c0d481ab029a17422e2c1d50d9e120a2d7c4970b2105fe101817e834302bc0d045a9842233fa2bdc647107515363eb87c10fae1f1c3e887c9080a165c7f781010fc514be07086710af513ee387865e89ef197c2d08724868b0d148f842ad9aba0ab224cc42f086a340c1378cf280df2e04037447388e631ac63c828318e111ce239827b05123252239cca304fe3222081c10308e634d40888da488e7042ca5e444591ba39446d5810719c1081666a8cd9040a334a11fc23f024a0c4a129c637014a094a21cc0a700ba009220dc6f306850ffe24c847287f739a46a782871c410fde5a38c5e86ab0d542e243f3843234421f1c9bf078a26a21e0ca8d07f50e6e0a8850b1eda19021b1c3eb0ef1040e7288d4f020636aa19cc02326c62fd218ac55722a1017e0ab84fd0b9219bc02f8676802f152400b8fd0860b061c4c442d18bae17ec10b861685831a7c6c085a88323145c0df41898d1a358434a869082c31adc35d870081db17642198a1e81cb424437a40cda136298407289ff004616548d18a470e2645640668385168651cc2a6854f24c229a43e586e110de1f7c64e40e582fa03b452380e501d32b6c0ca859d0f4e1c4c8ac839d1c7e1f7c42691e481cb03a45298a2f200a0ee407281610709039619c80e482c303a41b38a5281db03a4529874b01da25cc0748a5302fa29841d9870d02e228bc9b0874314c903b60748a5314c205f41d094210fea1ec45a540e98e061ce452382f7074a28bc439926e819b039428280cd02f9039600f8a6902c2007c07680e5012e27fa072c161003e21e40b880ed12e603a4072862e82c3008c00f8879062d03b600f816101da27fa0b0c4fd003e03fc0b08a470e26157c5854161803e1db452981710b3a0e8437988a9145e2afc0c887af14ca436c20f946b14b503b600f8a2f11ce2982066c097003e03345348fd30fd24d1451740cd86ea025c00f9349019a0e6c5ff40cd8b26208472e86d700da01ac1cd8160812f025c07680cd06ea2ffc0a58bf51042454c36b837702c32fb48338b00819b03b40668097003e294c4b98a690a9e164c530816102921fec1d38b6b145d05867e987e92326454c52d84f7180903b60668097003e03b4529851b02ae08dc1b98a0c81db033404b83750a36055c11b83771601033604b801f019a025c0768375058103b600f91a30b2a2982066cbd106ea291a04bc09728c603341fb8be0819b0bdc1d288bc812f007ca31839a803f007c38187390e760fd404b83e2803f03340b08bd12136007c0764161a136008c06682c103120582160d1a30b2a2fd2066d09b001e0332119c6ef0de216842438726819b008c16080cd28ee0e84a3a8be0819b0b0406683a70f9503361198023019a0e1416094770e6645641d38e7705a23f9c18a85110922198c832830485a3052436b882105a10c56119802322b203340a88fe7209e0ffa182c9d128e50b061198023058203343a542c184661ccc01181b1155651dc16083ef060a2f847e987e916ba2dea182d4771c8908ce2d7816181da008ca3b8305046605845ff423381da0c143a540ed804651dc8749301062a2ffc076854f0b260e141198b43156d0c56a0790e90db64c04011800f090e275418a89d109f23a2218ad0e90db64c040078365090d08ce0cd92190466490a076d0e90dae10b4a6489cf156e2e1c1e78bf501ae24cc17e84cd17da10e49b280ec860b1bcc86b816914ba422c89f8151029a203433c8363002611146ac416197a20e145fa94c7156e064c0b083c10dda164c2a784fb062a3fec3b78771095e4d8c297841b06090c5e39b831681db0fcc076426584ca461a374c2650dd1098613282609163099447048af84ca277209fc265027d22ae1328e0a831709940c541a3834603b2452c90f01d915f6132857c91434f0c07646a98d5203b244fc9b901d9225e80480ec85ef0bdc076489384ca2292447c2651bc1078613281e0911b099461d488984ca2b3a443c26513b1068613281a09103099463b487f84ca278243ecae101d907de0fb80ec90f72bc4076487784ca40f243acb3301d90ad613282b490e709944d7487184ca231a2f9c2650be50efe13283be90df09944a9486b84ca4072434c26518e50b7e13282de90cb0994a41486384ca378a42cc26519c91f4e13287d29037099440d4855a18a03b2429d18301d9213e1328b04909b0994548484b84ca4682423c26518f92116132949490774a2c0764831a8ca03b2415c265234d1e1e1328786901f0994a56480384ca515a3fdd43501d91f7e132934a8fb3099493247cf84ca4e823e6c26522751f2e9a080ec8f4f4b7407647a584ca31223d0c26518d91c5e132927a8d1729cc076468384ca45c2330c2652031197613292628cb30994907465784ca45f22f2c265228917561328fc48b7f0994810457784ca406a2adc2650e2d121e24380ec8a23196407642a3854603b214fc29f01d907760ee80ec8a1f099481b4297852e03b214ec29d01d90a8615080ec85370a6c07640cf819e03b214cc29901d9))) (q (q (ReplayFast.packedGroup 6 0x17241f24703835e35f40d547018dfe18da377c6bd0d7645d2375cdd90e020a3413b8d708dd33b6c670411b8236348421a8fa6823710c408d46d9985e315c1408c5a850b0a147368e550502354a142c285051a1baa142ce4d050a3522338c28118b1195e5f4814b1491194e01d8cb68c4b082c3c845a58b4a33440888cc08b4b044c0868d3e8b0b18d42d445739bd62fca2b7c0db0add151e006853986ea05ba11fc6ab047d14bea3985731045131633d866e828f051c13143e38066177423c865286bb052c0b7433787c247bc81c40698aca3aac03486db06510a961528c1305590cce19b835d1db20ccc75f435d86920cbc7b940c39fce030a037c1cf03a6071200dc86f1af1003600d816f001a0dac4db400d8de613144e283e3003605bc006838d0abe426c4e6884908fa41cc37089cf06ba11ec3f687bf0ed6125403786252255131600d816f001a0e34370836b136e419c1bb898a87c7003428d838c80370034a3b838c801b0f8c84d89cd1fa61fa4424801b001a25f431484c487eb0f3c297400da992003200dc3e3213627342a78593136e006c5a1897c803721247e7921902a2053433d801a87c7426c4e6859307c627344df8849234625f42e9800d07b50f8e1f183f4898b273c28f89a887c71fac7f883e287eb426c4e6859302de154c2d243e382de052c389819b0aa614141f189cd23fe06ac79191591c7e1b5c0a18fe723ca47d414d8c6f04c90f8e38987370e461b5c90089c6803726a44e489b7139a0c244e3400d801a26fc0ca89cd109205c41f189a9037e1c341fa867b13921d0c4e3400d803614e491683ab001a06544e681a9098a271a29cc3db24591316424866f0a2e052456d89bf13521c343a189c90cf6140c0a7838d22a6271400b899087eb363492143e5835e06a4922849687ab36841d284c513250f4e0208892874b2c1c4c68b028747346c395828904de34221c3cdb3020a35521b0c6f30aca1c1a18fc04327090c6676586c31da90c162a386ee85e74c0437442cf9fce19649ec411d899a04743b287ef28410b367088ca085930bcc57f42878e72211a05dc4330ffe20043da87551c8602ec6eb427d84ea392a125c8bb0e0d092616782d705da0c120c5c7e304fa0a041438c6a82df062c4b3816f04921cf42c283610db221cc93a87f1070d09260c5896704921c0c4b242498492062c4b3873906f605bc1fa83a512c221cc125424982de033416689608317062c4ae816f059225941248971200203341718720849305bc16489650746062c124895c8593062c4ae816f074e09244b8859920021cdc6548656849337f41718e730e6a03320c5c9610316259412481c107a6259c18c859d02de0ee4164831f0f0e20ac0668539195e323435786c3094a32b4338896c8493062c4b283d312ce0c640b7883907562584164831f019a11f41c68e770a9e0e9c8ca418b8632062c4b386ff02de062c4b3924306f621a490c83870cb21ce4394418b82de0ecc1d1818b071a164c2a78878831720e423e80cd0492062a0b7c2f712ce05bc0c5c36712c505be41c818b2002080439a847d10a625c43928729071a259436b85931042468c0a4895d02de06ba0c5c6f305ee259c4b083b9019a4014124866912ba06d440a818b12e2159439b915f16a61c1a18fc24912c64e6c0c5424984920c6684d897084931a144b09005077219a40c58799216a43344b283d7205609240e0418b8fd212c44b5416fa136065441c87110e261c3c4b288c1063e06a40a485cd007e4e8c337851702de259c0c5814f06320e320b7c2f702de0f54934431992ca161c4b883a11ede0c644b186f307ca4f12460c71312ca1c2c39c873512ce03341d08b4c87cb26444b4915312d50c7e0ca81ab034e006c00581950b3a029c4558fe90e2605c44b28963074a062c18c8f2312ce1ce418f418b87ca06540d49243107238fc791818b1182029c1b38fe902e2258a460c55f002e017a0c5c55f0dc206540d492430b3a1c4c0c580a9114208cc02f48bf80a6009243ccdf5232920de39a81950de62c9c767913f211638d4611417b906e0a740bd8837008213f4281853102b221e245ec23b061922de2f9829c8ff71fec65d48b58192009243cc58903511fee1418c968fc721e413e46ff8fc618fc3fd86fe8fc71ce43fd82f7035e1f8c32c8cb08fc71fec3f148b398fe32042c84879986e09ec619486f9e860a1c7594115822a093a435c45d25d6101c21185c6909b33d41378d06907747d450a47fb8e721fc63d991f505751476115851c803b00743b847e38ca20bda3efc50b0ada2b923ebcd2f1a3209dc68347cb8eda32dc17b47c7835649440cc825a8f8316ec42547af91f2008c58684cf13251dc67208e6904de38823b6c045008206ba3a5cee105123eba39dce211d060a24734445788ae1be404d4733932a1ccc13b82891d4d1cce797826f1dc51cae676827719ed1c066cb82751e5d1bd60d781ab0072125a377cf371f3a09bc77646c7892e06aa1c8c82b07221a421fec3fd15dd090612085d08d3f09dc6cd46919056211483a825a8d1b194443582aa81a349440cc80d08b87170c508467990ee002ca444647915e1c92125c24b244503460688e168adf19c42b745c384d247d413544f78b8613da27dc72309f61ca231bce731d220a24714462f8156376a314c56d0e6a) (ReplayFast.packedGroup 6 0x94c84d81b7079a03ac1e280e9019a27d41b98a09046e295c8fe859328ea1ef451243c581d2020c84d80eb07890f36041909b01d603a456d8083078b0d9c519425384a6020a1dac04507b50ebe314801e861f192c39343038772204c1e582d70a4215c48ca41b58dc2295a074c375010701140748be90dc2011484d81b5036e020c49080e917d20ebc4e289091492155c5f6942f0fde20643f490b5284e2df486682d90cd22f1c39c869a836b011449080e908fa2fa2074c045213606dc2a785930a0a020c7e987eb1fe203a436b850d0292425c32b40e9808a426c0db8fd30fd2164c0418921036a2f1c874873517da0bd407489c50e8201140da8bc721d21cd44908083213606dc7e987e917da0bd45248fe70e2605c41eb902b0f820c6c057837715f21bdc43b8486836b011484d81b71fa61fa485a854f0b26020c386830f175205c45be90cd078a0ed45f688370e6a266c524837715f1020e0228083138a2ab484d81b717ca239c5be4083808a2ab45be81b5178e011484d81b71242468c0d985931752020c5f48a4908fa51345f641b5808a2ab41818b7d213606dc4908be50b2a06d45d48b432892384c1268a48836b01140da842d149106d6022909b036e2f942ca8921289a057485290f917da1fa41fa80fb036a11040dc866509ca034c2548a8f08da1cd426d90e8876b011484d81b726c22f943a184408303003c89f908b0de606040a683b51f9e1c840d543b592fe027429a40eb836e0f341da94c928ee10b455d838d01d62e2a1dac3cd04a6007c0f181b70a5e3f3c484840101de034c5da838d076a1102297c253079a007c0db947715762ed429784cb08490f360db81e304a6007c7e987e905ea0f342e142f59f9e03bc17a45c39fa61fa446b869d12fe147c4d543cd83c60f3217ac0d30a8a1102132c3b90a9e0b543c742538e261a141bd81e305ea1cd442993a9260243a432a861909b617dc1d38cab19523e347cd83bf0bb2184c79085c30ffa1a9c3c68fa104a6374c928915902420992077cfcf22e64864077850a84bb196436841b7808a09745eb8beb127e180455e87fb14b206dc7e7425d808a0dec5f5893f0fc6275c3e58abd032a1e9c921809d0196145c428825d17191f2e0228beb0f9601145f587e313ae24fc8708083176d1f8e0228beb074220043f18abc90030114400837b127e3f3c8a19243243205343908dfa900301143e58bea8ff701141ba8bea8c03494430087fb01fe02e442980230ace2e3428f93ca8ff70e9c3f147f1819e22d23f1cdaf171918064eb92510c021f2e1ba8a588c0324fc30047c7808a2e52041c083227d1106220909b181911062208ab912721f1c52a8fcf02ca4864921814d0e423f923e3c04506ea2f9a220c04517ce11045e9837514aa4b24a3b8c0a888301145f3844106ea2952220cc0308821f1c4e944418336110473b9467168610b45d947c791ce2e223e0c3d7128508de28d9073008e08da3dac6b30d6a1ed223ccd1508f233122e2c19b274d118e2e28462879328641a4834b07920a0469e47b59f1a347c2188f948f3f1db40f241c7832a071a2b9c0450ae6133470d430d808a0c321c5c04507151ce63258fe68e030e9c6fe46ffa452333a2e3c55d0b8d19fe0ca924303524c8c01f866e8b23003c009800b2416128a245c5a10e450f6602283d885ef0bf41a5915284f328e413c40458e72011438082f6856b1f1c93a4279891609e415a8ed484f309e49ca448b9e9609e47b140e781ce19fc2c842bb8aea3faa022c7cb0dfe011439c82f70576122c1c887fb1951122e64c8cab050632f215dc7cb008a1ce42454045808a0aec39c88b721d11e666cd8ddf020234ca37fc2bb008a0bdc0e0857781561f046ed42bb808a0bdc37f82ce856b09fc736404585ee1ce4439873905760bdc39c82b500820114404857710b51e462c1869e8ee31c9c32c81ac891709a417b42798506122a13ac27504f11d7e7c78f2d04de3b823a4c7491e5609bc76f4749851209dc752467f8b06321c45940e781ce314a31ec6af0cfd0d061a0833d1d950146085805081c73a6477f8efb01c6359a244ced11f263e6446f8d1c81c718cc69d4001a0e21e4c3af80a10912041405e800101c518ee1bd9024882f10ac20b42f18f420a5a05fc3750199001615b80bf05e200143a4879e8037006c93845998cb2166438f8d6c8037006c13d82811abd173e628871504c9166638f8659128d13be0078482834b14440ce86ff0caa2e5431f908d0a21067631f8511003a04bc41d40e798fe09bc654401da2be18f428886390c7e19542dd80e7231e212c00e85110b76212c0ce81a50b96404490b419d8caa144407385bb1096173c5148e3f0dfe18fc8228c51025621ac3168dbc81cf47d42e786550c7218ec31e85bb0a2218fc2778d6b0ee2039c065856681cf0674073856689df16642cd84ef033a212c63a43d59dca3e541378f32874b0f541d2898f09a62c323c3cdcf1b8518be087880a8a1f010428785bb0c5e42322e3c5c7029e004c9a847658eca20fc7f3886886633fb4198476583fe3f9c42287268d3f16240cd869084eb09d479c828d1ae909d613a869e86bb0d741c64755899e1334011473d885644aa395c51725e51c8601b80a7117d051e095830a816702cc0a34361917a0a7a034c73706c243ac034470f834e)) (q (ReplayFast.packedGroup 6 0x115c73442678d6600dc18d9388843b087419b8267010609241ccd09b0fb9087619b82671cce15d470e8e6b0bb60c44726821d08560e64064840b03921e0c3f392bb1cde0efc38f8506877f1a8c62e8c5b066e0efc1ff871b27390efe73491010f5d0e6618888890575099e73580370aea38741888e4d001a324c41a8de50856113471d8e691656099c0858e2f1b4e07440ef9388866f0cdc0c382bb07321ecc3684399830e032c3a842bb857628521c8c5dd08ea1edc2bf43819e2e13646e043578aea0d5c685821f1d610d5e112821919e10cde063818710a2317462d86bb073230220b5c013014e05aa190c187033a37ca18dc5e3258e15ac95a8447001e058c390431186160a8200ec5ed030e00746f9421d9c3a087473542499cd2399c2178e6a836f1ed40db41f78f2206a20eacd1d1f1610cc7cc41c399fa3be42198efc82df117425d80828023031c06581870b3a05bc3378311002204842818391211905be0ca81d3039e07540c391e502de28520cfc4eb010505be09081c282d705ac0cf40f181e20c2c2df8d51025e04ac22e808302de07dc2188e7a83ef03c41858d51025e3a020b7c0f1061635440958ce281e30a746a840b19b5204046a540ad876a174a02cc3db0739003684d816f015a49440cd81a903c601647f3887d0a22124414d82a1054647940e081430fe202c4354831b06b2120c00692cf085207d44548f230ada007c20d8fe5297e0d5c1248d2d0ace3242058c0ad02de494402c8fe7053602c41ed81c0816302b40b7925103c6066c0d480591fce0a6c8f281430fe2069c01f8adb0e5603c4924832080b302b40d3816f033606a4928803f0e26078c02c91e523d2095c149800d0db61b7c33186fd09b64b3c07383370e5602c433b8e3f0fb614c2073c6a90702140c0fb405982de066c0d491ef01ce00340f19251015a1aa40a187f1034e1b844298f230ada007c3ef8fe5297e0c4c124805909f2159c9678c9106ad039e0b780ad114a0f9c00640ad815a1f1c0b7819b077e06a42cc825c815b1cd40b7819b03520efc32c9251007e1c4c98091f90f6602b407343bf82de066c0d49251007e1c4c8748fe7077e1aec3e687d90b9d0efe0b78fe702de49440d2819b035200fc3898df30f9a17bc3e385ce875f1c4c1df438d8866020a0c5c18b0ba10d7638988032835062e61c818b111906fe0b38497092606aa0b7d09b02de270c2a39477071a164c2a781bf136a21bc5a1897a837f003c2a383af28ee0e342b6816f2136270c00688ad12f6464c33489a682df151c0b7909b28ee21bc1c688b3037d05be007800d02de0ebc29c416f91e60f2c0b7808320ce1b5c370838d104205247fc835c82df0f2c00683b3001e11ec26887e90cda42d442f90cd12ee26b41ba80ef02dd0f2e386909b001a0e841e589b0916706cc5a08982837f426c4bc89b5259226ea02fc19500be06fa456c1951f9e03bc0d58de72321222e993808280bf06542af81a90356029c02f441f883e020a43cc9910105158e2b1808290df0ed48a1483d80764dc441e423f838a04ac0ff4045808a08fa435c0452579051e0228146859b01141664361808a0d822a3c0450a8d0fde02283f690d3011471343c1808a0f02164c04505910036022800c866f011419b4339808a0ce200bc045002d0b7e02282de827f011409f41c3808a070a1dec0450779219e0228e0290b701147024851808a36f2425c0451555212602292c4872701141c94847808a329a422c045126520ee0228afe907301144454837808a22b2415c045125d0c2e022830a862701141894823808a219a40fc04515f5204e0228bee901701145574809808a2eaa400c04517e91fee0228bf28fc7011449247cb808a2fda3e0c04517f51ef60228a4c8f1f01145e5478d808a2ac23a1c04517f11d060228bcc8e7301145274701808a2eb237bc04517f91a1e022892a8cd701145804657808a29c2314c04515f9184e0228a4a8c03011452845d9808a28c22e1c045140d15e60228af48ae301145cf4535808a2f22297c045147514860228bce8a1f011448543df808a0f7a286c04516e513960228b7e89530114571448d808a2e0a243c045170911f60228b8688830114511442d808a2ad220ec045156d10060228a9687eb011455943e1808a2a821eec04513e50f6e02283e0879b01145ff43c5808a2f421e1c045175d09f613e8d54865b13f47ac430386061d1447e43038e8a1c2417ac1a9242e065c0cd902485c71b442878284858b080439a8e9a811f023c0414253891a207c343841c846f011418582908373117404140fd9d1e3a242178e7e8127024c04140e1876e038425f866b24be06e407e941f0a5615e4a2741c7a31e020a0dbcc3d0d7212ea0dac1ad0172032406782c501d7034c0e340838106426c0db40e9874239a2041c08306ea020c07480eb036a28f40668735074239ca0dac0eb0303007c007862881d703ac0c0808301d228f41d0830314490606022800f036a03a4041947704a6060411b831d08020f7466b8a9884a7020c1d083b30d3a0c0c5c54237808a03a44bf818107b6174a0dac0e9154651dc17a90af17a903ae04180eb010603a40d381b5074251d451e947717a906d6022800f01d2020c47983bb036239941ee8237147a4b241e181b5065908de3ef908a81d70b8c38040e98106) (ReplayFast.packedGroup 6 0xe0409087c6805f01cc01780a78c7e221a017cd49005e4522039c02f055501061818041000900be1818005017600bc020c6bd0d6e05ba017c303000a029c017884f02dd00be2578005058e075c05d864b00820a3c3cb881719b6070c6b3804f0606360c01780ff025234dc0db8d8704a210cc10b80730e9e201495b869a8083001466d81c3017601041b08303000a05bc2f787c701fe04a46e48dcd1b762c7c43f82a91b820afc6e8404199b602ec2f781c30606038c0e5816f008221fc71781d505860af478f41d582021e1445c4041860601020e5c0bb036f0d8400240e3817617bc58f80048177336c0e18303036e0014736816f017639cc02080e31b063be47c487c7042e013c014808301fe137c37f863d1f15038e04187c701fe04a426f80e30daa1eec3ab81cb1b9a36ec10b8dd683971b543dd87572952080c18640e3805e34dc6c38d67009a085c37f863d1b1502ee18181b702de001435886c31cda070c66d80e307323e347cd8d8f1e023e8405d8cce836f001413381b70009070e0029031181200141168303061a1e9435e816e836f08ec18641a1840608b40f841098212043c69b40b59a2e372c08481011b09029e3e3800480b74d6c0d74005814e0b8c00285ed01da324c975855d09fa003c8fa8a390d66016c35c871b0e3e101c647853f0152189a019c45f0105001617180a7000a00cc19085ef00e31ecc50a4033800a0b8c0db808309d65112002c005001a336c3fc8e4c800b003417180a7016a06840028071014e0b8c75881a51be617ac7a4803318ce00fc1a68dfe80670b8c0538c89001600cc7a541a18bc61ad4076c1a51be502d617191f5014d01c635c8070814f0a1486188650265001617282cb05c211f40b78005184e30a468f86b91cda09b44588d00800b0b7407f816f020e39cc00286b91cda09fc05383d3038a11cc63280b50341029e3c393e31b6901c60068f4b1a3e09e408383d31ba500ce8cc871b27bd00b61768868800b01c4002802d0d8613ac19b80a7048500b603886b90d5a1b0c01986d11c3a38bc66d82b11cd600b4105403380e200cc27380a7810640d4020ccdb1cd610cc733403380e21b0c00680c5000a010435c8e6d0d5a1a149f18893006610ac0538e2f056239ac0768e6e821b09b410a40a79a1633f468c8d010bae09b42c24033810640d427881c303aa121431981db0066342c68082b713821eac136878a806719cc66f82bf1e0d001603886b91cda1ab43618685055a08dc002800d014e336c0198e4c81db18cc2eb8747039500ce0868d871b16175c3198cee800b1a1407f84eb206a020c0e181d501da342c6628d1508f200cc00240ed809e0a947a280ed1e810a9615b8c690bf909466c180ed1b0d08de03886b90d860a12053ccfd1de604346b3407180e2029c09d816f066e090c81a8881030d08562eb85a8814f01c40b7800d05ce085402180a7046e073c81a8f5923ba15749e28bbe846f01c400682150486016c3648243001a085402d81c505ce4abc736816f0086224c2508237184e30a497e4237846e044c9558c9f25f908de7a28ef31e86237c7584215842a08dc7a1810f1aed08de089810d1b0908566858d1702223312038c6af0d760c6c128830b1cda01c421582d104a20c2c0068e6d046e38bc08782151b160a742444215821e08540788ecd1b0e00b41fc82930ef20fac78d421591be085211bc30b0d0a3bec7c98f8f0bae333c2a187ff1e321dec11b83250631038e7cd8d1f042e3c02038c3bf04a205bc209807122ea0d42038c16f077e104c1288bc106161abc0718293202e0e9468b8dbf00e1038e357816f206a09441528e6d06161a14071848920020c2c34283a506ae345a1dfc16f0086371c00642a58d760a941a8c3a51f290a2e7ac92e9083217c43b2425182de0c0c17d41f184ce0a2c0f8816f04a20c2c3a2824484a3099c800828b03e239cc35d8e6d0d5e1a1417d82511cd210ac1d2425184a20b4667e8d191a3a345c66787f70ffa11dc1f58cc505263402128c2511dfe3bec77e8ccf0c5e1ffc6b3877b053a0c9474c42519cd6003416887fd0ffe20143bd81cb064a08546df82371d9508566e385d7053a0a4c2448d431d4507c614582670d0a12bc36186bd0d623e6c68f8f011cda3e8402785fb0bae094417d8399199e150c3fe8f21100a07c410a83511f0a17947b74399860630f2128ce6d1a3e1a14185825106af0bfc18c425185220a7479082511b1d0a2e1338301060e0d5c361812f0d7a13ac14580830b7e30f21abc307060203fc133868502de16fc18d8f9b1a3e3c047ca8ed5086a176c0168a1e86370c1c180816f0b7e0cdc188c6bb05550b7e61a869f03550ace67e8d1d1a2e35ec66642a58dde4f6a133c6bf1ce5040e09b8103001903460d781ab0b1e03443b693fb209e1c9a068c1ab01a2163c2c1858924a20a92099c13310ba0032105c04f0bf6082c82d421d8e3e465a02dc337062215d40068e4d1c3a0874062835719b61fe401686b905be0a6c71d805b1cd6176c8ad87790f0620143f287e70f3a38bc33e8e6f0d1e0acc95d84f31fbd016e19b83111c9a003410e8cdb0ff21ae416f80cf06ae03142ba8e1d22aa399c1cc842b08a6110c2058c5d18b61bec37c8507001e016c2a581410fe1087619b83111c9a317462d800d006e08741338da70216)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae400d802f0f66149a017c00d059a15cc22e91dd25d5006e00e80730156001413c86b90d661c7c32d800d079200bc00d804702d61052055c01d015647d405d86b903c102ee3a28073003a4584017c005001a117401782e105020b3410b40ab8d6a1acc0e786550cb60014039800d003a47d432e85d50c36120c27d86cf06560cf42d2402f88ba020c05580bb005e343a05dc42f086a3432055c45d01063d4c68884311ea1029e00e828480e700740538feb03ee01cc05380ab0ab61c9c00e825c8153314438a80a90e362842058ce2104f63942053c09d003a05bc50a409da3ea01ce00e8285046a007403990c30db22232039c01d0ca600143388c30803b00740398651003a4ce440181ae810f02c466e4073915e007403982df02f60b3c3b885830d2101ce053801d813a04bc00e80ab0ab6021c39385f300e61cea04ec01d0156021c179809d000a01cc63393e3008602ec0e586bf0f8d02ee05d801c813b04ac4444087803a02ac43b401d80e6046c07680cb0256021c0d28859064200742f7819c810f03b4095811b00e61ccc043813f01390676002875f08ba020c682826f0dd103b6185811b00e603b43998087013a08e409fc251010640d409f40ed8616046c03980ed07aa1aec3e340ed834a2164039823904a217bc6708083206a03b435d8fb308663eaa09fc1c30009046e08d86bd027d046e09f86c304161ca204ecf2d1f5e09dc7c740878dd6168c3994073810e020c04e800d0992134c8df82cd1722046c6d780731581046e04e800d010e46fc0ed409d813a05bc08d809d010e020c0ce85e30bda06840958650834300140d081b708623b741378f28836f213400241a1893200120cec11b019602741908650823702740658871010e17a465f9035010600441ae83c107be046a04ec087010602740d09035109e06740958d448343020c0ff823f000a0e8c218843507fa079c3a4419d800a06843eb81b7086209dc794409d833a02742ad87270be60706167825a833b021c04182ab025604840558d63000a156c39394970382156c37d8724810f12bc116800d0196021c0958237033a092a11bc4af010e08b4006812b04a2001409080c7200e032c11b844f0cc220fa128c5a304a1021e116800d095e021c11a884f04a31d1422e4235846a06aa125cdf310b22cd211bc237074e0ce425f84b50ff508de1d383391026132c3a142358b12160c2c7819b0d19021e065808700f602740d59251032e125c38b81cf0f9e07fa0b5c5ab095e001422e8047051647741d3857280e706542ce92430352203c01f85cd18ce22ac0b5871300e508b607f87c70b56026a10bcd93198e365410ac45d071906ee07d90b50e5e1cb4332852d0a4a06ec23287e083e32c348f88b1083ab109437b87010f960c2424641618c020dac1e141079c32334c0838da2828b339c6d88e588137085404d81870589026e04d821503e21cd40b0800f0db61b7c98084f70652227c36583650c3e19d4278409b8e6a085434582c503e2058400786db0dbe1b8406582fb27064c04067872509ee0ca42c386630c320514041809b03a908560f8873502c2082c3238274841717cc31b41f183e2058438e865504021cd400786e10c4206bc2c8880310ee49d20f8c161001e195430c86df0cc61b6c32f82010e6a47d43d98a3901960c2c40d86bd001a18841ea942522f6020c166918109a628da0edc3a70599058639a87290402076c8fa81611471076e39a872902c21cd4394820103b609e20f0d1f503b719e413541758f660aea0a2c6f1019e03240078569145652c43548517028a05d412583b5151221820ebc56b0105075644a8ce8828f396c74486991d1d03c628e88eb07e633d2071c19b073d032e18080e30d76032c6a28301060e078418080cb0622038a065c0e30d861afc35786bb06020c1c090833701e2051c0e990590f3616ec065414781c61aec18083070d5e1afc3618121066e03c42df883e81e3051c05c845d010607540e08c55034203c20eac14708ba020c05c81cb18aa03c40e1cd0504ee070a0e5c45d01061d2c0e182890dd1070e1b68fa88383070421a842f19e60a2469441c1836e0a2476e8ee919ea13646db41b79a5e10c47d641a1886a10bc69482771a05032e065819b230a10642e381a881c7038c0d081c100220f6c07193010cb6195435b86a721d21c4c0f1819b060e06841cf846306aa0d648bd860c8343038c980830102df027443b40e380220f04180887301c60f7c18388630645038e002812b04ea32fc93a407382e20ed2008c011248501063b98082805f3d3c2198f52800b0c0c002802f0082168c0b7812f0f8e0014020802f0606168c0b7812f03420c2a020c005005e01046b180730d5630242f187d280e700140178041060605bc09786b10f8d0106002802f060601cc0b7812f008202ee3d982870c8d01ce002807304ce1f1a039c005005e048409780410176080c11a87b31cda01cc1598d1d0d12345a039c041000a00bc09780bb0f3618c43d98e6d046a080c09083031cde01cc7c38dc91df21a243ea40bb866e39ca039ce6d024204bc73484d91b4d01060398041000a02ec3e3830302de178c0208321005d02ee0398041005e04fc00240739c3a00bc0028e6d060a09cc7908073025e0a1a039ce6d04e60014181802f07463c840b78f190d7e) (ReplayFast.packedGroup 6 0x3f4c3f487c9011e45cc3c780710a19006684d8267213614bc0668019148200bc00889f101c22882017ca3f0032290423380cd0b2a476c3f487c9162e288200cc52f147e03342658019083e00bc5218ae90fd203944f88255031a50fc4d18bc284ab14bc07289f1019a28fc265802f14862ba43fa87670fd203ec51084812722063c05c81aa81cb033451f802f148614bc2ca801104ca2882017ca3f019a165407289f1002200bc8ed40e5947e033412a84b0803328fc0668a7f0fd242d4072801914410396072851b02ae079c137cd7320e503960668a3f14fe1fac52193ab22a603940a486d70352443c3258470805f1fa485a8a210032065400887ef1032166c51f80cd09961c640f3846d23a2183c01740198a5e1c2c334801884c34e342e8423f8aca08fc2d6415b8ada445a047c261036a06bc0a8800f0356125c00780a7036a023c1b3815b227e2e8a0add09b019a06bc0a488210dae004c0ad4181827e152a0adc005267206bc007913f0fbe0c740688727053e3272047c1af02a2052400780a7213603343a0808f0a6a07dc8a981d7017d023e05387412136033404791530a6902060408fe4819b1484066837315ed03360ad8181155224245ef8165019a1f447f290970126052460d40cd819a099e04d801e819b450c1d580cd123244a40778bdc8303033429081b10ada51dc0c08bdf21fe2f742cd8367174a05a437988491086152c20f8267268a2de2133c7d1068a2f6a066c0cd15ee148413383791489099e48c856d04ce2e948c8908b00ee09ae0fb850a84d306d4068426786d22bda0dac005030d03360088521019a001411b83d907cd0336066815b948a0dd429040cd8ada02048c8408d811a16b2054c195000a06d200fc0a9003d025e8b986c08047020c99a81c0803f426c0118267078a09a400f80cd06d60e143798097079a052c7e990930fd21fb436b90b50ed60ddc335847d239614b487d826a812f426c00f80cd06d60e14379809702e2008c134859d20e6146c4548403029211f42b787c102b6107a135c11b013a1c12133c09715b6099a134c011012d099e1c2836b003e0332130c08111e503fe20f84a6813303fc04c425d81fe209204ac0ff0129096e07f8c6684a303fc27a40f581fe03d207bc0ff01ed093607f87f2849703fc189413b81fe0c2a006c13b001904d609a800c826f04dc0064139827200320c6c18d0019067e0cf800c81230244006407b80f60032047c08f0019061e0c3800c847f138c006412982520032090c1210019049e093800c826304c4006412b82560032096c12d00190216042800c846f0be4006407980f20032063c0c7001901de03b800c824b0494006401180220032065c0cb0019068e0d191e8805f157c01740b1816239a211ac00f115908ce2a8854c845b08bc41e410d8d2a043210bc27d1ce5030615d90c28043008406040b3872a02ca034c00500d1084643583f6825f04bc18f420b800a21f2100c005054d07de00281a6834700140d141e7800a22820f0c0050401076e0028490813310ac04c41cd885610420e5c42b0825020e23080828387116404141c188b6020a0dbc40f0105069626e80828343112c041419d889a020a0c6c4df0105062e21f808282fb18ac04140918122020a0bdc61d010505e6311808282df1124041416b88aa020a03dc07b010501fe03f80828117022c041415d8aba020a09fc4230105048e2108082823715a404140ed801e173492140c38a0a0e2205fc00f0c8102ee00282328157001419440a7849a003204bc0a70156007c0be8097019902ae00f80a7019a057405f80a9108a02ac3f480bb01861c2c38983c51096064c973876f0f461cdc18b83cd10024cbc3e085b302f2020a061c0a70152033405587e901761f444228737062e1c8c1e686d718322002055c0cd02ba03ec05540bf8152029c3b480fb003e03340ae80aa8177008c9a68800815746ac23e4097a892025c1c240a9803e02fa053c01f019a0dd420e409d8c5a020a046c08309d20032034c00f00d10206046800c80e312dc9bd40559b2234946ea404980aa012488c878880ab073c2fa8f59206a157400286e104661c1200dc01b007a00145e0807f00aa053400781a70049015600d803d178201fc00785b6803b0d046fc833b1c1d006e00e803d00aa10642f8801b1fce16f44424055803600f403880550e1243f428980812272005490b915920490206002800f01021c3a02ac071003a006c3938fe7013a2b4c02a917e813b0074061801b193901ce38481ae80e3007400287a702461c248874055802a0cc200ec835039a006e01e80051eb240d400d829f05460a644188081003900be3708210803b15740e780050e1d006e81a801b0f1202043848f590aba073c1f2401ba06a17d47ac832d039e001439385810b421bc42ae81cf00aa1c3a002c01d05c60014329801d03161ecc0398005006e319c00e809d0151001600d8005003a01c40178005003a11cc0e28c65031a001400e81c518ca11cc1d7802f800a00742be801b000a007483b8a14803708d4002c01b005e00740028ea12185006e017801d06e2029c057801a814f00bc039800d003a2172017c577003a4232002c01d000a00bc39a87250e221c4c1308268805f0014053401b803a0ab40e08370800b400400283a7015601cc00e82790d66)) (q (ReplayFast.packedGroup 6 0x32c741828d05220bec71080e51d0a3a2435f8e810132272c3c1874d100d02667408e21015e3cf4111805d1906338465a8adb013103963578e888183036416381d3018103667348005052e0cec71040c1815a040c058c0530de902b646c800c81371a5c56c406f828e1b3400f4051800a014402b80d10172061c03784d301360b5441b80ac81372b9c453854115d6077c1268775140501be03782d527c22b9c80b854115d501be41d881f202e1504314405180a2015c06382690162071403782d50136030457384cd15d90306074801881370b545738aed099a39a471083e91cea0e3c1978e5e80df0144058806f00ae034404d80cf019209a406380b91076207c16494211c423a0c3fa85df0ece03041bd84a901b2045c06980d70cde195a06cc057018e0b2473492a10efe1ea41d440c180ae031c41d805104d2034404d881f28421fd43b387e901f60b2406080b1038a01bc06780c90172006406c8dab022e4abc0478e851c120bbc71840d981a619bc32b91a50951030601682688163015c068809b00a209a406380b90c960a6c058801f05da0b6441d881f059212c42ca8e211c821fac3e2885508fe11a42359061039102c6068809b05360144100409b80a209a402b80c701620b84164405180ae03442ba80511cda3a0c1f6809b018e0b240c38c550181026e2ba8e830136061c264881e813715d43d085bf129d01460e7805701a2014404d81870f4216fc1418248813702e404d8e6907da02b640f85410c52077c2e1824d0ee9026e34b84c909a612f400f8b0d19362c22028c05701a2014404d8187015a031c3cf8e8107da0b22063c5630b5902b63cf8e6a81371e841418e6a80a303442ba860f011e026c0288187018e1984060405180ae03442ba860f011e02b4060888f05061a0c1708e691c5e01446d340ad852e38ec0728e408137015c06885750c1e023c136809b030e02b406c8e3101cb0fb484d82c881b34a9430380e4815b39a4717810b254a369a04dc6350219015e02b820301b2030443a809b024e080c056409b80ae036407581c51176026a075c203025a15d4075412d80ae026c06c88bb0ba1026e101809b025a02b466c8139003e0bac0c441398406026c02b815f02ea04b4540813882eb080c06c80c100ae05d43598874831303641b882030182061a0bac09b133e22ec02b415f8406036406080570d6a21d209cccc319b235fc006412d840a049e0938209041e3862093c09b043638b206cc0d901d7026c0758e2d04323852075c20d040e386206cc05704060bc4068409b80ae03ac101805701360364540813281d7181410192da8137015c30282030136386410f92db19b1039696d80cc81b3322c02b40cd888a04e204dc20301a2026c0ba86d08137080c06880571c1218140c392db0432041a04cd07b04c5015e04d80571ca608ac04c8cd880af0b6c1018057015b15d4068409b999239f47294099845a0b6a02bc203044e026c05682db07da08941068ce31c66015c0fe803b0c0e023c7468099024e04b46d68d510eb60ae473d40998c0e023c02b8c6118c6025404c816b0c1605a496c40ad844e3a2a047c189011d026e1138e6a811f1b2400f4037872e0062017c41f031a070200cc02f06ee0062017c08f009241cc01b80ad2136033401780190a6a25443a0408f813600140c380ad046e0ab4017801902ee076c047800b04de1642047c09b000a061c056823704c20ab2017c09b011e00bc066408f813a046c07280d90dae414404740e5813602440028237013a0064047824703e603941ba874081cb003c08d870e811f023c00c83750ae103668498018815b00641ba8578813700dc00c809b06ee15e204dc09b006e14d204dc01906ea026c307809d099200640368559011e15c403480cd28421fb43df876b092a10f420287408137023c2b88019013601b42648069019a50843f587ed1fe21efc3b5849509fe1d0204dc08f0ae21bcc08d87070e0a1b5c00c87370e6a1b840668755240a1d02047c08f2002026a047c367011e0d3c28780ad07c1023e00c808f28920332047c1b1003e0d3c00c8a89011e08fc017836f0f1e1b8c29a408f803e00640d8834f15120dbc06c878f111600640d8834f1512429c3b483d902be43ec19e8e64811b004405c80cf019203ac25540898386006c041403786ea0062017c5630119006600c909b0199006600c802f10de0392017c0190ada08d400c803711e6003c033808f00fa024c044946b09a6125c3fa876704ca00bc0478aa523662dd2132c08f28d61fd43b387ed0f7e134c070802f0b3e023c8568aa70136099400f81ad05da44d2070c55505fa101436b843d0c1e106a061cfcf248603bc6f340378032030c070803702d2056c2b0826582921bcc0b4808f0b3e003c017809b003e0bb456f82558b3e026c00f94210fde20642b6915310421b5c1a1860f02f2180c1878914806f00dc07040e58b3e00bc1b3808f28ee026c5d1801f15121a72070c02f06ce44fc4378a94818700640178367227e2e8201bc59f0136007ca3b81b1005e0d9c0478a890d3a2e8a017c50f03be1d0401b802f07c244fc8e18570806f143c0ef874103ee00dc285807d11e500de2a785931fa61fac7f880c30a1e06bc0d48037092e14d403f840505ee399a017c50f005e01c60fb850b243100be29a89090e82) (ReplayFast.packedGroup 6 0x65401a92eb26b606b201ac1950b3617b40c5816f09fa06dc822871b0e32003c23786630ced00b600f8037017a166c2f68013033a01240169381054213f401a87090e364e7424d810700b703141a48144806b007c2f6821c805b00d401b80bd034a004c0d0819d02de01240d7935b005a02b4122824a806b00dc05e81a50026062c0ce816f035e4944099935b0496003c3878c47010d007e00f92eb00b5007e01b80bd0bda062c0ce816f09fa06dc00f82950542017401a80b7013626940ca81ad001e13bc2e485170cee1824032409b8c720ba201ac05d003e0a840098037033a06ac0cd803480bb007c01b80bd034a004c125819d034205bc0248245005b01740e8870e803f00dc0db80bd034a007c2cd8047002606840ce816f0092029414d92570936026c0168439032e053c38c871d21c500b6121802d1e1a3d7c6898ebb1dee3d941b188c8814b00dc009819d00922eec0528896817b004c0f082508137026c1af86a5038902c62c68057a40e4e040d64047802600dc0d0819d0092011c0248037033a068407840478406092c36183f0802700dc0c6819f034206740b780490022061c0d780470e1202c4009823700ae1742009c18720a206bc0fc81fb002600540308609017e05640d58583084d02c60c381af0e124ce43938049006e06740d08187015a04a411b81af008e062c9ad8153029e069c007802500ca05cc1c540ad84860342052d3dd27b100de01b8187035e011c05e85ed1ae500f69ec8262806f032c01b803d014a02bc2f8820a814b012415693d90bda1cf201ec0370196012401e80af0b7610341a9403d806e032c02482ad048217b426086b91ae600f49f38bba806f032c35e86c301d2029401b85f1082e144c0578d73035a2104004800b032a02c2052c049014a02b40ff403781d2032c35e8049006e07fc06c93ad1ae503662dd81a704c500de06580e900321b0c06c8049025e02bc01b85bd2746093a074c04924a202bc072c5f111f9036606586c301b206ac67580ae81b3066c0ca83de819b30b45378c4c8197426c12e40c1988230ac0808c4a817b06ac20b910e816736646ee81011a6102c665a8034815f010c6b940ad8396073400592c0814b010c0e54045808a06ba051c3c107be0cca050c5f11ae5026e24e8250810f0f6454480868133003c055409584ba027201bc883012a00da04bc01f0eaa135c1d087fa812b39841bf837d1e2901d600f875509ae2522037c01f0eaa130c12f4057a54604ca02ac08b00fe0092029c685049501460b38180809f33140828ccc808b011c381403587820f7c02a400d82ce0032014c25d04a2046c20f8676801b058c3f84003803e094460a84c300e5000603985b11ce6000472d800500a2000c0888d55001a01bc151833b1c51003672d811319d2015c11e84511c52502473f81c90bc200d43c087b9001a10240be8754801b132426987fa80070004002818703d20034058813680030114065800119d2000c0188d55026a00a494f8e4b042e028c11b829f017a38a43ae87591a9a1d4c74785e320de38dca0183eb009e362474985ff070500c600282a080070114065801f000601d40c3400380e60114065801f1d221a4c747800119d239cc6aa81af051a11dc11b80030eba409c2bf8e7f008e1c242f38e95209a0d247144001808a032c00f8e7300e604ac0928d55000207647488693051a3a3c11b8642800304ac6aa81251b66028465f8e29056a00c414a80bd1c961d640008e93257e38dc10385b4808b01cc0028045003e014c32586b70d4e0a7c150840d10f63a3c7498e29035e043c67480390132088491d4053800a011400f82fb1ce601cc04b8d55035e0e1c0878ce90072014c04a814d01e60cfc0ff936f1d29025e7488005008a39cc039829d052638a47258635012e33a41c883491cfe3a5438480a4812f001414e8e290192011400f82fb1ce6026c6d98615023e379c04b80a5868e37ba04dce91000a0a4c7258635053a38a42ef8045003e01cc0528e930d8a41c422887951cfe1d3421b809a814b1aac95f8e8f0c4a38da022c0730d0a135405281d91d221a4c7478045013a2142022cd55070e043c0228ce8814b01cc26a84cf09ae16c42618c15083e0014325829f052a0a8443d8e291c964fd41c3810f006209c42528ce90eba4afc022877d1276456c747407583b2358c03a40918122003204dc5df08ea1d8204ccd7301f901ce8b480050132026c11c80731c820a7c7418635053a353c05183e30f1239e204dc0a50092026a052c09904761e7a04fd2510031026e7408ce1042a39e204cce51000a026405682a31d06338402881dd00ae01cc7208e69013608c471882af009e0cfc19e83271d0e37a472f880d23de0dec1a781ea813702b40668e5100a239a41238439067a0c9c8b38de881333944002805103ba015c0e780731c8239a4117823d1c623a0415785fb067e0cf41938e871bd2397c0a1880d23de0dec1a781ed013e029401280531b5501ce03980991c420364734832f1cbe02cc0d5409981b2001414882991ca202b47418051047a026a039c0d91a9e007c04c8dab0206032c0808ce100e60a4411c813a80e7036404c810307f60a547448e83003e353c7108e690d7e1abc7408e850c660d24743807304424a72039c0730759026600f80d91a9e39a40608e51253e))) (q (q (ReplayFast.packedGroup 6 0xc0238005030e1f8c03bc1f7267206bc0a8850b00d706fc034c0771fc9011e84d8003014e184c3fd8557008e20240c484e4808f000c3fd8069014e184c3f184e501560564023808880d3000c053861300de01a43fd8fcb0fd21fd407d8767026901a600180a70c26202c034881f00d6000c053861301ae1392034c00300d20dac40440d780de02ac06b83cf1d6d029e00187e3014e077c21240a78006426c3fd810115d21fa43fa80fb0ece029c09ac4e500061fec40581010153469405440a78006426c3fd87e301de3f3c40980d302f9000e00180a681f3075c01140a78022029c07c909b158103e605380f92136297c00289490006061c04f81af034e04463ef80a481f3029c09a90d30e1a1ddc419811121362e42053c3750006051421280a713ee000c0028187013e19b410984af01f20b1c048414586ce000c28281351c8a27dc54d80051122061c0fb81af0a1601dc89f40a7801e029a078c00501e104d6002800301e1047e307811e8263046c01741238302139208cc18709fa1c3c408813481ef06340e340f381d203ca021c0130086096a042c073036a04c4075808501a1026600781431f8619ec07b4075813201d40bc817b09150266019853302461b7c36d809881e7038c009841f0081017e20f80e2807f0654037924303ee06a405c803f00be0462025c04b01d9017e069819080070d9c1ba805f01e6000c84d8a5e825b4d143b180a9815204b2001c06f2136003c0018ac115ba0eec0a28425182a2e446d7934507a21f4440a8067067e0cf408f84b30c1e10cc2b68403083e00ca001d09b01de000a079d09b1779017e1ba806f0b3e017c47d8a3501e62a6c07780e300e503ce1dd947701e5017e1ba810d00de017c0d1805d15ba1094114854f0fea1d9c0ce86d7104205240438c7b02b5017e002806f00be289c085802713ee01cc8c9801320e6109202fc86d00de19b44fb86f302e2069402f8424834b3f4c3f490b5022e289a0d1cadd084a0ecc0cd419d8e4e192c2b690510c1e0672079c19b0849025604a80f2805300a407940e981d203ca071c0e301e5000e00180f280a7014c07941a184a603ca0cfc4b101e5067616080f283371a74079418b85a603ca0c4c8ed01e50606a2680f282fb15140794175919603ca0b9c66701e505be24f80f282cf303c07941638a3e03ca0afc4ed01e5056625c80f2828f2b440794145a1fe03ca09dcaf301e504e629d80f2826f532c079412fa90e03ca096d39101e504a69df80f2824f123c079411fa3a203ca08bd0cd01e5045621d80f28227476c0794111914603ca087d2a701e5043617680f2821719a40794109896a03ca083c4c701e5041626580f28207133c079410189ae03ca07ec61101e503e626880f2818f0b5c07940ab85b203ca054c0b9013d022604480f2812f01bc039408981da02a203ad0eb0db605ec055406f81e6135408d80f3099e135c26a84af018e1fec0078075012e03e407984cf09ae1fec03780ef128a2b0203ac0f3099e135c26a84af018e01bc20f800f00ea03f452f81f70112027c0308335029a01540e040fd81e6133c26b84d5095e031c1ba87fa80eb03cc25784d7099e405c03a87fb03be03e61ba8a5e81ef172c3698e9e81e7426c1334085810a01e436340f1830e027a048c09101a103ae002818703d102d61dd83b913dd013e05a8109009d0256342809480531a1401440e98d0a0972071c68504a1000e3428002812f1a1404b40758d0a01d2037c68500dd0066071801880b3016400c40e781ce0062072c37b10dd03661bd8210819b40e400c401786f6005a065c39d003103160f1801881830dec44240bd86f60ef205bc37b10cd02ce1bd885a8163479400c40af959a0062056c37b151102961bd88f281470dec423409ba9920062043d3d9003101960d1801880c3456400c405d8e26006202dc19b0031015e1bd83de80970dec1da404787ae006201ec1dd009500de12b8018806b02bc0d5402d80e6004e84d8012804f2b6c00c401f8b3a29bc07c8c448027012447e80130092145417a4013803e012404d80130086093c08a8158803f004c9c085c10b7a0324021809b006e06740b78537030a46447e18086802700b400f8013006e062c02481ff006a009c20c80b10012002c65a84ad0c8a00f2013c035004e094400940358092007c156802d008e004c01b81a1033a05bc2dc80650d0a069402d86b105f61b0c02e80f9019a00d43cc80c100ae07f483481fb00c20d6c5b340658092007c2dd81ff00ca49449f34065a4a200dc00982510092007c032403d8092007c0ff92070832002c01e409b8136012400f85f1270207fc0138013005a00dc0c5864504b2094420c82e9001232d204dc049003e17c49c081ff013617c4131800b0831026e38493d8810f00b400f80491fce028a032c18b03fe1924256868100161cfc20c405b805a004c01b819d0092069401380f90be2016c326810680b7016c3618ef080bb1a1435886c31dd63eec69882ff1f79015e02b8d691b3a34e416181ee80af332c91d8f04804f00dc0d28685003e011c00981a1033a01249c08419055a002400580270d620bec36180f7016600d48ad87830fce209c02b85db0c2e17e47df40578bae185c66785f703fa3c1201acdb919f204046b2402d809203940ca8056803f00dc05e801f005a) (ReplayFast.packedGroup 6 0x142c99c815100d5007e84d803300fe01043f480fb006a007c02b80f100f2025c04480d30a46012c01782c70141015e0a3805702d2031403d856d28ee1bcc0228087029202ec0528b9300ca00040218aea80af031402e81df01962db41d580ae808b001403d80b9019e03240018067017d007e0198069003e0264078402f800a061c0d585830b124fd499c81af01d603440178132803f0014019806900e6004c0d89073028e007a01ac03300821fd43b387e901f601a405480f1006601043fa87b1008a016402580348067426c03681b1012200cc087817300ae03c403780e31d09015e0b9810f00ae012c7c04033800200cc03180f1008601945764063800a00cc2b6800100263a5c5cc80910362015c040807b0366010c5b7805302d21bcc0314081800a000400980bd031900ce0028001095e0204078801701d24d1409d81d7102a019c0194081800a042c00080131d2e12bc05a8117030e0634416882f035e4ce47f88819001e05240a8818b037e02040f8406d800a426c0d88a2d00b2031c0368a630002004c02b907314ce02d4002810b0002004c2578045031a02ac0428a0b046e3d32036c0c70326426c516805900da0254295852d014d031e078909b145a01bc0964043800a03a40498042815703f40c58815103a42d43e187310a5202aa05ec08500963df205ac1930e1a04e2006c0b50019000e08e80028177095400140b78466000a059c1a1000502c600680df000502be0cd800c8157059c00140a7801a037400140a5a6660032050d1950019027651b800c8137057c00640998cda003204bd47f00190256094800281230eec006408fa35e000a046d1530005022684c800c810b101400140838b2e000a03fc595000501ee086800c80f30ec4006406d8212000a034c105000501961b9800c80bf0dd4006405d86ce003202cc3b700190116063800c806f0ee4006403587de0032018c0030206054c5368e970dca1b7402480a1006a381c0aa85c4804b00345168137006e1eb2000c025008a000404b80590d4200c49fa80f68003009404b8001008a016402e81212672138202ec045000203fc2c584e0808b009420f805d010606e40eb815d012e00140c3804480bb016404b812b024a4fd407f4025804a000a02cc059012e06d202cc003012e0094048404b87420032023c5030fe206aa021c0e9013a03ca020c19f000500fe00181050b2a0232017c079007216ba016c7f50ece00fa012c10700e5005e074805e801b000c0068017004a040c017802d0e72426c3008ae90fd242d408b8440805b005c017802d21361802016c0430082053c0ab8017005e208c012800d028e00b41ee87bd02e2230c2624043802e00bc2ec8043001a012c0204043805e003400b81b307b901060178025001a005c0d481af033206541ee81470c02405c0218518805f51dc00180250206003401781f70082051c57487e90fda42d43df90f3001e011c0728400808f000c89f908b00ce0534070805480830034020909b105607dc088908a8083426c00683c301ca06cc216402fa136003437b8687028e00b41fa80ef0f95009600281f7030e06ac99c81af032e00bc0a8800f037e01a40124037a16a045a017c003000a061c0d781490356063c008800d0e1a005c41180b707ba426c3008595020a00b43de802f0e722ba48a987e9031a06ea017d0730036011a016c0030b2a119c093400d8006426c00280c5005a077c0fb809f00c2142c0068149005e042c01b86f7003201643ef913f1076019c03f80fd022900660018005013e061c08180c501de043c0718cb3003100de001909b018a00b40ef806103ee142c002809f001a05240c3802f11ce00dc1fa80ef0136075201bc00302062ba48a987ef03ae01fc09f88190067047c014402f8006121c246915300fe3f92016c0032136005c22086010b2a04140cf812f0fd217640b1802707b900a60418013006500860748072802f000c01681f7000a05dc84d8017003e1c340108e3f005202f41e380b30de610b42a9814b020a496c89191530fd2100c08d81750f1a107c43c86a902da06bc01c8041038200bc04a80a48053000c0bb909b002e00b400f80211c7e0014014842d0dee05bc0b085530e861bcc01b81870d523ad40368878806f426c014802d0dee05dc00b801f085a052c0c9870d035e1c0c0228039006e04e42434037800605bc3a180370fa247c40984037a16a045c2434029800605dc84d8017005a007c0108e3f0e1a07dc2ca81050aae496c18a88290fd20fd437386ed029605d48a984010f1a107c08d859b0a9605b43b689968043000c4158839078e431a00fc005013e033c0c380c500c2017402d81f71c7e3c8c0a181410c9e03340588393006e0a4c14b829b07b601942bd86fd0dbe136c01080e703ea2ee40bf801e802f07dc00281770b3a065492181a9019e03b400b805d004e03140c88e3f0032026433f81bd00ca02c4149829b09c2023a00bc003000a490c06780110206426c0fb8177001e38fc00b802900e500b6001800500f6040c0169072803306540d48005019e07dc00781910ba6167402e8027015e026400c407b8006003c0fb8005030e06bc2e4808900f6041c0424089801e011e00281872672079c0d5858320e6157c37080bb00260462001c003008e0044405909b0ff6022409186128113)) (q (ReplayFast.packedGroup 4 0x8c0e08a6d02a6012431d8e06803301bc84d80208017000c84d800b01d2000400d81730031006e84d80e90002001c0048003158600c456281cb005d002e00380150012005c03781d7027e002c07c81c114da054c56e804920be381a005c005000e04fc00b81d70052003c84d80130016010c03a86fb10ae23f2005c1d72319001e00d80610036426c001800f00e2005c025800701d20072003c0050016227444c807b00de00046708f431c1e2b0c07a802b009e372c3f882930542013406a80db027a3c6473680070f264b8200ec00503ae426c00b8003001e01c400d8013003a033c01e8032803b003c2d3800b800a002c06484a28037003c1354017801e030c037909b0036005c01c803b011603a400e401b8006426c03e8032802f0014001909b00363a5c562800f092e011c00b8ac301c600bc049803380ca29d200bc03302d2426c2cd8001002e03a40b586f30a9500ce84d800300ba2a72017c0830aa20214059808f016e0d2c2844003805e000c2b68045013d000e017807b00d2426c0fb807301b203a40eb80030a7a15240b48165014602b472780530126003c1cd8182800700bc84d806900e603a40eb807b006606bc0c280b900ce000a019c02f213601a403980e903ae07dc0a68151001e015405f402f800a061c0d781f7001e) (ReplayFast.packedGroup 3 0xbe426c002801f0012000c4fe8069001627e4000801320e627ec57487e9216a27bc006811700b606a40a4808d015e001a005c0090006007c05889ee8013426c004800b00060272005c011001e01ec03f802d0225002684d8003004e0054008800b0012009a00ac04b0049002e002800f2136004403d819500060eac07681ad007e00dc516400980fe012c04d4003803e000a003c18d0001000e002909b0006001c0088187113601da003c005213601bc00b800700120054005801903ae04fc014801b01c6166c0258e7300861bec37c81e501821404028401b83ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26235 : (runProg 6 (evenMask 217) (s26235,get4 s26235 0) p26235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),Z4937,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5779,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z7232,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z4196,Z177,Z177⟩,⟨Z1109,Z5215,Z1109,Z1109⟩,⟨Z1967,(R Z6348 u64 64),Z1967,Z1967⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7383 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z354,Z4492,Z354,Z354⟩,⟨Z1243,Z5378,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7538 u64 64) u94 94),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z606,Z4778,Z606,Z606⟩,⟨Z1471,(R Z5544 u87 87),Z1471,Z1471⟩,⟨(R u109 Z2320 109),(R Z6983 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3495,(R Z7773 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1004 28),(R Z4968 u87 87),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u107 Z1818 107),Z5853,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2665 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4240,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,Z5258,Z1137,Z1137⟩,⟨Z2038,(R Z6580 u94 94),Z2038,Z2038⟩,⟨Z2867,Z7412,Z2867,Z2867⟩⟩,⟨⟨Z382,Z4554,Z382,Z382⟩,⟨(R Z1304 u90 90),(R Z5425 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2213 43),Z6856,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7604 u64 64) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4808,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1520 26),(R Z5655 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7044 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3589,(R (R Z7795 u64 64) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u92 92),Z5005,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1866,(R Z6098 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4328,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1164,(R Z5287 u102 102),Z1164,Z1164⟩,⟨Z2058,Z6714,Z2058,Z2058⟩,⟨Z2885,Z7438,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5465 u102 102),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2236 107),(R (R Z6917 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3308 124),(R Z7653 u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4853,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 Z1585 63),Z5689,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2510 113),(R Z7098 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4068 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1093,(R Z5032 u102 102),Z1093,Z1093⟩,⟨Z1888,(R (R Z6274 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u126 Z2778 126),(R (R Z7349 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z320,(R Z4388 u87 87),Z320,Z320⟩,⟨Z1215,(R Z5329 u87 87),Z1215,Z1215⟩,⟨Z2083,(R (R Z6773 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7474,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4737 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1409 u92 92),Z5495,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),Z6942,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3388,Z7682,Z3388,Z3388⟩⟩,⟨⟨(R Z931 u90 90),(R Z4879 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5739,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2532 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z4943,Z992,Z992⟩,⟨Z1754,(R Z5792 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z7246,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z181,Z4212,Z181,Z181⟩,⟨Z1113,(R Z5223 u87 87),Z1113,Z1113⟩,⟨Z2006,(R Z6458 u94 94),Z2006,Z2006⟩,⟨Z2843,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z360,Z4500,Z360,Z360⟩,⟨Z1247,(R Z5390 u102 102),Z1247,Z1247⟩,⟨Z2176,Z6814,Z2176,Z2176⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7572,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4785 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1488,(R Z5552 u87 87),Z1488,Z1488⟩,⟨(R u109 Z2324 109),(R Z7005 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,(R Z7777 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z4972 u87 87),Z1008,Z1008⟩,⟨(R u107 Z1830 107),(R Z5996 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2672 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4260 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1145 u94 94),Z5263,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2046,(R (R Z6598 u64 64) u94 94),Z2046,Z2046⟩,⟨Z2872,Z7418,Z2872,Z2872⟩⟩,⟨⟨Z389,Z4564,Z389,Z389⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5446 u102 102),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2222 43),Z6865,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7613,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4816 u87 87),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5663,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7060 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3602,Z7819,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5012,Z1042,Z1042⟩,⟨Z1874,Z6160,Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4340 u102 102),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1203,Z5303,Z1203,Z1203⟩,⟨Z2062,(R Z6730 u64 64),Z2062,Z2062⟩,⟨Z2889,(R Z7453 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z459,(R Z4630 u102 102),Z459,Z459⟩,⟨(R u26 Z1325 26),Z5469,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2240 107),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,(R Z7658 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4861,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,(R Z5709 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2514 113),(R Z7138 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3680⟩⟩,⟨⟨⟨Z156,Z4084,Z156,Z156⟩,⟨Z1097,Z5043,Z1097,Z1097⟩,⟨(R u45 Z1898 45),Z6296,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u63 Z2796 63),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z331,(R Z4400 u87 87),Z331,Z331⟩,⟨Z1219,(R Z5333 u87 87),Z1219,Z1219⟩,⟨Z2093,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2093,Z2093⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7480,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4742,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R Z5524 u87 87) u102 102),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6958 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3432,(R Z7699 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z941,Z4890,Z941,Z941⟩,⟨Z1627,Z5755,Z1627,Z1627⟩,⟨(R u113 Z2552 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z4954,Z996,Z996⟩,⟨(R Z1778 u102 102),Z5807,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2647,(R Z7263 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z186,(R Z4222 u102 102),Z186,Z186⟩,⟨Z1122,(R Z5230 u87 87),Z1122,Z1122⟩,⟨(R Z2018 u47 47),Z6470,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2850,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z369,(R Z4522 u102 102),Z369,Z369⟩,⟨(R Z1251 u87 87),Z5403,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2180,Z6824,Z2180,Z2180⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7584,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4793,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1506,(R (R Z5561 u87 87) u102 102),Z1506,Z1506⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7015 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3521,(R Z7783 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1019,Z4992,Z1019,Z1019⟩,⟨Z1850,(R (R Z6040 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2681,(R (R Z7314 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,Z5270,Z1151,Z1151⟩,⟨Z2050,Z6632,Z2050,Z2050⟩,⟨Z2876,(R Z7425 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z398,Z4572,Z398,Z398⟩,⟨(R u26 Z1313 26),Z5450,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2226 107),(R Z6877 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7620,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4821 u87 87),Z724,Z724⟩,⟨Z1575,Z5668,Z1575,Z1575⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7066 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3619,Z7834,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,Z5016,Z1065,Z1065⟩,⟨Z1879,(R (R Z6236 u16 16) u80 80),Z1879,Z1879⟩,⟨Z2757,(R (R Z7337 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z296 u102 102),Z4348,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1207,Z5317,Z1207,Z1207⟩,⟨Z2066,Z6758,Z2066,Z2066⟩,⟨(R u113 Z2934 113),(R Z7458 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4656,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u28 Z1362 28),Z5476,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2244 43),(R (R Z6927 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3352,Z7668,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4868 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,Z5713,Z1599,Z1599⟩,⟨(R u113 Z2518 113),(R Z7142 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3707⟩⟩,⟨⟨⟨Z161,Z4096,Z161,Z161⟩,⟨Z1101,Z5198,Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R Z6314 u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u63 Z2807 63),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z344,Z4470,Z344,Z344⟩,⟨Z1224,Z5353,Z1224,Z1224⟩,⟨(R Z2097 u102 102),(R Z6784 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7488 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4746,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1421 28),(R Z5528 u87 87),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2300 45),Z6965,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3463,Z7708,Z3463,Z3463⟩⟩,⟨⟨Z960,Z4926,Z960,Z960⟩,⟨Z1660,(R Z5762 u102 102),Z1660,Z1660⟩,⟨(R u113 Z2556 113),Z7190,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1000 28),Z4959,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1782 u102 102),(R Z5823 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u124 Z2659 124),(R (R Z7295 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z190,Z4233,Z190,Z190⟩,⟨Z1128,Z5249,Z1128,Z1128⟩,⟨Z2025,(R Z6492 u64 64),Z2025,Z2025⟩,⟨Z2859,(R Z7402 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z377 u16 16),Z4534,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1255 26),(R Z5420 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2203 u110 110),(R Z6851 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z3185 126),(R Z7599 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4802,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1514 u94 94),(R Z5572 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7030 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3536,(R Z7788 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,Z4998,Z1027,Z1027⟩,⟨Z1859,Z6056,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,(R Z4314 u87 87),Z247,Z247⟩,⟨Z1158,Z5278,Z1158,Z1158⟩,⟨Z2054,(R Z6688 u64 64),Z2054,Z2054⟩,⟨Z2880,Z7432,Z2880,Z2880⟩⟩,⟨⟨(R Z404 u80 80),Z4594,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1317 26),Z5458,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2232 107),(R Z6900 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7629 u64 64),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4843,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1581 63),Z5676,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2506 113),(R Z7081 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,Z7843,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1078,Z5024,Z1078,Z1078⟩,⟨Z1884,(R (R Z6248 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u126 Z2769 126),(R (R Z7341 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z309,(R Z4376 u87 87),Z309,Z309⟩,⟨Z1211,Z5321,Z1211,Z1211⟩,⟨Z2072,(R (R Z6767 u16 16) u80 80),Z2072,Z2072⟩,⟨(R u26 Z2966 26),Z7466,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z509 u90 90),Z4694,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1399,Z5488,Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z6934,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3372,Z7676,Z3372,Z3372⟩⟩,⟨⟨(R u26 Z894 26),Z4872,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1619 u87 87),(R Z5726 u102 102),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2525 49),Z7160,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩⟩,⟨⟨⟨Z173,Z4106,Z173,Z173⟩,⟨Z1105,(R Z5208 u87 87),Z1105,Z1105⟩,⟨Z1962,Z6334,Z1962,Z1962⟩,⟨(R Z2834 u127 127),(R (R Z7377 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z350 u87 87),Z4480,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1239,Z5373,Z1239,Z1239⟩,⟨(R Z2101 u102 102),(R Z6792 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u124 Z3083 124),(R Z7532 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u28 Z573 28),Z4772,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1430 28),(R Z5537 u87 87),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u45 Z2310 45),Z6976,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3488,(R Z7722 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z983 u87 87),Z4930,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1678,Z5769,Z1678,Z1678⟩,⟨(R u49 Z2576 49),Z7196,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R Z4938 u87 87),Z989,Z989⟩,⟨Z1731,(R Z5789 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z7239 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z178,(R Z4200 u87 87),Z178,Z178⟩,⟨Z1110,Z5216,Z1110,Z1110⟩,⟨Z1969,Z6356,Z1969,Z1969⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7384 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z356,Z4494,Z356,Z356⟩,⟨Z1244,(R Z5382 u102 102),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6811,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7539,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4779,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1477,(R Z5545 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R Z7002 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,(R Z7774 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z4969 u87 87),Z1005,Z1005⟩,⟨(R u107 Z1819 107),Z5972,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2668 124),(R (R Z7302 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4254,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z2041,(R Z6586 u94 94),Z2041,Z2041⟩,⟨Z2868,(R Z7414 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z383,Z4556,Z383,Z383⟩,⟨(R Z1305 u90 90),(R Z5426 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2214 43),Z6858,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7608,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4809,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1521,Z5657,Z1521,Z1521⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7053 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3591,(R (R Z7796 u64 64) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5006,Z1038,Z1038⟩,⟨Z1869,(R (R Z6106 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4330,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨Z2059,(R (R Z6715 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2886,Z7440,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),(R Z4624 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5466,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2237 107),(R (R Z6918 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3309 124),(R Z7654 u94 94),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4854,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1586,Z5694,Z1586,Z1586⟩,⟨(R u113 Z2511 113),(R Z7109 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),Z5037,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1889,(R (R Z6276 u16 16) u80 80),Z1889,Z1889⟩,⟨(R Z2783 u102 102),(R (R Z7351 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z323,(R (R Z4392 u87 87) u102 102),Z323,Z323⟩,⟨Z1216,(R Z5330 u87 87),Z1216,Z1216⟩,⟨Z2084,(R (R Z6774 u16 16) u80 80),Z2084,Z2084⟩,⟨(R u124 Z2986 124),Z7475,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4739,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),Z5499,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2273 107),Z6944,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3392,(R Z7684 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z932,Z4884,Z932,Z932⟩,⟨(R (R Z1624 u87 87) u127 127),Z5743,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2549 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z4947,Z993,Z993⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7247 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z4214,Z182,Z182⟩,⟨Z1114,(R Z5224 u87 87),Z1114,Z1114⟩,⟨Z2012,(R Z6460 u94 94),Z2012,Z2012⟩,⟨Z2844,(R (R Z7388 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z363,Z4514,Z363,Z363⟩,⟨(R Z1248 u87 87),(R Z5391 u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2177,(R Z6820 u94 94),Z2177,Z2177⟩,⟨Z3105,Z7574,Z3105,Z3105⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4789,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1489,(R Z5553 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2325 109),(R Z7006 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,(R Z7779 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1009 28),(R Z4973 u87 87),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1837,(R Z6026 u64 64),Z1837,Z1837⟩,⟨Z2673,(R (R Z7307 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z226 65),Z4268,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),Z5264,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2047,(R (R Z6600 u64 64) u94 94),Z2047,Z2047⟩,⟨Z2873,Z7419,Z2873,Z2873⟩⟩,⟨⟨Z391,Z4566,Z391,Z391⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5447,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2223 43),Z6866,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7614,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R Z4817 u87 87),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1572,(R Z5664 u102 102),Z1572,Z1572⟩,⟨(R Z2482 u110 110),(R (R Z7062 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3613,(R Z7822 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z4012,Z87,Z87⟩,⟨Z1044,(R Z5013 u102 102),Z1044,Z1044⟩,⟨Z1875,(R Z6166 u64 64),Z1875,Z1875⟩,⟨Z2734,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z284 78),Z4342,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1204,(R Z5313 u87 87),Z1204,Z1204⟩,⟨Z2063,(R (R Z6732 u16 16) u80 80),Z2063,Z2063⟩,⟨Z2890,(R Z7455 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u26 Z475 26),(R Z4632 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1326 26),(R Z5473 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2241 107),(R (R Z6924 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,(R (R Z7659 u64 64) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4862,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 Z1590 63),Z5710,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2515 113),(R Z7139 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3682⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,⟨Z1098,Z5047,Z1098,Z1098⟩,⟨(R u45 Z1899 45),Z6302,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2797,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2797,Z2797⟩⟩,⟨⟨Z333,(R Z4404 u87 87),Z333,Z333⟩,⟨Z1220,(R Z5334 u87 87),Z1220,Z1220⟩,⟨Z2094,Z6779,Z2094,Z2094⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7482 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4743 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5525 u87 87),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2277 107),Z6959,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3434,(R Z7701 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z957,Z4894,Z957,Z957⟩,⟨(R u28 Z1630 28),Z5756,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2553 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z997 28),Z4955,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1779 u102 102),(R Z5817 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2649 u60 60),(R (R Z7264 u64 64) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z187,(R Z4224 u102 102),Z187,Z187⟩,⟨Z1124,(R Z5231 u87 87),Z1124,Z1124⟩,⟨(R Z2020 u47 47),Z6476,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2852,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z372,(R Z4524 u102 102),Z372,Z372⟩,⟨(R Z1252 u87 87),Z5404,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2195,(R Z6828 u64 64),Z2195,Z2195⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7585,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4794,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1507,(R Z5566 u87 87),Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z7016,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3524,(R Z7784 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,Z4993,Z1021,Z1021⟩,⟨Z1853,Z6042,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4284 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1152,Z5271,Z1152,Z1152⟩,⟨Z2051,Z6662,Z2051,Z2051⟩,⟨Z2877,Z7428,Z2877,Z2877⟩⟩,⟨⟨(R Z400 u80 80),Z4574,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u26 Z1314 26),Z5454,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2228 107),(R Z6880 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7622 u64 64),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4822 u87 87),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1576 63),Z5673,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R Z2486 u80 80),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3620,(R Z7836 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1068,Z5017,Z1068,Z1068⟩,⟨Z1880,(R (R Z6242 u16 16) u80 80),Z1880,Z1880⟩,⟨(R Z2759 u62 62),(R (R Z7338 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z300,Z4350,Z300,Z300⟩,⟨Z1208,Z5318,Z1208,Z1208⟩,⟨Z2067,(R (R Z6764 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R Z7459 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4660,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u28 Z1365 28),(R Z5481 u102 102),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2246 43),(R (R Z6928 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3353,Z7673,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4869,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1601,Z5718,Z1601,Z1601⟩,⟨(R u113 Z2520 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3708⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,⟨Z1102,Z5201,Z1102,Z1102⟩,⟨(R Z1939 u102 102),(R Z6316 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2810,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R Z347 u87 87),Z4472,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1225,Z5359,Z1225,Z1225⟩,⟨(R Z2098 u102 102),Z6786,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7503 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4747,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5532 u87 87),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u45 Z2301 45),Z6967,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,Z7710,Z3464,Z3464⟩⟩,⟨⟨Z970,Z4927,Z970,Z970⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5763 u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2557 113),Z7191,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,Z4960,Z1001,Z1001⟩,⟨Z1784,(R Z5824 u102 102),Z1784,Z1784⟩,⟨Z2661,(R (R Z7296 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z192,Z4234,Z192,Z192⟩,⟨Z1131,(R Z5250 u102 102),Z1131,Z1131⟩,⟨Z2026,(R Z6500 u94 94),Z2026,Z2026⟩,⟨(R Z2864 u64 64),Z7406,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4536,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R Z5421 u87 87),Z1293,Z1293⟩,⟨(R Z2204 u110 110),(R Z6852 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z3186 126),(R Z7600 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4803,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1515 u94 94),(R Z5573 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7033 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3545,(R (R Z7790 u64 64) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,Z5002,Z1028,Z1028⟩,⟨Z1862,(R Z6066 u94 94),Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z263,Z4322,Z263,Z263⟩,⟨Z1159,Z5279,Z1159,Z1159⟩,⟨Z2055,(R Z6698 u64 64),Z2055,Z2055⟩,⟨Z2881,(R Z7433 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z405 u80 80),Z4596,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5459,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2233 107),(R (R Z6901 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3304 126),(R Z7634 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z750 u47 47),Z4844,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1582 63),(R Z5681 u102 102),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2507 113),(R Z7086 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3641,(R Z7845 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1089 u87 87),Z5025,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1885,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1885,Z1885⟩,⟨(R u126 Z2771 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z310,(R Z4378 u87 87),Z310,Z310⟩,⟨Z1212,Z5322,Z1212,Z1212⟩,⟨Z2080,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2080,Z2080⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7468,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z512,Z4696,Z512,Z512⟩,⟨Z1401,Z5489,Z1401,Z1401⟩,⟨(R u107 Z2269 107),Z6935,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3373,Z7678,Z3373,Z3373⟩⟩,⟨⟨Z906,(R Z4876 u102 102),Z906,Z906⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5727 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2526 49),(R Z7162 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3716⟩⟩,⟨⟨⟨Z174,Z4108,Z174,Z174⟩,⟨Z1106,Z5210,Z1106,Z1106⟩,⟨Z1964,Z6336,Z1964,Z1964⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7378 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4482 u102 102),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1240,(R Z5374 u102 102),Z1240,Z1240⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6794,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3089 124),(R Z7533 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u28 Z579 28),Z4773,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1466,(R Z5538 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z6978,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3489,(R Z7732 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z984 u87 87),Z4931,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5770,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z7200,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,Z4940,Z990,Z990⟩,⟨Z1742,(R Z5790 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2605 113),Z7240,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z179,Z4206,Z179,Z179⟩,⟨Z1111,Z5217,Z1111,Z1111⟩,⟨Z1996,Z6428,Z1996,Z1996⟩,⟨Z2840,(R (R Z7385 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z357,Z4496,Z357,Z357⟩,⟨Z1245,Z5384,Z1245,Z1245⟩,⟨Z2155,Z6812,Z2155,Z2155⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7565 u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4780,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1483,(R Z5546 u87 87),Z1483,Z1483⟩,⟨(R u109 Z2322 109),(R Z7003 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,(R (R Z7775 u64 64) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1006 28),(R Z4970 u87 87),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u107 Z1827 107),Z5984,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2669 124),(R (R Z7303 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4256,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1142 u94 94),(R Z5260 u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2043,(R Z6588 u94 94),Z2043,Z2043⟩,⟨Z2869,Z7416,Z2869,Z2869⟩⟩,⟨⟨Z385,(R Z4558 u102 102),Z385,Z385⟩,⟨Z1306,Z5443,Z1306,Z1306⟩,⟨(R u43 Z2217 43),(R Z6862 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7611 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4814 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u26 Z1524 26),Z5658,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7056 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3595,Z7797,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u92 92),Z5007,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1870,(R (R Z6108 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4332,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1172,Z5298,Z1172,Z1172⟩,⟨Z2060,(R Z6722 u94 94),Z2060,Z2060⟩,⟨Z2887,Z7442,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z446 65),(R Z4626 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5467,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2238 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z7655 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z775 u80 80),Z4859,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u63 Z1587 63),Z5698,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2512 113),(R Z7117 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩⟩,⟨⟨⟨Z139,Z4080,Z139,Z139⟩,⟨Z1095,Z5038,Z1095,Z1095⟩,⟨Z1890,(R (R Z6280 u16 16) u80 80),Z1890,Z1890⟩,⟨Z2787,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z328,(R Z4396 u87 87),Z328,Z328⟩,⟨Z1217,(R Z5331 u87 87),Z1217,Z1217⟩,⟨Z2085,(R (R Z6775 u16 16) u80 80),Z2085,Z2085⟩,⟨(R u126 Z2989 126),(R Z7478 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4740,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1411 u92 92),(R Z5521 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6945 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3395,(R Z7686 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z933 u90 90),Z4885,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1625,(R Z5753 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z994 28),Z4948,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1771,Z5797,Z1771,Z1771⟩,⟨Z2626,(R Z7257 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z184,Z4216,Z184,Z184⟩,⟨Z1115,(R Z5225 u87 87),Z1115,Z1115⟩,⟨Z2015,Z6462,Z2015,Z2015⟩,⟨Z2846,(R (R Z7389 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z365,Z4516,Z365,Z365⟩,⟨(R Z1249 u87 87),(R Z5392 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2178,Z6822,Z2178,Z2178⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7577 u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4790,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1490,(R Z5554 u87 87),Z1490,Z1490⟩,⟨(R u109 Z2326 109),(R Z7007 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3517,(R (R Z7781 u64 64) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R Z4974 u87 87),Z1016,Z1016⟩,⟨Z1844,(R Z6028 u64 64),Z1844,Z1844⟩,⟨(R u124 Z2674 124),(R (R Z7308 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4274,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u94 94),Z5268,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2048,Z6618,Z2048,Z2048⟩,⟨Z2874,Z7420,Z2874,Z2874⟩⟩,⟨⟨Z392,Z4568,Z392,Z392⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5448,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2224 43),Z6870,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7618,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4819 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1573,Z5666,Z1573,Z1573⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7063 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3614,Z7823,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1063,Z5014,Z1063,Z1063⟩,⟨Z1876,(R Z6168 u64 64),Z1876,Z1876⟩,⟨Z2750,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z287 78),Z4344,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1205,Z5315,Z1205,Z1205⟩,⟨Z2064,(R Z6739 u94 94),Z2064,Z2064⟩,⟨Z2892,(R Z7456 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z486 78),(R Z4636 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1327 26),Z5474,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2242,(R (R Z6925 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3328,Z7660,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4863,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1591 63),Z5711,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2516 113),(R Z7140 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3684⟩⟩,⟨⟨⟨Z159,(R Z4090 u102 102),Z159,Z159⟩,⟨Z1099,Z5193,Z1099,Z1099⟩,⟨(R u109 Z1930 109),Z6304,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u63 Z2801 63),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z335,(R Z4406 u87 87),Z335,Z335⟩,⟨Z1221,(R Z5335 u87 87),Z1221,Z1221⟩,⟨Z2095,Z6780,Z2095,Z2095⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7483,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u107 Z554 107),Z4744,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1418 28),(R Z5526 u87 87),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6960,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3460,(R Z7703 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z958,Z4922,Z958,Z958⟩,⟨(R u28 Z1636 28),Z5757,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2554 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z998 28),Z4956,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1780 u102 102),(R Z5818 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2650 u60 60),(R (R Z7293 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z188,Z4228,Z188,Z188⟩,⟨Z1125,Z5247,Z1125,Z1125⟩,⟨(R Z2021 u47 47),Z6478,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2853,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z374 u16 16),Z4528,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1253,Z5408,Z1253,Z1253⟩,⟨Z2201,(R Z6849 u94 94),Z2201,Z2201⟩,⟨(R u109 Z3150 109),(R Z7587 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4795,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,(R Z5567 u87 87),Z1509,Z1509⟩,⟨(R u45 Z2331 45),Z7022,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3525,(R (R Z7786 u64 64) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,(R Z4994 u102 102),Z1022,Z1022⟩,⟨Z1856,Z6044,Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4294,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,Z5272,Z1154,Z1154⟩,⟨Z2052,Z6664,Z2052,Z2052⟩,⟨Z2878,Z7429,Z2878,Z2878⟩⟩,⟨⟨(R Z401 u80 80),Z4576,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u26 Z1315 26),(R Z5456 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),(R (R Z6885 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u124 Z3301 124) 126),Z7623,(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4838,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1579 63),Z5674,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2495 49),(R Z7073 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3633,Z7837,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨Z1881,(R (R Z6244 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u126 Z2762 126),(R (R Z7339 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z304,Z4352,Z304,Z304⟩,⟨Z1209,(R Z5319 u102 102),Z1209,Z1209⟩,⟨Z2068,(R (R Z6765 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2942,(R (R Z7460 u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z500,Z4676,Z500,Z500⟩,⟨Z1397,(R Z5482 u102 102),Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3357,Z7674,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4870,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5719,Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R Z7151 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩⟩,⟨⟨⟨Z165,Z4102,Z165,Z165⟩,⟨Z1103,Z5203,Z1103,Z1103⟩,⟨Z1955,Z6328,Z1955,Z1955⟩,⟨Z2816,(R (R Z7371 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z348,Z4474,Z348,Z348⟩,⟨Z1226,Z5363,Z1226,Z1226⟩,⟨(R Z2099 u102 102),Z6788,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u107 Z3041 107),Z7507,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z559,Z4769,Z559,Z559⟩,⟨(R u28 (R u26 Z1425 26) 28),(R (R Z5534 u87 87) u102 102),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u45 Z2307 45),(R Z6970 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3465,(R Z7711 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z971,Z4928,Z971,Z971⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5764 u102 102),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2558 113),(R Z7193 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,Z4961,Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R Z5828 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2662 124),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z193,Z4235,Z193,Z193⟩,⟨Z1133,Z5253,Z1133,Z1133⟩,⟨Z2032,Z6528,Z2032,Z2032⟩,⟨(R Z2865 u64 64),Z7407,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4538,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1301 u90 90),(R (R Z5423 u87 87) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2210 43),(R Z6853 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3189 126),(R Z7601 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4806,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),(R Z5577 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7035 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3546,(R Z7791 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5003,Z1031,Z1031⟩,⟨Z1863,(R Z6068 u94 94),Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4324,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1160,Z5280,Z1160,Z1160⟩,⟨Z2056,(R Z6700 u64 64),Z2056,Z2056⟩,⟨Z2882,(R Z7435 u94 94),Z2882,Z2882⟩⟩,⟨⟨Z406,Z4600,Z406,Z406⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5460,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2234 107),Z6902,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3305 126),Z7637,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z764,Z4845,Z764,Z764⟩,⟨Z1583,(R Z5682 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2508 113),Z7087,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3653,(R Z7847 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1090 u87 87),(R Z5030 u102 102),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1886,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1886,Z1886⟩,⟨Z2773,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2773,Z2773⟩⟩,⟨⟨Z315,(R Z4380 u87 87),Z315,Z315⟩,⟨Z1213,Z5323,Z1213,Z1213⟩,⟨Z2081,(R (R Z6771 u16 16) u80 80),Z2081,Z2081⟩,⟨(R u126 Z2978 126),Z7469,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4734,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1407 u92 92),Z5490,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),(R Z6937 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3375,Z7679,Z3375,Z3375⟩⟩,⟨⟨Z921,(R Z4877 u102 102),Z921,Z921⟩,⟨(R Z1621 u127 127),Z5733,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2528 49),(R Z7166 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨Z175,Z4192,Z175,Z175⟩,⟨Z1107,Z5211,Z1107,Z1107⟩,⟨Z1965,Z6344,Z1965,Z1965⟩,⟨(R Z2836 u87 87),(R (R Z7379 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4484 u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1241,Z5376,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3090 124),(R Z7534 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4774,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1467,(R Z5542 u87 87),Z1467,Z1467⟩,⟨(R (R u45 Z2312 45) u47 47),Z6980,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3491,(R Z7769 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z985 u87 87),Z4932,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5774,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),Z7227,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3811,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z991 28),Z4942,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1743,(R Z5791 u102 102),Z1743,Z1743⟩,⟨(R u113 Z2614 113),Z7242,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z180,Z4208,Z180,Z180⟩,⟨Z1112,Z5218,Z1112,Z1112⟩,⟨Z2003,(R Z6448 u64 64),Z2003,Z2003⟩,⟨Z2841,(R (R Z7386 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z359,Z4498,Z359,Z359⟩,⟨Z1246,Z5385,Z1246,Z1246⟩,⟨Z2175,Z6813,Z2175,Z2175⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7569 u94 94),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4784,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1487,(R Z5547 u87 87),Z1487,Z1487⟩,⟨(R u109 Z2323 109),(R Z7004 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,(R Z7776 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u28 Z1007 28),(R (R Z4971 u87 87) u102 102),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u107 Z1828 107),(R Z5994 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2671 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4258 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u94 94),Z5262,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2044,(R Z6596 u94 94),Z2044,Z2044⟩,⟨Z2870,Z7417,Z2870,Z2870⟩⟩,⟨⟨Z386,(R Z4560 u102 102),Z386,Z386⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5444,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2218 43),Z6863,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7612,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4815 u87 87),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u26 Z1530 26),Z5659,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7059 u16 16) u80 80) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3596,Z7798,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u92 92),Z5008,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1873,Z6148,Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4338 u102 102),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨Z2061,Z6725,Z2061,Z2061⟩,⟨Z2888,(R Z7443 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z449 65),(R Z4628 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1324 26),Z5468,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2239 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,(R Z7656 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z776,(R Z4860 u102 102),Z776,Z776⟩,⟨(R u63 Z1588 63),Z5708,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2513 113),Z7125,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3675⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨Z1096,Z5042,Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R (R Z6284 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u63 Z2795 63),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z330,(R Z4398 u87 87),Z330,Z330⟩,⟨Z1218,(R (R Z5332 u87 87) u102 102),Z1218,Z1218⟩,⟨Z2092,(R (R Z6777 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2999,Z7479,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),Z4741,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5522 u87 87),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2275 107),(R Z6950 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3399,(R Z7697 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z934 u90 90),Z4889,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u28 Z1626 28),Z5754,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2551 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R Z4952 u87 87),Z995,Z995⟩,⟨Z1772,Z5798,Z1772,Z1772⟩,⟨Z2628,(R Z7259 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z185,Z4220,Z185,Z185⟩,⟨Z1121,(R Z5226 u87 87),Z1121,Z1121⟩,⟨(R Z2017 u47 47),Z6464,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2847,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z366,Z4520,Z366,Z366⟩,⟨(R Z1250 u87 87),(R Z5393 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2179,Z6823,Z2179,Z2179⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7579 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z618,(R Z4791 u102 102),Z618,Z618⟩,⟨Z1503,(R (R Z5560 u87 87) u102 102),Z1503,Z1503⟩,⟨(R u109 Z2327 109),(R (R Z7008 u64 64) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3519,(R Z7782 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z4975 u87 87),Z1018,Z1018⟩,⟨Z1849,(R (R Z6038 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2677,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z232 65),Z4276,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R Z5269 u102 102),Z1149,Z1149⟩,⟨Z2049,(R Z6626 u64 64),Z2049,Z2049⟩,⟨Z2875,(R Z7422 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z395,Z4570,Z395,Z395⟩,⟨(R u26 Z1312 26),Z5449,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6874,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7619,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R Z4820 u87 87),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1574,Z5667,Z1574,Z1574⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7065 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3618,Z7833,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,Z5015,Z1064,Z1064⟩,⟨Z1877,(R (R Z6234 u16 16) u80 80),Z1877,Z1877⟩,⟨(R Z2756 u62 62),(R (R Z7335 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4346,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1206,Z5316,Z1206,Z1206⟩,⟨Z2065,(R Z6747 u64 64),Z2065,Z2065⟩,⟨(R u113 Z2928 113),(R Z7457 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4652,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,Z5475,Z1360,Z1360⟩,⟨(R u43 Z2243 43),(R (R Z6926 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3351,Z7667,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4864,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 Z1592 63),Z5712,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2517 113),(R Z7141 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3691⟩⟩,⟨⟨⟨Z160,(R Z4092 u102 102),Z160,Z160⟩,⟨Z1100,(R Z5194 u87 87),Z1100,Z1100⟩,⟨(R u109 Z1931 109),Z6308,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2804 63),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z341,(R Z4408 u87 87),Z341,Z341⟩,⟨Z1223,(R Z5336 u87 87),Z1223,Z1223⟩,⟨(R Z2096 u102 102),Z6781,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7485 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4745,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1419 28),(R Z5527 u87 87),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2299 45),(R Z6962 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3462,(R (R Z7704 u64 64) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z959,(R Z4923 u87 87),Z959,Z959⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5761 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z4958 u102 102),Z999,Z999⟩,⟨Z1781,(R Z5819 u102 102),Z1781,Z1781⟩,⟨Z2651,(R (R Z7294 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z189,Z4232,Z189,Z189⟩,⟨Z1127,Z5248,Z1127,Z1127⟩,⟨(R Z2022 u47 47),(R Z6490 u64 64),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2856,Z7399,Z2856,Z2856⟩⟩,⟨⟨(R Z375 u16 16),Z4532,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R Z5419 u87 87),Z1254,Z1254⟩,⟨(R Z2202 u110 110),(R Z6850 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3151 109),(R Z7598 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4799 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1513 u94 94),(R Z5568 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),Z7023,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,(R Z7787 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3918 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z1858,Z6054,Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z244,Z4296,Z244,Z244⟩,⟨Z1155,Z5273,Z1155,Z1155⟩,⟨Z2053,(R Z6672 u64 64),Z2053,Z2053⟩,⟨Z2879,Z7430,Z2879,Z2879⟩⟩,⟨⟨(R Z403 u80 80),(R Z4592 u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1316 26),Z5457,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),(R Z6892 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u124 Z3302 124) 126),Z7627,(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4839,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1580,Z5675,Z1580,Z1580⟩,⟨(R u49 Z2505 49),Z7077,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R Z7841 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1077,Z5023,Z1077,Z1077⟩,⟨Z1882,(R (R Z6246 u16 16) u80 80),Z1882,Z1882⟩,⟨Z2764,(R (R Z7340 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z308,(R Z4374 u87 87),Z308,Z308⟩,⟨Z1210,Z5320,Z1210,Z1210⟩,⟨Z2069,(R (R Z6766 u16 16) u80 80),Z2069,Z2069⟩,⟨Z2946,Z7464,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z503 78),Z4680,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1398,(R Z5483 u102 102),Z1398,Z1398⟩,⟨(R u43 Z2249 43),Z6933,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3359,Z7675,Z3359,Z3359⟩⟩,⟨⟨Z883,Z4871,Z883,Z883⟩,⟨Z1610,Z5720,Z1610,Z1610⟩,⟨(R u49 Z2523 49),Z7152,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3712⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,⟨Z1104,Z5204,Z1104,Z1104⟩,⟨Z1959,Z6332,Z1959,Z1959⟩,⟨Z2819,(R (R Z7374 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R Z349 u87 87),Z4476,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1238,Z5368,Z1238,Z1238⟩,⟨Z2100,Z6789,Z2100,Z2100⟩,⟨(R u107 Z3045 107),(R Z7511 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,(R Z4770 u87 87),Z565,Z565⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5536 u87 87),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u45 Z2309 45),(R Z6973 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3467,Z7720,Z3467,Z3467⟩⟩,⟨⟨Z982,(R Z4929 u102 102),Z982,Z982⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5768,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2575,Z7194,Z2575,Z2575⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1003 28),(R Z4967 u87 87),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u107 Z1815 107),Z5843,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2663 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z194,Z4236,Z194,Z194⟩,⟨Z1134,Z5254,Z1134,Z1134⟩,⟨Z2035,(R Z6578 u94 94),Z2035,Z2035⟩,⟨(R Z2866 u64 64),Z7411,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z380,Z4540,Z380,Z380⟩,⟨(R Z1302 u90 90),(R Z5424 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3195 126),(R Z7602 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4807,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),Z5653,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2435,Z7042,Z2435,Z2435⟩,⟨Z3547,(R (R Z7793 u64 64) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R Z5004 u102 102),Z1034,Z1034⟩,⟨Z1864,Z6088,Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z4326,Z270,Z270⟩,⟨Z1161,(R Z5286 u102 102),Z1161,Z1161⟩,⟨Z2057,(R Z6708 u64 64),Z2057,Z2057⟩,⟨Z2884,Z7436,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),Z4602,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5464,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2235 107),Z6911,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3307 124),(R Z7642 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4849,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1584,(R Z5683 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3654,(R Z7850 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4066 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u87 87),(R Z5031 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R (R Z6264 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u126 Z2775 126),(R (R Z7347 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z318,(R Z4384 u87 87),Z318,Z318⟩,⟨Z1214,(R Z5328 u87 87),Z1214,Z1214⟩,⟨Z2082,(R (R Z6772 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7470,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4736,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1408 u92 92),Z5494,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6940,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3378,(R Z7681 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z930 u90 90),(R Z4878 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5738,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),(R Z7169 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩⟩,⟨⟨⟨Z176,Z4194,Z176,Z176⟩,⟨Z1108,Z5212,Z1108,Z1108⟩,⟨Z1966,(R Z6346 u64 64),Z1966,Z1966⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z353,Z4488,Z353,Z353⟩,⟨Z1242,Z5377,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6801,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3099 124),(R Z7536 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z593,Z4775,Z593,Z593⟩,⟨Z1468,(R (R Z5543 u87 87) u102 102),Z1468,Z1468⟩,⟨(R u109 Z2319 109),(R Z6981 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3493,(R Z7772 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z986,Z4933,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5775,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7229 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26235 ok26235)
