import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s23763 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 900827140340645946) (lf 90119) (lf 90119)) (node (lf 34637770743847) (lf 116009482878988) (lf 34637770743847) (lf 34637770743847)) (node (lf 16174932169) (lf 846773496901402644) (lf 16174932169) (lf 16174932169)) (lf 68727597867123)) (node (node (lf 909820593553129611) (lf 139649252048936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015777091751) (lf 116011094638640) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 1044938478783889446) (lf 1810643) (lf 1810643)) (lf 69827243663423)) (node (node (lf 10551960982613777399830) (lf 13690994764) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 8560054936911655288840) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241477) (lf 9003056040948131495986) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 101716705222823) (lf 105561438289966) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 1062942977795899404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68726792233005) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 1117002671837872200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703087) (lf 1044951121556996110) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 1062952876085444628) (lf 119311307415701) (lf 119311307415701)) (lf 8121147447)) (node (node (lf 1006739465) (lf 12885426222) (lf 1006739465) (lf 1006739465)) (node (lf 66524816023607) (lf 1062965522885083192) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 846777896424374314) (lf 6510321741) (lf 6510321741)) (lf 17114734785)) (node (node (lf 1351843) (lf 16107044960) (lf 1351843) (lf 1351843)) (node (lf 140200551866551) (lf 8560117987306438590472) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577847527) (lf 1098982775300456510) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 8560118009301034123400) (lf 100063880413238) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512009) (lf 1098976173398310924) (lf 13490512009) (lf 13490512009)) (lf 62129856897103) (lf 12482723875))) (node (node (node (lf 882795696851320965) (lf 13087244384) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 131954281685160) (lf 1004399484933111844) (lf 131954281685160) (lf 131954281685160)) (node (lf 1777863) (lf 9002776810074652622884) (lf 1777863) (lf 1777863)) (lf 13872496543863466033208)) (node (node (lf 116558232961156) (lf 12214599734) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559987) (lf 747672307484426248) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401457348696) (lf 9002812845468741419056) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293453)) (node (node (lf 88859811120682653817520134) (lf 1080950780309930014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575601) (lf 1098956382188716044) (lf 12953575601) (lf 12953575601)) (lf 108807751488355205487591464) (lf 3228009)) (node (node (lf 26941055131661) (lf 918839885421969472) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 7010510423617259749390) (lf 13893197963) (lf 13893197963)) (lf 1974385) (lf 1597564))) (node (node (node (lf 4899282953) (lf 10603986974) (lf 4899282953) (lf 4899282953)) (node (lf 7852154917) (lf 1098994318696153126) (lf 7852154917) (lf 7852154917)) (node (lf 8120901717) (lf 9002839860469435924516) (lf 8120901717) (lf 8120901717)) (lf 8389615723)) (node (node (lf 10671579283) (lf 112163071557696) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 6125057697579801018376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 8707746005082144538672) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 31338833174537) (lf 9150503887250951602216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 855774093314916364) (lf 1663171) (lf 1663171)) (lf 7315742763) (lf 3539313)) (node (node (lf 130304007577765) (lf 9372026969911710318676) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879339946054) (lf 6272631656766815633428) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16175177961) (lf 1080971124496269356)))) (node (node (node (node (lf 1204357) (lf 102265521143866) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 116010288283660) (lf 61026049810447) (lf 61026049810447)) (node (lf 16107815112) (lf 8707655917696434176020) (lf 16107815112) (lf 16107815112)) (lf 8389599349)) (node (node (lf 9887797121270128132100) (lf 105564659515436) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 1044957720908464176) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 6567833617236861780010) (lf 1827019) (lf 1827019)) (lf 14093884494345342271550)) (node (node (lf 10671579279) (lf 139651667968076) (lf 10671579279) (lf 10671579279)) (node (lf 34638576082975) (lf 6789194527430081380360) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906676901) (lf 882808893406216248) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 101716705222821) (lf 113256140750894) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893181639) (lf 828759092217905164) (lf 13893181639) (lf 13893181639)) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 4630585349) (lf 1080976073842098252) (lf 4630585349) (lf 4630585349)) (node (lf 4362477609) (lf 950349691261059092) (lf 4362477609) (lf 4362477609)) (node (lf 8117540287063797563540) (lf 8781695095570539806740) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712130791)) (node (node (lf 149536802717708) (lf 14227767342) (lf 149536802717708) (lf 149536802717708)) (node (lf 66524816023593) (lf 1099000916973879352) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369933) (lf 8707718980185845383210) (lf 8389369933) (lf 8389369933)) (lf 17047617728)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689398) (lf 1044938476770623496) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15503777959) (lf 1071984267280367720) (lf 15503777959) (lf 15503777959)) (lf 3375457)) (node (node (lf 90068884478223274941366282) (lf 864793389479493690) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 104466221613068) (lf 128106595131529) (lf 128106595131529)) (lf 69826438094895) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 136352529088632) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 1004403882979688484) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023635) (lf 7010555471708161441828) (lf 2023635) (lf 2023635)) (lf 16712130745)) (node (node (lf 3691241495) (lf 139650191573046) (lf 3691241495) (lf 3691241495)) (node (lf 103916399583387) (lf 103363219914760) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 8707691961886615994416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 819747502366670982) (lf 1080956277062221864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953559225) (lf 801722100888010764) (lf 12953559225) (lf 12953559225)) (lf 136904835915977) (lf 3195245)) (node (node (lf 59926403964941) (lf 954868682440998976) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 6789194530728616263694) (lf 59928551661581) (lf 59928551661581)) (lf 62129722695729) (lf 107212987285534))) (node (node (node (lf 92368171745412) (lf 139648580960286) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852204053) (lf 950360687853895722) (lf 7852204053) (lf 7852204053)) (node (lf 14564368585) (lf 1098981674178215972) (lf 14564368585) (lf 14564368585)) (lf 17114816755)) (node (node (lf 12550627467) (lf 131954281152576) (lf 12550627467) (lf 12550627467)) (node (lf 12953559213) (lf 846766899026231304) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 9003083061446384140336) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 26940786647049) (lf 8855392013067104190508) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 792724797103849484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726091) (lf 3424633)) (node (node (lf 8707709976289488486564) (lf 1004392885984198664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 846766899831537684) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1974505) (lf 102259078152238)))) (node (node (node (node (lf 1204359) (lf 954870336271843392) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 14161510412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728707) (lf 846774596413046804) (lf 1728707) (lf 1728707)) (lf 136905641205973)) (node (node (lf 5301985295) (lf 116559775957036) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1004403883919212594) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 7231916403891613597738) (lf 2056403) (lf 2056403)) (lf 17114816703)) (node (node (lf 12819095695) (lf 136353267253326) (lf 12819095695) (lf 12819095695)) (node (lf 69823216672815) (lf 8560081958509419560968) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 9002866893062316474424) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 128105521160357) (lf 8322285614) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 1044931877552914444) (lf 13893165191) (lf 13893165191)) (lf 132507057627309) (lf 13087522846))) (node (node (node (lf 4630683653) (lf 1144026468625399884) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491191848) (lf 116011094409236) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 974937) (lf 6494001601647080685604) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 10134659219) (lf 1015854) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 129757338894444) (lf 105565532897448) (lf 105565532897448)) (node (lf 794719) (lf 9003074050948594499626) (lf 794719) (lf 794719)) (lf 3252619)) (node (node (lf 774711505958748292) (lf 139654620758136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1441187619047669808) (lf 8781505937789120135176) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 66528037642341) (lf 9003074061943710777406) (lf 66528037642341) (lf 66528037642341)) (lf 3490145)) (node (node (lf 129204227498123) (lf 8855355991966666555450) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 130854501072908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203907735783) (lf 14228676692))) (node (node (node (lf 10134610055) (lf 94568603549726) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376620322978) (lf 1044957720103157796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1826967) (lf 6789203550022498926628) (lf 1826967) (lf 1826967)) (lf 136905641238713)) (node (node (lf 12282224791) (lf 113262180548666) (lf 12282224791) (lf 12282224791)) (node (lf 138001528610987) (lf 6051198663690790535176) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876163) (lf 882808892869345328) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 1581245) (lf 1044916484389896204) (lf 1581245) (lf 1581245)) (lf 132506789388457) (lf 3162479)) (node (node (lf 59926403915789) (lf 1116998269026631744) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480331) (lf 9002803819577788989454) (lf 15906480331) (lf 15906480331)) (lf 132507192107241) (lf 89620801880094))) (node (node (node (lf 109962438189188) (lf 102265856147496) (lf 109962438189188) (lf 109962438189188)) (node (lf 34638441930803) (lf 1044951123436044330) (lf 34638441930803) (lf 34638441930803)) (node (lf 761931) (lf 6789194543922755797030) (lf 761931) (lf 761931)) (lf 16846250171)) (node (node (lf 1548437) (lf 116561655005256) (lf 1548437) (lf 1548437)) (node (lf 35738356244527) (lf 6494001586253917896712) (lf 35738356244527) (lf 35738356244527)) (node (lf 7852630117) (lf 9002839868166017318962) (lf 7852630117) (lf 7852630117)) (lf 3359031)) (node (node (lf 57727112224777) (lf 100063880069166) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 1062940778772611084) (lf 125908377215173) (lf 125908377215173)) (lf 16040943787) (lf 3187075)) (node (node (lf 1062952877965025444) (lf 1004400582565707784) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893165199) (lf 6567806583544469602324) (lf 13893165199) (lf 13893165199)) (lf 16577896691) (lf 13087244334)))) (node (node (node (node (lf 1335435) (lf 1144021520621748288) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 130856044576780) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 7010591491709087449108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1117027414004498644)) (node (node (lf 86871016292486) (lf 11543740460) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515577) (lf 1062972119552196658) (lf 1515577) (lf 1515577)) (node (lf 2056347) (lf 6789203553321033809962) (lf 2056347) (lf 2056347)) (lf 140204578889919)) (node (node (lf 1573022) (lf 131955623329876) (lf 1573022) (lf 1573022)) (node (lf 106115691405495) (lf 846774595607740424) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040927463) (lf 8781713129760258621496) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 128104984289417) (lf 9371783759039157452854) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 103366038798348) (lf 57729259970569) (lf 57729259970569)) (lf 1080994218401956012) (lf 12214255651))) (node (node (node (lf 13221568645) (lf 1144030864524427348) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607913) (lf 1062965520469164052) (lf 132504104607913) (lf 132504104607913)) (node (lf 581655) (lf 6567806592340562624548) (lf 581655) (lf 581655)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 109963377180726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1098994320709419076) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 7231925414389403238448) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 1026915284114751620) (lf 837756398552432670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926222979120) (lf 666610811518697484) (lf 175926222979120) (lf 175926222979120)) (node (lf 66527500509225) (lf 9003074085033454960744) (lf 66527500509225) (lf 66527500509225)) (lf 3228003)) (node (node (lf 8633913990596238000266) (lf 1144016568390221882) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 1062957271447273484) (lf 13893214411) (lf 13893214411)) (lf 1144046262788374758) (lf 16107724912))) (node (node (node (lf 13356032135) (lf 109961766567966) (lf 13356032135) (lf 13356032135)) (node (lf 3825623077) (lf 1098994318561935396) (lf 3825623077) (lf 3825623077)) (node (lf 9076798002143725928598) (lf 846777896021721124) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9187586568371679461560)) (node (node (lf 1302683) (lf 136351925076026) (lf 1302683) (lf 1302683)) (node (lf 9224227824150620029098) (lf 6789068426640514777096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 1098981674983522352) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 57727112241189) (lf 8855301938875533361192) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581233) (lf 792723697592205324) (lf 1581233) (lf 1581233)) (lf 132506789159081) (lf 3375473)) (node (node (lf 103915460059301) (lf 1144027563506270286) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906611405) (lf 1098981672701820942) (lf 15906611405) (lf 15906611405)) (lf 132507192074417) (lf 837761900606865448))) (node (node (node (lf 11476787339) (lf 116559507521576) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 950357389721616432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 846774597621006374) (lf 614427) (lf 614427)) (lf 1711436586065756252)) (node (node (lf 120958896783508) (lf 13422788680) (lf 120958896783508) (lf 120958896783508)) (node (lf 35738356211743) (lf 6494019600652427411464) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852564517) (lf 8707718984583891894322) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 57728185999369) (lf 1144016568389681198) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 103365501861900) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 3416479)) (node (node (lf 34637904994343) (lf 1062965519663857672) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 8707628896098669903892) (lf 131405532684431) (lf 131405532684431)) (lf 16577880243) (lf 918841538581725238))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918841538850160698) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 122606552645644) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174915785) (lf 7010555462912068419604) (lf 16174915785) (lf 16174915785)) (lf 8389566579)) (node (node (lf 5167489035) (lf 11543101484) (lf 5167489035) (lf 5167489035)) (node (lf 105015777091735) (lf 122608164405296) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 1062952877293404198) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777399822) (lf 131955086458956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148527) (lf 8707628889501600137224) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241445) (lf 8781713126461723738162) (lf 15638241445) (lf 15638241445)) (lf 3408193)) (node (node (lf 97318121824393) (lf 109957605818414) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 1071950177184858124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 872488965) (lf 109964250021960) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 1062965520066510862) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771093) (lf 1098981673104474132) (lf 134704738771093) (lf 134704738771093)) (lf 8523800631)) (node (node (lf 3288457229) (lf 13422362670) (lf 3288457229) (lf 3288457229)) (node (lf 4362543145) (lf 1062972119954849848) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 8707691958588081111082) (lf 8389402717) (lf 8389402717)) (lf 16712081601)) (node (node (lf 1368227) (lf 16643981408) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 9002839845076273135624) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 1062957276816310340) (lf 16040911047) (lf 16040911047)) (lf 3490133)) (node (node (lf 8560118009301034107016) (lf 1144014369366736950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14564270277) (lf 103366441500684) (lf 14564270277) (lf 14564270277)) (lf 69826572574799) (lf 12483584058))) (node (node (node (lf 1105927) (lf 139651063988320) (lf 1105927) (lf 1105927)) (node (lf 1080969475564863656) (lf 950357388916310052) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023641) (lf 6567833613938326896676) (lf 2023641) (lf 2023641)) (lf 13872496542763149099064)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 765686706262343688) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556818524) (lf 846777896827027504) (lf 193520556818524) (lf 193520556818524)) (lf 3457297)) (node (node (lf 100616656707719) (lf 819747494782418984) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575601) (lf 738671705165299724) (lf 12953575601) (lf 12953575601)) (lf 108807751488355205353373736) (lf 3309929)) (node (node (lf 59926672416811) (lf 954868680561950784) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 8560054940210190172174) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856946281) (lf 17046986878))) (node (node (node (lf 9740205152082650513412) (lf 131951999451166) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852154901) (lf 950356289807319082) (lf 7852154901) (lf 7852154901)) (node (lf 6510288969) (lf 855787294299766820) (lf 6510288969) (lf 6510288969)) (lf 8389615675)) (node (node (lf 10671579275) (lf 113262583201856) (lf 10671579275) (lf 10671579275)) (node (lf 106115557187757) (lf 6493992579054663139336) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 9002893910262034235440) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 57728185999399) (lf 8855274919476792344620) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1062939679260966924) (lf 1613893) (lf 1613893)) (lf 7449960491) (lf 3252619)) (node (node (lf 130304812916909) (lf 136347764326496) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322848423038629232654) (lf 6493992585651732906004) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1974509) (lf 107213927448620)))) (node (node (node (node (lf 1335429) (lf 1144016570873266234) (lf 1335429) (lf 1335429)) (node (lf 61027123585063) (lf 122607358050316) (lf 61027123585063) (lf 61027123585063)) (node (lf 16107798728) (lf 8781442893991406600212) (lf 16107798728) (lf 16107798728)) (lf 8121131093)) (node (node (lf 1171471) (lf 109962706092076) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 1071972721602969648) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 6789194546121779052586) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 12819095707) (lf 116562057658446) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705583) (lf 846773496096096264) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443547845) (lf 1044938479991849016) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 97318121808009) (lf 1080980466318344238) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 103365904564236) (lf 15503794375) (lf 15503794375)) (lf 130307900154029) (lf 3506559))) (node (node (node (lf 2483134469) (lf 1117004870861127756) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446953) (lf 950352989795991572) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406036) (lf 9003056024455457079316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130743)) (node (node (lf 149536802717704) (lf 786478) (lf 149536802717704) (lf 149536802717704)) (node (lf 106115288719529) (lf 116011228954686) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832804045) (lf 9002866885365735079978) (lf 14832804045) (lf 14832804045)) (lf 139654621692096)) (node (node (lf 88255274378863047984037892) (lf 16107143280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 1062952875280138248) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9076870068535266164902) (lf 1071986466303623276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)) (node (node (lf 90068884532267569981440010) (lf 864793391358541882) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638143177) (lf 107764756545548) (lf 15638143177) (lf 15638143177)) (lf 110621361578709332567834670) (lf 13087801408))) (node (node (node (lf 10134560903) (lf 139648916504700) (lf 10134560903) (lf 10134560903)) (node (lf 133603213631667) (lf 116011094540324) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728663) (lf 8560081973902582349860) (lf 1728663) (lf 1728663)) (lf 16712114409)) (node (node (lf 10671546515) (lf 105565599039546) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393259) (lf 1044909887320064008) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 8781478938181588418608) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 1035927981128999074) (lf 92367298609192) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953559225) (lf 828743699054886924) (lf 12953559225) (lf 12953559225)) (lf 136904835915945) (lf 3244397)) (node (node (lf 26941055082509) (lf 105561438552128) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153092) (lf 846773496498749454) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1657386792662171696) (lf 837759151492251678))) (node (node (node (lf 109960357789828) (lf 94569274638376) (lf 109960357789828) (lf 109960357789828)) (node (lf 7852040213) (lf 116011094589482) (lf 7852040213) (lf 7852040213)) (node (lf 16711885013) (lf 9003074047650059616292) (lf 16711885013) (lf 16711885013)) (lf 17114816747)) (node (node (lf 1269909) (lf 136352327729216) (lf 1269909) (lf 1269909)) (node (lf 105565801365676) (lf 7010501413119470108680) (lf 105565801365676) (lf 105565801365676)) (node (lf 7852597349) (lf 846777896961245234) (lf 7852597349) (lf 7852597349)) (lf 3178801)) (node (node (lf 57727649128485) (lf 9150539918246993887276) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 103365233393676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726059) (lf 3449251)) (node (node (lf 1062946280693907620) (lf 950352988990685192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 8707601874500905631764) (lf 13893198023) (lf 13893198023)) (lf 16175145137) (lf 107215269134382)))) (node (node (node (node (lf 1335431) (lf 107215269396544) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 14966816780) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 8707664924895688933396) (lf 1990867) (lf 1990867)) (lf 1117027414004498644)) (node (node (lf 43433863667727) (lf 11543511084) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 116011094655026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 8560081977201117233194) (lf 1728667) (lf 1728667)) (lf 17114783983)) (node (node (lf 105014031999119) (lf 13825441870) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 8707655911099364409352) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449944167) (lf 8707908139066776682552) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 128104447385737) (lf 139646433230894) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503777927) (lf 1062946276330831884) (lf 15503777927) (lf 15503777927)) (lf 130307497500845) (lf 11544059948))) (node (node (node (lf 4630814725) (lf 116561319559252) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766697) (lf 950367283447365652) (lf 106114751766697) (lf 106114751766697)) (node (lf 729111) (lf 6789149506826970382372) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 12013707411) (lf 17046683694) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 130856045215854) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 9003083058147849257002) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 1026915284316102818) (lf 17046683772) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 175926223028280) (lf 9002866866674037407752) (lf 175926223028280) (lf 175926223028280)) (node (lf 66528037642313) (lf 9003083069142965534782) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 837764100167843978) (lf 918836586887086138) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 134153036005388) (lf 1663051) (lf 1663051)) (lf 140203907735759) (lf 1335392))) (node (node (node (lf 11208351879) (lf 10603577374) (lf 11208351879) (lf 11208351879)) (node (lf 1089971177395601554) (lf 1062965521542905892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 846774597486788644) (lf 2023623) (lf 2023623)) (lf 16712016089)) (node (node (lf 12282159239) (lf 116560715481146) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 6272559592575707807752) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1044938479454978096) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 26940786663461) (lf 9371783751342576058408) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 1062930883167813644) (lf 12953526449) (lf 12953526449)) (lf 136904835899561) (lf 3211631)) (node (node (lf 97318390292645) (lf 7822338331533634011208) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 846777894545326094) (lf 130305886871749) (lf 130305886871749)) (lf 16175194349) (lf 107212987924510))) (node (node (node (lf 2885787659) (lf 105564391079976) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 1062965521945559082) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 846773498109362214) (lf 1007709) (lf 1007709)) (lf 1144052310303654074)) (node (node (lf 1810581) (lf 13422559304) (lf 1810581) (lf 1810581)) (node (lf 35738356244511) (lf 6789149491433807593480) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693637) (lf 855787295239290930) (lf 7315693637) (lf 7315693637)) (lf 3408183)) (node (node (lf 31339370061833) (lf 1144014369366392878) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 792726996127137804) (lf 117111478853765) (lf 117111478853765)) (lf 16846250155) (lf 3219847)) (node (node (lf 26941189349415) (lf 116011094310920) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040714383) (lf 6789167512429386874900) (lf 16040714383) (lf 16040714383)) (lf 16846332147) (lf 139651063988270)))) (node (node (node (node (lf 1597579) (lf 918844288233209928) (lf 1597579) (lf 1597579)) (node (lf 3288719401) (lf 134154579509260) (lf 3288719401) (lf 3288719401)) (node (lf 102762089264516544363790356) (lf 8707691946493453205524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706416615636)) (node (node (lf 113259295359110) (lf 139649520484396) (lf 113259295359110) (lf 113259295359110)) (node (lf 4362543159) (lf 1098994319501459506) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 846774597889441834) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 303139) (lf 136353669906516) (lf 303139) (lf 303139)) (node (lf 140200686117051) (lf 8707664918298619166728) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577798375) (lf 9003074058645175894072) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 6789194545579406164104) (lf 918834387863830582) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101532535098123534344) (lf 882803388063301644) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1067481769849749676) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 1144030866671910996) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944616) (lf 950352990869733412) (lf 105564995944616) (lf 105564995944616)) (node (lf 974871) (lf 6789167521225479897124) (lf 974871) (lf 974871)) (lf 66528306077753)) (node (node (lf 1220629) (lf 112162400469046) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 1099005866588143720) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 8560090987698906873904) (lf 2089183) (lf 2089183)) (lf 3293449)) (node (node (lf 1368103) (lf 8855355976573503766558) (lf 1368103) (lf 1368103)) (node (lf 12953575613) (lf 801718802353078284) (lf 12953575613) (lf 12953575613)) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 1053944578863022218) (lf 900825485033406528) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 1062977062656868364) (lf 15772262603) (lf 15772262603)) (lf 1080995317913796814) (lf 16644333688))) (node (node (node (lf 7305658333200028598407) (lf 112160789856286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825623061) (lf 1099000915631702052) (lf 3825623061) (lf 3825623061)) (node (lf 1777753) (lf 7010591500505180471332) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 1269907) (lf 12483264570) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 7010429355525432049672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 7231979457584931782704) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 31339370061863) (lf 864783495753891880) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 801730896981164044) (lf 565315) (lf 565315)) (lf 136904835670185) (lf 3457393)) (node (node (lf 130303739125925) (lf 1117009263874277460) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 8560145012202737745934) (lf 130306960629957) (lf 130306960629957)) (lf 1974511) (lf 1116985077504344104))) (node (node (node (lf 13624270987) (lf 11275075624) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091763) (lf 1004400585250062384) (lf 105015777091763) (lf 105015777091763)) (node (lf 1007643) (lf 8707664934791293583398) (lf 1007643) (lf 1007643)) (lf 1711436586065690716)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 6567806576947399835656) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 8707746006181656166450) (lf 6778560549) (lf 6778560549)) (lf 3440955)) (node (node (lf 97318121824421) (lf 954868679756480558) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 855777391849848844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727060930637) (lf 3473789)) (node (node (lf 26941189316623) (lf 1071972718918615048) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 9002776801278559600660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315699) (lf 954870335600754742))))) (node (node (node (node (node (lf 1106053) (lf 954870335869190202) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 116009885581324) (lf 61026049810471) (lf 61026049810471)) (node (lf 13826097352) (lf 7231916391796985692180) (lf 13826097352) (lf 13826097352)) (lf 68727597867109)) (node (node (lf 5167489029) (lf 100067101294636) (lf 5167489029) (lf 5167489029)) (node (lf 135802505339063) (lf 950367285326413872) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056413) (lf 8707908129171172032550) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777367054) (lf 136353133035596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 8781415865796572561416) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 9003074055346641010738) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 128104984289447) (lf 112158508154926) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 1098971775351734284) (lf 1630279) (lf 1630279)) (lf 110016824868412175078228012) (lf 3408255))) (node (node (node (lf 1409359877) (lf 1144024269602144328) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 1071972719321268238) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 8707745989688981749780) (lf 134704470204565) (lf 134704470204565)) (lf 16712130803)) (node (node (lf 3288457225) (lf 13690830894) (lf 3288457225) (lf 3288457225)) (node (lf 8120705081) (lf 1071972722139840568) (lf 8120705081) (lf 8120705081)) (node (lf 6241820749) (lf 9002839863767970807850) (lf 6241820749) (lf 6241820749)) (lf 17047683312)) (node (node (lf 1400995) (lf 1015904) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 855787292420718600) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 1071964476071067716) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 1400875) (lf 1116992771468492854) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1062950674377408524) (lf 15638012101) (lf 15638012101)) (lf 69826572574767) (lf 12482797626))) (node (node (node (lf 2617319431) (lf 131952335093872) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1004400584444756004) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 6789194542823244169252) (lf 1777815) (lf 1777815)) (lf 16712130805)) (node (node (lf 2080563219) (lf 136351656640566) (lf 2080563219) (lf 2080563219)) (node (lf 103916399648939) (lf 792708304429219848) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556818520) (lf 7010591507102250238000) (lf 193520556818520) (lf 193520556818520)) (lf 3522833)) (node (node (lf 127005875314855) (lf 837761893560336424) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581247) (lf 765693303332175884) (lf 1581247) (lf 1581247)) (lf 132506789404873) (lf 3342697)) (node (node (lf 24741897609229) (lf 8855392024062220468288) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8707628892800135020558) (lf 1679437) (lf 1679437)) (lf 62129856946225) (lf 17047249022))) (node (node (node (lf 110512261111943) (lf 136350046027806) (lf 110512261111943) (lf 110512261111943)) (node (lf 3825508373) (lf 1004399485335765034) (lf 3825508373) (lf 3825508373)) (node (lf 8120967257) (lf 1044938478649671716) (lf 8120967257) (lf 8120967257)) (lf 8523833459)) (node (node (lf 12550660251) (lf 116561118134336) (lf 12550660251) (lf 12550660251)) (node (lf 12953559227) (lf 6567779555349635563528) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 8707908134668730171440) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 57727112241161) (lf 7822320301741961707564) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1098968476816801804) (lf 46734412161093) (lf 46734412161093)) (lf 16040960235) (lf 3375481)) (node (node (lf 130304812884133) (lf 1004384089891045384) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339945998) (lf 6567779561946705330196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16175177905) (lf 100066497314862)))) (node (node (node (node (lf 1597573) (lf 900827140743299136) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 116010422517772) (lf 61026049777679) (lf 61026049777679)) (node (lf 696403) (lf 9002803822876323872788) (lf 696403) (lf 696403)) (lf 8389566549)) (node (node (lf 3154370575) (lf 112161729380396) (lf 3154370575) (lf 3154370575)) (node (lf 7010591510958326464662) (lf 1098994319367241776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 846773498377797674) (lf 1826971) (lf 1826971)) (lf 17114816759)) (node (node (lf 10671546511) (lf 13825212494) (lf 10671546511) (lf 10671546511)) (node (lf 69823216705567) (lf 7010555456314998652936) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443547813) (lf 1062952878501363768) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 128104984289445) (lf 1144030862041055278) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 855780690384781324) (lf 13490512007) (lf 13490512007)) (lf 132507057823949) (lf 3539327))) (node (node (node (lf 4630618117) (lf 112161125793868) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 950356288330924052) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 8781713109969049321492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 149536802701320) (lf 16107044910) (lf 149536802701320) (lf 149536802701320)) (node (lf 136902151184567) (lf 127557510332520) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810645) (lf 8707746001783609655338) (lf 1810645) (lf 1810645)) (lf 16644964544)) (node (node (lf 95119098552453) (lf 139654083887216) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 1071960074534895624) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1099008064067895404) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 102815948431499) (lf 9371810782835944980538) (lf 102815948431499) (lf 102815948431499)) (node (lf 14564270217) (lf 127555966140428) (lf 14564270217) (lf 14564270217)) (lf 110621361574202983892762670) (lf 13691805772))) (node (node (node (lf 11208302727) (lf 139651063988348) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 122608164306980) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827015) (lf 8707655926492527198244) (lf 1827015) (lf 1827015)) (lf 16712114393)) (node (node (lf 12282159251) (lf 109963645616186) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 1062924286097981448) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925349) (lf 9002839867066505691184) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 1035920284480454790) (lf 1144006672784932904) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953559217) (lf 103364025286668) (lf 12953559217) (lf 12953559217)) (lf 128108608430249) (lf 3309933)) (node (node (lf 59926672416805) (lf 1144019866924875840) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601153036) (lf 7231916388498450808846) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1657386792662138928) (lf 918841536971112478))) (node (node (node (lf 900812293645844612) (lf 11274666024) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1387172460663029780) (lf 122608164356138) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16711885001) (lf 6494019617145101828134) (lf 16711885001) (lf 16711885001)) (lf 17114816699)) (node (node (lf 1548443) (lf 12885917760) (lf 1548443) (lf 1548443)) (node (lf 1564735) (lf 8560027915313891016712) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 7010591508201761865778) (lf 7047258181) (lf 7047258181)) (lf 3326257)) (node (node (lf 31338833158153) (lf 837769590141796398) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 855775192826560524) (lf 117111747322053) (lf 117111747322053)) (lf 16846282987) (lf 3506553)) (node (node (lf 1062952877965025450) (lf 950356287525617672) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16040714443) (lf 9002749779680795328532) (lf 16040714443) (lf 16040714443)) (lf 16175145137) (lf 131952334995502)))) (node (node (node (node (lf 1597575) (lf 1116999922857476160) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 127557509644300) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 9002812830075578630164) (lf 1728659) (lf 1728659)) (lf 136355885498596)) (node (node (lf 113810124955787) (lf 131952938975276) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651826838) (lf 950367285460631602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 8707655929791062081578) (lf 2056395) (lf 2056395)) (lf 17114783935)) (node (node (lf 8191210140077751713934) (lf 139651802185806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 8781442887394336833544) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047274535) (lf 8781695115361749106744) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 101716705222793) (lf 131949717749806) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 1098975073886666764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080994218402152652) (lf 13087637548))) (node (node (node (lf 10000343173) (lf 1117009268907638868) (lf 10000343173) (lf 10000343173)) (node (lf 132503030833321) (lf 1004410478975811604) (lf 132503030833321) (lf 132503030833321)) (node (lf 778263) (lf 8560036937906308562980) (lf 778263) (lf 778263)) (lf 16577781943)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 134154580099188) (lf 136352328261814) (lf 136352328261814)) (node (lf 1040479) (lf 6789203556619568693296) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 86867861422110) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028272) (lf 8560172030501967134728) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642281) (lf 9003074065242245660740) (lf 66528037642281) (lf 66528037642281)) (lf 3539297)) (node (node (lf 1053944578930204834) (lf 102262903668794) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302231115) (lf 1044939574134423564) (lf 5302231115) (lf 5302231115)) (lf 140203773485263) (lf 1597536))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376418857106) (lf 1062972118612672548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 8707664933691781955620) (lf 1630359) (lf 1630359)) (lf 16712016057)) (node (node (lf 819742003734659206) (lf 12483035194) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 138001260109995) (lf 6493920521460625080328) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 1062952877964492848) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 31338833174565) (lf 7822284270745919422504) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953526449) (lf 1098959680723648524) (lf 12953526449) (lf 12953526449)) (lf 136905372803273) (lf 3244399)) (node (node (lf 103915728511147) (lf 8855392031758801862734) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832738501) (lf 9002839848374808018958) (lf 14832738501) (lf 14832738501)) (lf 16175194349) (lf 1144021518340046878))) (node (node (node (lf 2885804043) (lf 112161460944936) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 1071972721200316458) (lf 34638441930791) (lf 34638441930791)) (node (lf 761883) (lf 8560081975002093977638) (lf 761883) (lf 761883)) (lf 14020088513050675347548)) (node (node (lf 1810621) (lf 131954818023496) (lf 1810621) (lf 1810621)) (node (lf 69823350956091) (lf 846767998537875464) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693605) (lf 1062952878098710578) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 57728186064937) (lf 102261024309294) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907571875973) (lf 801734195516096524) (lf 125907571875973) (lf 125907571875973)) (lf 15772246187) (lf 3375485)) (node (node (lf 34637904994347) (lf 1044951121154342920) (lf 34637904994347) (lf 34637904994347)) (node (lf 113813078204559) (lf 7231889370199221420052) (lf 113813078204559) (lf 113813078204559)) (lf 16443662515) (lf 837769597188259894)))) (node (node (node (node (lf 1335443) (lf 954873085252239432) (lf 1335443) (lf 1335443)) (node (lf 4362477615) (lf 950340894765252622) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632852) (lf 9002839851673342902292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136355885383892)) (node (node (lf 113260302033034) (lf 12214255662) (lf 113260302033034) (lf 113260302033034)) (node (lf 3825655849) (lf 1099000916571226162) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 8707664936990316838954) (lf 1810525) (lf 1810525)) (lf 17114800369)) (node (node (lf 319523) (lf 14228095060) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 9002812823478508863496) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257863) (lf 9003083065844430651448) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 8560118009301034123428) (lf 9150539923744552026166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1044932977064558604) (lf 13490512069) (lf 13490512069)) (lf 1080994217999302828) (lf 12214362166))) (node (node (node (lf 13221666949) (lf 131954482479200) (lf 13221666949) (lf 13221666949)) (node (lf 1080969475564863656) (lf 1004396186398179364) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777875) (lf 846770199440212004) (lf 1777875) (lf 1777875)) (lf 13872496543863466164312)) (node (node (lf 14295408787) (lf 113261912113206) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909018) (lf 1099008065611399276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826975) (lf 8707664940288851722288) (lf 1826975) (lf 1826975)) (lf 3178765)) (node (node (lf 88859811120685952419553314) (lf 918821193724297246) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575613) (lf 103363622584332) (lf 12953575613) (lf 12953575613)) (lf 108807456308923179341512744) (lf 3178857)) (node (node (lf 1417261) (lf 918839883542921280) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1099008059235991564) (lf 13758980235) (lf 13758980235)) (lf 1144046262788374734) (lf 16644595832))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (node (lf 7852204083) (lf 950352991003951142) (lf 7852204083) (lf 7852204083)) (node (lf 6510288981) (lf 8560118002699601379364) (lf 6510288981) (lf 6510288981)) (lf 8523849851)) (node (node (lf 1269899) (lf 139650460008506) (lf 1269899) (lf 1269899)) (node (lf 9224227824150619963546) (lf 8707529810309797806088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 8707718983484380266544) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 26940786663433) (lf 9371810772940340330536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 828752495148040204) (lf 1614019) (lf 1614019)) (lf 9150666052579048063176) (lf 3482023)) (node (node (lf 130304812884139) (lf 116556554829908) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472097464516) (lf 8707718964792682594318) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175194289) (lf 1144006675268616232))) (node (node (node (lf 11476885643) (lf 136350717116456) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 950360688256548912) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 846777896155938854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436585663037532)) (node (node (lf 34636696838159) (lf 113263388508236) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356146207) (lf 846770197561163784) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906709733) (lf 8707908135768241799218) (lf 15906709733) (lf 15906709733)) (lf 3244351)) (node (node (lf 101716168335525) (lf 105559559241774) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 882798990016725004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727060930605) (lf 3506557)) (node (node (lf 61026184060967) (lf 1098994316682887176) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214409) (lf 6567833605142233874452) (lf 13893214409) (lf 13893214409)) (lf 9224480056519836713138) (lf 100066497888310))))) (node (node (node (node (node (lf 1138821) (lf 1116994973108994106) (lf 1138821) (lf 1138821)) (node (lf 61027123585067) (lf 122606955347980) (lf 61027123585067) (lf 61027123585067)) (node (lf 16107815116) (lf 8560081965106489327636) (lf 16107815116) (lf 16107815116)) (lf 68727597867093)) (node (node (lf 5167751181) (lf 102266124582956) (lf 5167751181) (lf 5167751181)) (node (lf 101717107859607) (lf 1044951123838697520) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 9003074048749571244070) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 86441664369572064459407374) (lf 13691224140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 6567833598545164107784) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 855787295641944120) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 101716168335497) (lf 954876376337989678) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 801737494051029004) (lf 5302198343) (lf 5302198343)) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 2483101701) (lf 112163273048140) (lf 2483101701) (lf 2483101701)) (node (lf 7583703085) (lf 1098994317085540366) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 8707908119275567382548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114800375)) (node (node (lf 3288440841) (lf 13825065006) (lf 3288440841) (lf 3288440841)) (node (lf 8120639529) (lf 1098994319904112696) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 1062952877561839658) (lf 8389369941) (lf 8389369941)) (lf 17047683264)) (node (node (lf 1466531) (lf 17046683744) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 882808890184990728) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781927) (lf 1062977068025610344) (lf 16577781927) (lf 16577781927)) (lf 3318163)) (node (node (lf 32438747504683) (lf 1144014369366966326) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490495625) (lf 1098979471933243404) (lf 13490495625) (lf 13490495625)) (lf 62129856700463) (lf 13087752250))) (node (node (node (lf 2617368583) (lf 131954482577520) (lf 2617368583) (lf 2617368583)) (node (lf 3959873587) (lf 950360687451242532) (lf 3959873587) (lf 3959873587)) (node (lf 1728711) (lf 846773497975144484) (lf 1728711) (lf 1728711)) (lf 16712130793)) (node (node (lf 2080563207) (lf 12214829110) (lf 2080563207) (lf 2080563207)) (node (lf 138001394393267) (lf 801715503818178568) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 8560118009296671146032) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 127005875298439) (lf 864783491727212584) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115557171377) (lf 792714901499052044) (lf 106115557171377) (lf 106115557171377)) (lf 132506789404841) (lf 3178861)) (node (node (lf 59926403964965) (lf 9150539929242110165056) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 8781415869095107444750) (lf 59928551710789) (lf 59928551710789)) (lf 62129856913457) (lf 89620801241118))) (node (node (node (lf 110512261111941) (lf 10604216350) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852204069) (lf 950357389318963242) (lf 7852204069) (lf 7852204069)) (node (lf 8120901705) (lf 1062952877159186468) (lf 8120901705) (lf 8120901705)) (lf 8523833403)) (node (node (lf 12550627475) (lf 12885688384) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 6789140484234552836104) (lf 12685107373) (lf 12685107373)) (node (lf 8929278100447367282850) (lf 9003074054247129382960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 31339370061861) (lf 9150503889449974857772) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 765703198936973324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846266603) (lf 3408249)) (node (node (lf 846773498580123812) (lf 950349690455752712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12322920488879339913230) (lf 6789140490831622602772) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16175177905) (lf 102265520603182)))) (node (node (node (node (lf 1138823) (lf 918841539252813888) (lf 1138823) (lf 1138823)) (node (lf 91277957880799342247591950) (lf 116010825220108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1745107) (lf 6789203541226405904404) (lf 1745107) (lf 1745107)) (lf 136905641320661)) (node (node (lf 5301854223) (lf 113261241024556) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651925158) (lf 950360688390766642) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 7010555475006696325162) (lf 1728715) (lf 1728715)) (lf 17114816751)) (node (node (lf 12819095703) (lf 131955220676686) (lf 12819095703) (lf 12819095703)) (node (lf 34638307647519) (lf 7231916385199915925512) (lf 34638307647519) (lf 34638307647519)) (node (lf 15369543845) (lf 1098981675520393272) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 101716168319113) (lf 136347495694382) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503843527) (lf 882802288551657484) (lf 15503843527) (lf 15503843527)) (lf 132507057823917) (lf 10940039198))) (node (node (node (lf 2483200005) (lf 112163273277516) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 950360686377500692) (lf 7583834161) (lf 7583834161)) (node (lf 729159) (lf 9003074038853966594068) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 3422724115) (lf 16643981358) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297257) (lf 129756533588076) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810637) (lf 8707908131370195288106) (lf 1810637) (lf 1810637)) (lf 3227907)) (node (node (lf 125905692598437) (lf 16644014200) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356228145) (lf 1098981672299167752) (lf 35738356228145) (lf 35738356228145)) (node (lf 66528037642343) (lf 1099009163579523182) (lf 66528037642343) (lf 66528037642343)) (lf 3473761)) (node (node (lf 129205167038635) (lf 900822186498523194) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638012041) (lf 129754989428748) (lf 15638012041) (lf 15638012041)) (lf 140203907735787) (lf 13826023502))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 1044951123033391140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023647) (lf 9002803831672416895012) (lf 2023647) (lf 2023647)) (lf 16712114361)) (node (node (lf 10671546503) (lf 112162668904506) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 846754804398145544) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 855787295105073200) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 1035927981061849222) (lf 6863008542915004121128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953559217) (lf 882786895388639244) (lf 12953559217) (lf 12953559217)) (lf 136905372803301) (lf 3342701)) (node (node (lf 59926672416781) (lf 1080969472007602240) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980293) (lf 8707655914397899292686) (lf 13758980293) (lf 13758980293)) (lf 1657386792527921200) (lf 1116982328389730334))) (node (node (node (lf 109962438189190) (lf 100066832859176) (lf 109962438189190) (lf 109962438189190)) (node (lf 1499191) (lf 950367284923760682) (lf 1499191) (lf 1499191)) (node (lf 136354006204616) (lf 8707628905994274553894) (lf 136354006204616) (lf 136354006204616)) (lf 16846315707)) (node (node (lf 12684845205) (lf 139650862661696) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 9002749773083725561864) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258149) (lf 8707691962986127622194) (lf 7047258149) (lf 7047258149)) (lf 3522869)) (node (node (lf 57728185999397) (lf 100062001020974) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 1044926379994693644) (lf 112713432342661) (lf 112713432342661)) (lf 16040943819) (lf 3539321)) (node (node (lf 1062952877763674276) (lf 1004399483054063624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893197967) (lf 6494019607249497178132) (lf 13893197967) (lf 13893197967)) (lf 1974449) (lf 10939760686)))) (node (node (node (node (lf 1204363) (lf 107215269625920) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 129756532932620) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 846777894947979284) (lf 64327135043605) (lf 64327135043605)) (lf 136355885498580)) (node (node (lf 113810124955783) (lf 136350985551916) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 1062965522482430002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 9002803834970951778346) (lf 1663131) (lf 1663131)) (lf 17114718399)) (node (node (lf 1581215) (lf 14227865684) (lf 1581215) (lf 1581215)) (node (lf 96114251527134608856891438) (lf 6789203534629336137736) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7449927719) (lf 9003056044246666379320) (lf 7449927719) (lf 7449927719)) (lf 3424585)) (node (node (lf 128105521225897) (lf 139646433460270) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 828760191729549324) (lf 1646665) (lf 1646665)) (lf 1080994218402152620) (lf 1597486))) (node (node (node (lf 11074084997) (lf 116561319788628) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 1044957719029415956) (lf 132504104607917) (lf 132504104607917)) (node (lf 974919) (lf 6494019616045590200356) (lf 974919) (lf 974919)) (lf 9372063017957968363702)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261800) (lf 1071972722945146948) (lf 136352328261800) (lf 136352328261800)) (node (lf 778271) (lf 846774598292095024) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 1026913085091496068) (lf 819742001921966110) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047669808) (lf 9003074032256896827400) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 62129453998121) (lf 8781713156148537688168) (lf 62129453998121) (lf 62129453998121)) (lf 3162467)) (node (node (lf 1053936882281627786) (lf 1144016568389992506) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181295691) (lf 1062953972912341004) (lf 7181295691) (lf 7181295691)) (lf 140203773452495) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 102265185058846) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273685835922) (lf 1071972720797663268) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 9002812838871671652388) (lf 2023575) (lf 2023575)) (lf 16711884985)) (node (node (lf 3959676955) (lf 131953878499386) (lf 3959676955) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 6567707497755597504520) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1071960077219250224) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 22542605918217) (lf 864783493874843688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581241) (lf 765702099425329164) (lf 1581241) (lf 1581241)) (lf 136905372803241) (lf 3342703)) (node (node (lf 130304007577771) (lf 9371900865823608832078) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906480325) (lf 1062952875682791438) (lf 15906480325) (lf 15906480325)) (lf 16175194345) (lf 819747502097350696))) (node (node (node (lf 10403045515) (lf 113260972589096) (lf 10403045515) (lf 10403045515)) (node (lf 34638307680295) (lf 1098994318964588586) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007691) (lf 8707655927592038826022) (lf 1007691) (lf 1007691)) (lf 1711436586065756268)) (node (node (lf 14832607381) (lf 136352864600136) (lf 14832607381) (lf 14832607381)) (node (lf 35738356211759) (lf 8560036922513145774088) (lf 35738356211759) (lf 35738356211759)) (node (lf 7852564549) (lf 1098981675117740082) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 57727649128457) (lf 102262903357486) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 828755793682972684) (lf 125908377247941) (lf 125908377247941)) (lf 9224444023324234301610) (lf 3391869)) (node (node (lf 61026184060971) (lf 1044957718224109576) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717199) (lf 8560054943508725055508) (lf 131405532717199) (lf 131405532717199)) (lf 16846348531) (lf 900827140072210486)))) (node (node (node (node (lf 1597587) (lf 109964249792584) (lf 1597587) (lf 1597587)) (node (lf 62126769446959) (lf 950352989393338382) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771141) (lf 855787293226024980) (lf 134704738771141) (lf 134704738771141)) (lf 8523817079)) (node (node (lf 113260302033030) (lf 12482723886) (lf 113260302033030) (lf 113260302033030)) (node (lf 8120639543) (lf 1044951124375568440) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 9002812842170206535722) (lf 6510321749) (lf 6510321749)) (lf 17114800321)) (node (node (lf 352291) (lf 139652204838996) (lf 352291) (lf 352291)) (node (lf 105015911309471) (lf 846777894142672904) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257831) (lf 1062953978281427006) (lf 15638257831) (lf 15638257831)) (lf 3490127)) (node (node (lf 8560118005452542083208) (lf 954863184882860086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15638012103) (lf 1062947375842476044) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 13087719478))) (node (node (node (lf 13221798021) (lf 136352529055840) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 950356289404665892) (lf 131954281685164) (lf 131954281685164)) (node (lf 1827033) (lf 8707628904894762926116) (lf 1827033) (lf 1827033)) (lf 13872496543863466164280)) (node (node (lf 14295408773) (lf 116560447045686) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 666607512983797768) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457348696) (lf 8781451916583824146480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 88859811084653856798556166) (lf 1144001175227203614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 1062927584632881164) (lf 12953575609) (lf 12953575609)) (lf 108807751456828358694338600) (lf 3211625)) (node (node (lf 26941055131685) (lf 8855355995265201438784) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 7010501416418004992014) (lf 15772278987) (lf 15772278987)) (lf 1144046262788341966) (lf 1335420))) (node (node (node (lf 2751537159) (lf 116558836432926) (lf 2751537159) (lf 2751537159)) (node (lf 3422855189) (lf 116011094556710) (lf 3422855189) (lf 3422855189)) (node (lf 5973385289) (lf 8707691955289546227748) (lf 5973385289) (lf 5973385289)) (lf 8389615731)) (node (node (lf 1532059) (lf 109964048269376) (lf 1532059) (lf 1532059)) (node (lf 9224218816401005428890) (lf 9002677715489687502856) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925315) (lf 9002866888664269963312) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 57727649128487) (lf 7822338313941447966760) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 103365099159564) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 3506545)) (node (node (lf 103915728511141) (lf 1080980467123880020) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 8560172033800502018062) (lf 1695823) (lf 1695823)) (lf 16175194289) (lf 918841537910636588))) (node (node (node (lf 13624500363) (lf 11275305000) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 1004403883784994864) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 8560118003799113007142) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 10551960965571011592206) (lf 116561923440716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956079) (lf 7010528434717234380808) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443580645) (lf 8781695112063214223410) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 92919941079177) (lf 1080969471201902638) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 1044928579017981964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129722466349) (lf 3539325)) (node (node (lf 61027123601455) (lf 116008409006092) (lf 61027123601455) (lf 61027123601455)) (node (lf 16174932173) (lf 6789194534027151147028) (lf 16174932173) (lf 16174932173)) (lf 2007157) (lf 107214598537270))))))
set_option maxRecDepth 524288 in
private def p23763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363e0928d8e884f103c2134529881e14a2735c7351bd71c2c19c475b8eba1d6a598c633166238ca6accc7502f23562374c75d0dd11dde25b8dea851f190414787769a97352c72e8e699c061c0a598c66d064203945988e669aab12d46aa4e0d896a3832733c4bd01a2039408a4e658772126a731c65d1cbd39863318e5f8c1237d271fc4b10946197471f428f8ef21d9a146c28d08ae0a3a72ec6631cb7182433c47318e6218f26aacd550201396620686070839395e0808de99bd20cda72ac3f30139394e6f383349ca3170c33a4df5896211942518df49afb103c6be427984f21bce15e86f30df31de437c4e4f881a0d9420c46f18f061bc2676c24719d91d9670987649c9b18b431884e69c97386c19b4713881e1c4a724c47b1c1d1c2e386870a9c8f182c3204e45843a0cda721c7890e3b1d7438e4e418c1219026a3c621053e351a71fc6851c2a1302598cb3105b9388e25a83151c4538a620a840f01811cc621b839a897f118c25f46c78e021c243c187330d8e1cc471481008deb09e43b586f49c7b18a431284e69bd737ac0804e3b8ef21ddc33d4e398e021c243c187330d8e1cc408084750981382e17d8e0b1c21379e6f387809c4338843634e3787e616ea71ac66b0cd2139a70cc4130cd217f2366c6cd1c320cd2719c4bb0cda0c8c34d442b881e10aa213c36d084d38c620784269c5f1ccc3984e2d8166093a038c0cf071a1162037c06f000a01c2715c66d05d538a621984c09c4f198c33c4e258b5e16c42734e238b4a1a1a6fbc4b51bed38863c187289bef130439487830d8e1e046fb4e07896a381a70fcd451c3b0ccc70dc7311c331ccc3844e178cba35147078e158e52384e3c187809c2312d431182fb0d09383e25a862306261a12706c6851c171e043c187010665382618084b71c0f128c6e98df90eee10c43bc872b0981381606b8663096e03241238305057a1be43bc86c90201380e3bc87769c0312dc17980d7020137fe33c8dfd9aba35126fdc40d08ba10742a18d449bf312d432e8dd30d0a1ddc3bc87849bef040421d86849beb19e42608d5d9aba1dda6f9c40f0c2215b42734df185360cca6f7c47b0cf137b639986cc8edb1cc4399876c9bd70ccc6f4c6c71bcf1e0c3804dd38cba19e2095c033025536e623484ad085114a6255836d0851149e294852708b10ace09182b3051211642948dd28567048c0a582b30c5236e205bc4dd09c202dc12a4dd184ea145c6e84de58a0a166a03ec07d093535fe29285711afe053a6f1c56b0369378626e85968e9f049c3a740758ac6082403a81a8830b147c0c28da69bbf02646eec05108b1376e28c85b8840701d410181a89bb304441934dd78c563756236855b0cb1374e02c814c9ba3046c0aa820b0279373e03c81b69b9b065c120436b86b60f241b54dcb824e17d41294dc9824e17ec1294dc78daa1b3a6e2c127099e094a6e1c5150a7d37061ad841706d136fe093801104a536f62e085949b7717041204db98a5211626b1c03d1ac51d063b187409b6f15942cb4b1581d2039c01046b18dc61ac458a4db58a12165a089c113013136ce2898db18b8e14ea6d7c573093534fe0908d3e87b70f6c1e9849a826f048428181369b5b14246d5c121026d0e0e1ae83829b53016422c4da780a605326d2c1490296003c26a81ba9b471434099c12102651d3e0598d7a8d6b1ad43a746d58ee21b526d0c121007e143c09b46d98e8e160a358c6b10db1367e1fb849a9b3b0d7c02a83f90a460e526cdc639056936662ca8d978ace15a424d414789ce00840a384e7004218d46cac0d30529364e25680f88273048428685f5027200241294d918c961852370c6d70ee61b826c0c17b0242364409a84cb099a36026c8c005000e053426a81b69b1f15ac0db4d8d8bca165a6c5c0df05b5362609081389b0f0d7401f850f06fd36161ae803f0a1e0e026c1c1210a0604ca36fc7710dbd36060a68d7f801e06da3a6c01101811b0639080f88b0b1614044874d0e4e1b026bec4690e2712b421546bf8d7e1d8c3894d7b8bea0952098c121026135e6090803f0a1e04d26bbc57500fe06e239cc6b10e721322598c0790b3b15c40db45998b3213342ce4b15823e011c101813e813f1e0c363409d813a003c04f4b0d808a145409f4aff95fe2cc4586820716292cc60fb81f516612bfe57c8b0503fe2bfa6bac0dd1ae701fc24d4077887e10f403b807b093535c603c856b037535be2f782409adb08bc10e88ac95df057c0a98aec95a32b4456f825f15dd2b46131826115a135ae2b885ba9ad315cc0db4d678ce219bc2734d659a9a045407180209ac70d74212850b070515be090850f027115b62b7856d093535861df849b0ada0fea390c0db01ba00822a1c72b0a831de439044c78a86131c2a04d5f81c602026aec7790e551c7e1e083fa8d1b12ec22c868d09351a6625d84590d32126a35bc6b70e3d10d621d84350d09356e33685fb04a935665788b0902c62c422dfc571037516f62df84d50b79355e25b80d70cce040c6aac6851aa71b34399878a9aa306cc0db80df0ae6353e2ba849a85b30b2403e81b885af0b6424c82d69a9b032c07081149a970a941994d4985360bbc6a3c24704f109b6123826c9a8b12c422e849f0981350e475829b1189350606481009a7f00ec09c4d3d8166094a69dc11b0255) (q (ReplayFast.packedGroup 6 0x2ad472e8886956b12ec17280df0cda126c30b8ab49e0b222408b88911132214444b8d450e52384c34f8f049e270c2c75b430f861e3c4604681049bdf15d403f81b68e2b224c4448ef906ae37bc236871511223c3e44c889b112e3c363038f098cba37d238ac889022e11142218891113221446a28729013e1b9c38a831d052a04ec441808d04423c2444380d71e170c2408147158e2a2222784c2e501be19b416e869b034a167c1074f0781ae0c343338df69bdf224444c888906ae129c30688931a8a1cac7018e27110e3be408b885101be0b943948e131bde3c1644d8e179ac2220a6f7c4a70c1a35143958e031c4e221c38a83190e52027c2e086330d3e19b430b869b05ba3c146f780ff01860a5473f8ab51cf11c5630688851c2e1c5444d869f112d1c5614f87149e0b02344414f01800e3c02781c66d05b53c0625786c09dff197430f86750c7a170c3414efd895e126a77dc135000a053277cc89108ba224a38acd450e5a1cdc3208621110916de38a86d28b6b16dc2da84e69def141c1bf4ef5872a1162743c0c91d0d3b6e76d80fe9de70ef41ee4ef19c5e1302777c5f30c293bb6336869a9dd70a7c3204ec988ee0f321e5c57b1d920f2a774ce2f09853b9e1c384b28db3132436c473186421a6a29cc0610a721cc2772ce210981042e25e8453088e042a2fec24b0bf9042e34d810b09353b8e3118e8a8aa7154c2734ee18a1e0e0a76fc65b09353b7638e872e9db710e41f14ed98b463b5e1f383e5087211e407f4ed58712101a6a3ce130e3619742d18683086e0f9a359c3051a8d1abe359852f0d5d3b4e2cf86829da317ec69e4ecf9ce219d2755ceab0f113b361f08e430d053b2e1e68ec988ee19d2763c0d10c660c941484ec5892a0f72761c1450c6a14aa760c633064a1a6a75fc55b0aa60dfa743c0d71d0d3af6024806a8967023c2594ebb8e3a1b2a75cc3f30d353ade2d286869d6b19743414eb388761902758c4770d053abe23d84b49c93027c70987339c921cca756c55f09d214f42c1873b0e7d3aae38e83e49d530b5424d4d53811a0c540828d5309693a9e07281149d3701e42ce4e0f86263a6c7074ea58c3e12d21fbc56d07ee0f0a751c3651d2d3a8622281149d3f14142cb4e9d8776126a3c1c0d30f053a6e3c58e999bda041274bc49f0c0e150e6a2854308313a563788d469b4b127c6d24e9387ce390c343441b8836150439584c08d6f1adc3af4e9181960082747c2ed1d1b187c745c65d09693a262bd85ca8c3b142c1bf46178c3a133c30b4e878cce0c146aa4e8588f20f8a73dc4ef1a753696260872b0a82369272bc49f0c0e13042a1841c8173032c05c4e398ada16ea6ffc50106fd36560a18d948adf00fc2b74dfb813e37ce39484c49bc70ed41f04da58c1610726bfc5a506221a226b2c3d10935358632e8e229aaf18ac32c4039806a00e42144d51809e1162586c3771c612bbe2ff85790ce91e0e06680208ef3183c6f944b3896639ea3b9c4a31bfd12c62588e388d8f12c43634771897a35923b5c1251aa11da606b8e568ec7127c6fd475d89723582136c29b04d91d5e1868d56825713ec0954071897a01c23a8c1251b491d260928de284070474101436b89e60daa3a2c1251afd1c360ae8aee8d0b05945864103896e040a262c4b1098904fe08e813e827b047409e41a9823e06a20d5c11f03550d9e1ad836686d30d6c1b443e389660f8a20ec40d083910662068418898712c426144b5896a1a12083c4b7020d03fe25b80fe820b12dc0824687896a1a1a341c4b50d051a2e25a868a87d312cc1f443e789660f9a1f0c4b307c10f9625983e48ddf1c3437740038ec6000a388c7730e211b463b986d08e771dcc3a446c38eba1b0a39bc76b0ed11c663bc871888fb1e0c23e46f78f061bda373c7830dcd1bfe37f87568e4f1bfc3a247158dfe1c5235dc7270d7513263b884c88e4b1dc43a844c98e6e1322357c73b099111f6392847c80071abc0014e838a2a050608e8140897f12c425f4d9189fe3642080c4b702013a0600b8254884f11a425584268d1312d43444e2d824e38b26dcc40f1b7101d608f80749b9f04946e74dd7855e375a6d3c1231b4d35c60928d709af7049c6bd4e7f8a4a35aa6b4c1251ad11c7e25c871e9ab7049c6ad45bf824a16fa1bdc35d06f50e061ae83808bfb104c2fe42d9824a0b6205cc415017104d60908134829f048c0a741b3824a06ca0a6c1230299052e091814a8293048c0a4442d881e10b2214c40f08510f0e1b083c286fb0d741be437f86ba0dfa1cac35f072906ee09281ba836b04940da41b9824a06e20dbc125036d0fee25c83fa8d3712ec34d4255824e095212bc12704ad094e0938252849f049c1274251824e094269ec1271a79399e18f8e669c3318b470c4185824606126bbc1251aed36060e98d809a9b12f46a6455588da155432c4115897a045273ec38b08b139ee07f847907c51d963b286409cf312e41c484589cef09a41358c589ceb0c7c06882909ce7105c5464e718e461df2260c4b10981379e6f383369cdf1c0419a47178ed61c5a3c0c783096a1e043424e6d8cce12d418386230d0937de6fb84330862355272bc4650cce0c346fb441b881a106a6a0c4b71cad1ace00187270d651676092859c8e6712dc1898d408e471ccc39146c58e1a1b1238dc7830e35) (ReplayFast.packedGroup 6 0xbd47fa4ff98c3e0c046fc4ecd8b463b327fbc6330c5a094a7fac61f094a181c6fc4f4789523d1a707c0c91c1d1dce30687729f4705bc7d14d7f8c4635fa7cfc56b1f3d32ce1348cb29e7306fc79c491b9e52246a187c0c9061d3a5e22e8e96884b142c2124ff38cba38427c7c3c11f1d315e01b8c56825701e40d9411b823604aa1b5c02d06d53fc62fc84dd09ae16ec2fd869a8837117424f841a9fdf199c17a8ea49fdb12fc397875b0b9d3fae20784ad07ef126c03d83f69b4b0d7427184d1095a36927f4c62708b134266868ba3079234223f1cd0d1a5a099c63347df8fbe1f8c417857f108d20a63058609106d1f862358d548fbf1f7c2bd85810fc11f7e414857d0fbd1c3617280df06363c0a2aec55d0e1a34e27f3c4af07b93e061b285811771369630a8e30983b19cc24d446788be119c41a441d8c0e10725f6c4651b492b865f28c1d04b22fb22dcc5b907f51c367c0883c82af2b840ab870d186a05a457b4fe5861a3f8e25a8fe188760402167c2cf09353f7e7ee8ca3039a322a7eec1bf038e33227edcb89174a070c5bb415795c22c44625815718e93f662358fd7895a10a27e7c46b08513b3e0688294883b129c767841c884b10941c045538a96154a33ec2271f9d19de33b84730cf93f3e2be85ca9caf119472b47f19f9e27a23f7c7ef0fe2139a77dc51f02f6140c77d4a5194a2284a7eac127024a0b7a2bbc57709cd1a1608e86849f8b013403449e993d23f127e9cf4d0a753f4653f81cf15453f3e28f814a949b284c52681cb15053f3625e81189f9712ec3538fc98aae1aa27e3c503032600dc09a4a51949a074455849f78d4e1aa42f5865893d327a44fb816914a127a60b589e880db0ebc0364fc5948227bc0b88a8893d305dc4f44fc3809a05227e0c51f02993a1e3118e869f7f192c3094fbd89761aa27ddc0451f593ee60c1804d0a4a05327dbc27502793ed602281409f67158c0d44fb18b8e144c29e420d808e08347d64faf809a00827d6c517027d3eae2c584e69f5301e42df4fa789861314238842f07c53e9629e8d338e4e1b72674c5251b4d32ce1328c68995732ac66f8c97040e33a2655ccb31a6607dc6554cb383ea07fc6594fa382d605c45844fa1804e34ea7cfc50903b6166a71bc5650a4a175471b4f9d805634ea7cdc3a71b0d37ee0478dfb02053e662d486869f2f169c1f24f9584ca096c6214f939f26099412d8c549f27317c12f8cee9f2315942ca4f8f812a357a7c6c46309893e2e46f842711c13c4e3338f129f13014c77f4f87895e03e21f0c7890f161c7471783e1085e13027c2cb8b188e074466a4f83853e2302678c75b0e5d2bc610087e695c32bc40b5815f02ee2b82578ccf102e205645784cf199e22b8a7becf831efa2de40e38b5e9efb07247be4f83975e319c0e28ca69f0320fc299881e9eff1b1439a4f7d83a230f2772c0a31dca03fa654c1cf19513dee0e08b969ef3310463581c3189d3dde5b28c6b039e313a678c1651861315e0c58130987330e462b81c7038a2e7a62bcc5503922d6a61ccc9d187207445ba4c15982a315c65e81bf18a9315e0e181c71885305664e8c89039a30e2607c5091a7d2f966078c1518ae09a45f24c1584ce099460a4c0f99e2303c1358c509eeb3dd45ad81bf170d3dd60e281c118853dce00e801f1c993dc65ba8c89039630e27b7c50902653db646c8f6b8c12236a7b4c3e508e213027b3c4a109813d9604b809500413d8e01d842c9ec300ec01f84289dff053c31885250d3535562568e308627032431084650626355477f84c09ebf17d47aec5050c293d6e30a850b08513d66242848705b93d5e293814e8a53102420384690a513d562b483c29da30b7476882d69ea719d40438ec89ea3133c1284f4f8a7a3d3639386d29b8f13bc69d8dc7027d3d2e064830f11613d263118e3e8b6f18343b140e18b6e0d9a05cc0e101710c1606b866306091d0e35d87429d230fcc20349d7876a0f92379c21717151ace0678e90860b091c18286f30d6526364eb85a713193d1e2bd86630cf51ace06486b281b7036c1e1849a9e8b19ac34d4f43972a071464b4f4183663cda79fc5b301353cf62c0867a9ae3079c6b881f0851f18241474f379e6e3cfc79e8c8c9e7f06fc0e58b789e7b07145c54f37988e3cdc61e4f3b837e07346534f39838e335279bc1c116bd3cd60df81cb1709035605880d48e9b00143a64f3380763cc62868d889e5f001c00b80c09e5311947944f2d807a0e0a795c47309813ca623089168a3b0eac1cf84588a37147428d84589a5f0fcc69747818f021302195c4bd09760caa738ce711ba51d96304865d0eca12d2793c61f0c4223224d1c61f0c42268a792c5f91a793c8e2fa8d3c9e430b6c6b482d69e3f001c0db4d5588ea11cc6aa4f1d846607c278dc1af09cd0a3e1478e5c9e33037c78147818f021ca278bc6070c813c5611085a50b993c4603c80209e1f0fcc2044db58ad636d2782c667061612d277fce490e513be61b0849a8e2b3be438a88911e1e224a38ac8890e2a1a8444a4ef991121c5435188949dcf0c5478847158e2a224a751c221011a02aa55ac60d1c4d222e22b81148e2b1c5477c8889022e3c1431c888b112222644288ea30a66127c6a28607111a1ca4395872d095e027c38d8e131c061cdc77f863d113610ec773888f0772))) (q (ReplayFast.packedGroup 6 0x18547c8871308861a6a3b2c4cf09ba165229cc59f1d1112de19680fb0b8203f2259c4610ec903f623e80fd0472218443384b308ca1a84434829f0eca0c4442944b388ca128405d88550f221e3c25982e506321a84434861f0cba130472b872b0e5a217c70187370c12190433a84b705320a9c2bc8851109e08dc82144b390ae1a84434861f094239743ba8e131e0908e623e8239096640b43508313862624ca259d02104710f1e2848d88847311f411c83c708ca12846dc43c788fa03f411c8769078e11f43048f090d421194250853905320aac440860909821ca4396809f0e361cdc38b84b28a731a8423284a10176130472b87290e561cb448f809f0e36380c39b87170c123d4c44d8d5311020a9c259c5390c8223ec21d84370966100448a4d53846e0c6417286a10c121f0c3e290430af219da3b4d03108ca12846a9861f1c7e1da481c4d5388ca1284260872b1c061a8430490328eaf06b416e423981fa11f44608f0d124a1d5c46a831905ca1ecc3da80bb0952197430488ab1aa60c542198ea50eca1e1414c82a70a82380c43d8e590cea12dc11c89170af2224c821c0bf017a07b40f881ad035e04bc01081470c5e36526a9c65d0c3e354a775c50d1b55258e4b1830d062a25d24b1ceeb136d1d9630f876481fb03f4430896301fa4086821847c9afb12b46be9020a0871a84493892501921884820c65d1aa7354c455503f87220fea4b1c0fd12c6218281ac4ad0935258e07e88c112c624923abc61f0eae0234455496388fa258c786c6a1124d258e30484a90c72258c46a82e506323c3430b90351a4139c67388418a06b0c544555023895a3d6e7ad87129dd70c244c940fd8942119407e86211dd60a7c260872d0e6e190430488669dd703f423284a10982408c3048eeaa05b1194250860909823bae39687370c421194775502388ca12842608729013e3d2a3c0c30f116503f623e80fd10ce119425084c10e56380c35088690c12374a07ec47d078e11f407e860908ca128426087290e56027c7018e5d0f021a84819861f20691e0623e87811e1b0b9425688f181be03e23c0c78111f23c9c48e478188ca12842608729013e1a844788f27123e187c3c088a891e323ec78688f09e4f1194250902c9b731304394809f0d423c9a07ec0fd10aa219c350886908ca18e43048f0d10be35f46dc83710942408c42b903b89823a3e6ae8e2692c718244b18e26879b187c72040fd894218e474780fd1afa36e41b8902320760f3281ec729013e0afa81dc5ff0d42119426087290e56384c70190331e0e3a3481cc315113d40ce71388dca0470b9406f8319204503f674780fd078d40c625083cd88ca1304394809f079a187c7839034879b1a8449943c788ca128435089330c3e1304394809f0f0222c207ec0fd05ca0ba43048465094213046fa872b08ee198c38c83cd110d03f607e8465094213043958e031cba234c78686a1078d03f631c861706321a843048465094213043958e031ba6128423284c10e56380c394871b013e182481884391a4219e407e847708020f8c48a50318c1219e423d840101fe023c48a4e8f88ca1284260872b1c0640c46be8db906e23a3c17288c71cba22d2747c46509821cac70187291c26231c31c8e5d0c2a3bbc45a85f501be1a8416d8e8f119140c681988be9e4f23247939030a0671a8481950378b12139a15fc8dd057e0c244594f059e0a214a15fc8dd057e22ca1e3c8dd078e24ca81ac781113d40ce4648f0d118d0f362c08087079940c63c0889c88fb11f4817c11711d140b630585429dab3b541d8502b8e6e409a23ec47d11d140a62838f2ca04f1884775454386ca150a23ec47d10c5407e286861488fb11f4490501d87f60e242054e978a0a364e7c88f450b2911f6495847d203d258e3ba830d1c263a3223ec46509521304394872b1c261504701847d12c602ec72c89191cba235c6c9892d1d1a0c544564d938632037c256840f078a34be25d86330cda2f64776849b0ada0fb41e14bd9897619b46b982dc92c712a423284c10e52027c4b1892d0c3e40724b1c4a908ca13043958e031cba235c18c86331dda167c23e80df115a364c254846509821ca438d808d13ae243c30486390c2e34bc5ec447d85ca0ba423e89630c1212de2c0867688fb12a472e440d80ce01021e3c4a908ca13042068e970c0e1cac7018729096e12a406b866308fa0f1c33a501f9256407c254846509821cb439b88c30c423902812c04d029d3d4e7018719095216047a950239dde185412582daa043361c21642bf81ae023408141a7834e0afa80fc29f118540764568781862a02343c0901b88f6040a80cc21f044a220a80bc3330eee1c0c23d90159c06396a6f3c2ff1bce3a3235bc5a720261adc74450138b4e275a808ce69066937a604682fd1bd20412807c22306713b262398ec8a01b02f405f8020a01718242bd8676a013027c709810308f63a92803c5470aa238d24e4c6090c162722802cd1f194e0aec67a500386be104422c40db802e105406d4f799ef2400c0e681bf1961400e67381c7192d40065ca8417168d324664881cf038232b2648cce1039232421e0c0dd078202027ffcb53168607345a34ca9838232a27feccd119b2105c6004e47871a016a321c4611c8d18fe31f84310c853fee3448e4313ad1076230841c9feb) (q (ReplayFast.packedGroup 6 0x14c406f82e50cda0c6c16e81a50e620d5c1ac859f1162088404685cd041e02ac2968535027601740d0887e8a633d2c463452f895e12ec1dc85b52166419a1efc465202e40ac39640c788ca031c2628729013e3c2c73088b085570cb407d89b0818f18041ef82ab0cfe181446d8465098a1cbc3ad872d0e6e1cac7018729013e233c25087a50f420cb42bd8f6b1d9619d4041808508f6198432f80c501fe3b9404685cf1d1214bc29887390eaa16b2062c43b018e0314357863c8c0b0cb407d86048c030aac37e8600936308e448146fd81ae11947308913215a241a300c32d01f61804302c2391361180623284c50e521c6c44f88cf20262342155c46521621314394872b013e380c1558f0b215e22c2155c465098a1cbc3ad87350d8a1ca438d809f11b61e8c3d3889f09460884046830f015622d4319831d0b4223441dc83fd119a14cc85580610b9a15f4438859f110e0aac34d82e9046642cc3348e35028a40822d0c08d0b4e3b5a1dbc2270b9d0c5e04784a308ca131439687370e56380c394871b087210ec06483e307ce11e423b83b70b4237ec72883170c02181439c86fca16712bc2c981f10a1e0f72728ce510c7942c646b8465115a24ac7858e21202d42be2518e5c9e17035c78550ad89421304394809f0e360ed40478eda9ed31b2c04f871d0e523da2785c08d1e1542ae2998feca1530e3c22c50a781be3f52852c2a710e5428e1b289168e6318cc3984425807a1092850c2250669406680c88ad042a225284fc6ff0db9427629985cc8c3b10a430e842a9de33bc4384509b807604c23a9c73b0ea542660938123052d050e0a18e46a12f049c09282d69dd700ec775502b8c1240aa84ac5070a0a38c2849c4d50b2d0b662b582d89d97128c23280fb047215ec2608ecb0e553c5e2bc8fdb0392073c6454ddd80aa37726a0c5eb0d5911862308f16879712a41e54995843a26524a5c2f901923502115c21f0456252a848c4a7211f181c71346778cee1caa846c70b0669422e0d682dea113088c19a46cd80a60262080c6cd02013b7e1de8edea10f119480b441d894e1072842c4470935420e2538e268cf3198c8088678a0f311dc2388e5aa02f128c2604eb3a0f21ab23bbc609054a0ccc38287371d66405c23a87769d6710cc7594ec98b02021c7648f3ca0d710cc83550818b6641da31fc2a70c7d41f61b2907ca0ff0ed41f1507d88c2129420c5009811a0c54804507b85ce03e283cc6a70bb641de31983211dd941d6283837aa0e739a41984f3d89523cf2838c4a91c4d2776304860b13b918fe29a863ea0df0b741e1c575078541b610e889ea0d71cdc7594de7843a379a834c2211141419e2b88d73036e103c79780f89bc710dc6f146779c0619da765c7191c063b2a831c0bb01f141760788712932b08bc4ca5015a02a1d9a7fcc68f093526b632e8663135935ce6b9876a8c83188415086408d5f14c43574e3b890a41726a5c70308f638ea07ecd4b1182032407e88e705f23e0c83189249a97352c07e88e70c72249425486091ff2249c19086331dda41962ed86ac9bd308746f450638952405a830c71b07d1404e0499012a0bf16fc786905b81ba126a6a5c0fd1a9603f482d505d893203e282dd05b05fa0bcc4ba505ba0b626a26a5c9250952352a82dc30912f94166266858f037607aa6a5c8e71a96235282bcc5919d6097c60b5055891e0fea822c4cb2089307627184df06c230722dcc4d906be137c1b085b8a0a7176c1fd505180920262827c295051a18bc12a4ee1807e3b82826c03b1b55412e04680fe81fb03f44925049899a133c33946378be2185426586369f5f05240a580570a4d3e4e2bf8227010e2e4a786c07f03753c162b581b89bff048409281e69a33049c124814681fb182407e44b7874a37fa211c50f1a7d10762308e5881fb108c07e841d06ae3c147c983591a31107625b80f1084603f42bd8f05083a34b26dcc0b30521107625b80fd08460d5c07580f10b820f1431c859904661a941a2841d0cda3c6416e81270166076c2b581ad0b2a134427e819d034600d47d7441d8af602ec20e4da581be19b416e441d91aa198c20e89169a13141c2b4859488470d5c25b80bd017e12b420780fd0b820f1431c86a501e203ac1a28d091f063e4c3198d95084641242348da51c62412c1b88d931b71108e7c186331f26365405e80bf095a103c2e083c50c723c342118da51b72412e78c8bd9024e0082684c4bb095a103c2bd85c1078a342468d904908d238c41b88d989a1317041e28d631e1a3422824c5c1078a102a823c56b0b29411626a8594a07315ac0dd503380760302818c443088a0a4207ec32d01f603f2816c4cd09ba1852812c08f07c53c363b28f5c9957012403447698cc619744a944b786ae1da419680fb047212dc1e28351068a0d64655857b0c1234b25e8c221011a365404c8bd0995718246558f0c9f270a9c43d4cab8b323e4c0ed85091f2232ac4555021851a0a5406682549f2732cc4788c0c9e1b182468cc8f11999344e6648d130b8e3462784c19d204a068a3b4c6390ed2185a782c6390c2d395e7c98c1b17d6096460948f1844222aa3b4c639096e1a941a8832d01f608e41a284ad11e218e41e287691b7315ec46a8d1f061222aa6a9c5f5203d1da62568d530b2a19ac3b44d538a0a141c21647698eca) (ReplayFast.packedGroup 6 0x10ee319869a87cb0f9c1f284371d6110e60828103087210ec23c847b07d2390c3454d478502351a6f4c39906cd35fe0ed83c69a8f05f40a44d09849e094400884d7029d2fb639c8d7e97a30bbc1994b0d845e39ac261471d8ad6373a365c6cb1ed21c7421783e68e63128c26147158e2a1ca4398479d8c2211ac586465f86ae0ad2298c45d0a6117f631785fc87a70f4c68445758aea3c32047c0ff011e1e7432f8bd1123e40f46a24bd1884e17fc49984a31d1e130a577c4a32075197e783830d17a2128c39487310cbd1e7604780ff0f3a23ec81e8f8c8f3b3c1c5e884a30e523e3447c408f8f3a03fc5f6808f11b923462fa861a811f03fc1fe88d711a2236c04784a31a8e394229bc31515dd0e6e116853701560e6c0458385086e3b4c1fd4bed81fe1e7446e80ff17da1ca470988d711b6358444f479d81f61e7408c4bed9f1a23325e8c0d71c26027c3338fe4936303244d84aef813e2bbc5f64731811e1cc4262847508e210bc0818ebb20492bbe046901a93630a6c6f44911845e130c8468734914f392472847558b220f722a7c54f0cb11cce15183388e63130c38a87288dfb037c1738f868b430234707452f9fe234f2258c415018103fe25780df01fe19b425d867d06f203ec08c82e50d3e0c6c3508fd505ba24a437e83590e5212c448883b909361124209852f1dd912c638d809f0b4222ba21ac32d02310f2e04f8e130d0e1a2423d8fe086ef143430d42ab86021c0438484b11c2638bc79584348347197414d8e0a81ff0aac3ce8e4101fe068c495893305ca22c418a82211cb1069629b8fec834702ec25185b70986247c394865d17da22a207fc0ff126624ac0d281a30e51069626284c31f1a10bc218847308e223e41fe8ecd1225068e495840f01be12bc04f871b034a244c25c83b90936196c5f688b081ff1ccc235840f01be12bc25183770f8a1f0c49684c30e521cac39a809f0e360f2c70186c50eaa226c07f8319055a22cc04682210b4202ac48a805d09720ee41fe849b11f619c43378061110208cc5e881a3025e2bbc4d84377894619741bb87311c2e130c394872b013e1c6c7098e031ac206941ac82e5017e229c0f885790cf5229e1728319212e18ac156840f01be12bc3cb88a709720ee41fe90b30936359c6d5854b028a365403581a09c2f128c261865d0e5222b45f6ce13013e0c5421a8ee68e63130c394809f1c261cc21bbc4a306ee225426187291c26385a1bbc2e506ee0d642518e650cba374c33d857917da3e141338b5f839e2d7a732cee90ef91cce1bc8733125d39661a28359199d1cce1bc89310cba1bf43948e130e651e76351879c9ca31ca4261430f861e38842614377817e3ccc6c483770fc11e761bc89310f3a24ba720c2e501be3e1a3cec3ff12221e744574dfb816640ca0d1c553034537ce2818d3e9a5f0b0414a4d198a0a186a5f6c35718b20d640e68cc297a30b9484b8233208526c633786710aa6359c3148658933f0d841ae83dc921f092c68c48bd8cba19ea3cec3150f391e9620a841304a51e7632e8f990f3a1e2c21987a19c5e405a3cecf990f16024c74c47998cba1a1a3c0c3b9207d1d562be867a8e733ba43c54733915e24c471189288e631ccc46188c71ac2227238ac71b013e023c082810308723a1237ec4c3094624ba373c29f116d10fe21e843f1ae5031e2ff80c68d5f0ef4040467d88223be2330c4a30cf5197e1fe89128c7f0f741dc84088c7b128c6e9460b8a160f72302c0c501f118062d986ac8b9b037c83d45ad9aba19ea29ac6090c16267a298c49f08310ece1dc908507f50de604182ab81f6046211cc2a51c81020e0418465047240246f942399cc622c2041c32d01f6020c2e0823905561a8448442ab88ca0aac49990170e5212bc1bc80df05ca18241d9840f1bea0f2e32d83cb122a0f8e25c8e648797023c38d809f08f611dc76d43b39266119480b872b0a8212bc48f906308390de6232903d202d0c5e1bc842885571a84041c083041f18e435241a5811e3b6207fc7811191031e1b183ca818b12bc24b83dc80b7114c02d408388ca031c06f82e50cda0c6c7ea8f1905ba069480b87290e5a027c38d873701061ee415583590c12409c46187310496167c297890f011e3b5a042c7110e7d020e23281a5202e1cb439b872b1c061ca404f84a3018e0cb430480ff041e409c45d879d0f3215ec7658675010a020c23d86610cbe0314825889c841f083c207831b01be0b942568d2e841f119480b872b0c121cb439b8e03041e409c80588ba841f18e430b84650cda0c6c80b872d0e6e1cac30483570e5e1d6c70180df05ca0b7419686330e620d642cf867d0e2a06b431f900b01f622945e8887481ff1194063866d0636069480b872d0e6e1ca438d872b0c120d5c701809f0946037c17282b9097619fc1968639095e0d64298840f041e126c1d983b9204e1e743cc88bd011e16841f283e3062e03fa298c465202e1ca438d872b0c121cb439b8541013e128c17280df0a62409c45f8bed01763e1a298c0df05ca19b418d82dd1e323f54398824b04923e1c05d80c11cb20034454852f0b42242a07fc0ff086e11ec728420f9e32092c33687310c6612bc06f82dd1faa12ec2078bd909360d841dc8e7f052a1114069900d2045069606384651256131439487350e5e027c37386c50eb6)))) (q (q (ReplayFast.packedGroup 6 0x1a7442684390fdd0f861f086830d3a1f52341c69d0fe61a8c40c82fd0e290f861f0871508720c0435187ea87c319743e683b50b521f221dac4a1076a0f846f186830e5210c426047398f7a1ec43e08407022e1ebc34e84a309861ca43cf880f1032197439c479f82061e9c251869d0ffe1e7a365c46d076110e604985a9062a1b2c21c4e219c421cc23d8c7bd1fe63bf43e290030f6235143958e030f823bf43e287b10c1a18f2801c4af06ba11ac71887c10bfe128c32e84c30e56380c33a8579133d3fce08187a69e9712ac7e7479f8f82130c3cf87c50e52384c7f94efd8cda12ec1b0841101be3bf23ffc01b002a026c73341038ffe040a75dc60710651ffe3da83790ffd3a6641d8607109937f630388228fff1e4408b87fe983b0a8419b47ff82321eac08187ff0f6a036425e8465098a3aec3958e0321060ae4208884d183a128c84784ad10751ffe3da81030f5637f473087fe9bfb119426287350e1641aa5f3c4691aa9040e08187bc97cb034479541a785e2069a3aac3251e951bbe257835d06c21d52081c1030f561a7c3774ae18136045239cce990fd5150e22e85428ddf1f1415c84df09c61f0433987b509463c1c3c890c90cfa12b43d8442995c22f9412e826117cd09b639c8e6c82071ed413687af0f221f0425184c301ae0bcc394809f0206024c3cb426d8f8212f4136879f01a2400c86487b084db128c1368dfd0f6109b61ae846b0fc212b42ff84290176389c13686ef0efd420e192801b002a03443b3427985de09e2801c46b0c56400a3b3c09b1e55118623086070ece380c8414c618cba1dca570cbe515c2096c12f8c609d0b064c74250d386223d22868c491091611625bbcb5d16ee071c5d249b793260bc44db50cf85ca0b5a81bc44f089203d40768d968b1f163c81b50cd8c5618cc355403189d60e6401850cb8a1a2342828c11120a143262518dfd9bfa2ad25c4cb8916ba06fc5bb50c79c5e1cc2745d01708623a2a72ece5d115d3d467a88daa9e733fc412942df9e720b7a0aac155198d4316317824b05211cce11487329fdf11ac38946439fde1e1c39b82a50c851a1e7298686a1873d847984e439b52390a6a7cd4f05c143063788d489bd300a46f450bf98fe05ac63850bd806a030285dc02500c542e62f786ac9f4b059428a8399005213cc77286850afe3e926e0c1bd026100c60188dc0a16f06f42b750b5808a14540b28140a16706f401b8130a16306f462b4d338a2a34ca857c4dd0a0a0bac30d84ad01be365a3a1c53f0e86018a856c50d037a11ac6c484ad1ec1131e816859a810b021426350ab89ba166a20fcd3f1e62186c747841f1ec101ae1cb806aa1270b1c2fd8254a11b06540374f63807e3d8a842c6b308b10f9e1c383e69d2716a4749507b843a0cd2835c2a117a1419e31582929d530b4c75450638c4e3752825c3810c7d02a605484c29c03389c3ba877d013e38bc70090438866405a81fc46d1cf116f61f985bc851b049c091828c9bd313b46f4503d81ca19b419182dc8003145c2b18205000134ce09f8d330a7540ee27e8594876712e425783b29f933f2432c502b8b7e06ec2b9843a9d4b19747298ea4a04b1e9469e85fb0935406e1508e0aa017096468240138026006404d4e95877a026a72dc127024a0b8237dc41304a90a3e110898084f3198c30482a5048e188413c84751cb60a3c3ba84331d2909e631082bd04f241ac37d48299052402a809c07b01351afe35f8088986f072461b49d18996424a4e3c9c913a218344e3500b906a1834424496d8576080413b896c8c87187c3214f3b8bde08fa79cc0df05a235ca73bce771e763ce46464e77988e319c0e18c3c982f305c73b8d0e98b3316412e826718a5316662c826119d540260c68d828eaf008458a87569fdb123c73c4fe5822202727f0c02509d60e6420b83691fab021429f4fb781be0b2c6b94cf7831233da7cec1df18ad3e2601a819519550ace1598fae9d5716a40488eab0d05378e38d8e131bc50ab6156862b052125a62c0857b12d1147e265851f0c36196275bc65d1d6d3e1677883349d5f0bc4199414d9d3a139a02cc059029939be10f82f106690aae38082ab0d8e384c2188eae911702c406046b191161a6a1e5c301079639ba2c6c58d09cd080e35882029eff1a5c2de4f6b8a3e369a2bbc4110826123c24885768a0314041c042b3850e0aca67bc1df026531a667b8be918d2098c6294cf799ee30441308c2299ef09ac12f8cf69ed3003c0038068800304fc00081a89e97034421d849902293cae06c81149e1b11b420543bf877e0fea4bfc229045a25fa77fc011002e026a3f8c7f11f5d02a67bf80a89df319b41f1844907e63bb277ac5f504a13b96276868506ce1c4436b4edb832a01a2724c07903752d7e7248b5e9db303943368e331d360b7276bceff1f12033c08a4ed382b63eda766c57303713b2e67b8c6904b2343a33ec4bd01b219f275dceb11c2a3fba758c46509890f9638d8e1307c93a66709871b0b52378e6f186829d1f186c7e786149d0b00dc09b4e7f82d63e720fdc04703f604fa732cc4518ba057c6194be797ce098c6304e499c923e140e58bae9c9307440e68b8a96bf319c5af8f849c87149c77a4e418696193c15b4e17865a0a946a14e0f8ae606d2345c5f32092186a23dc4a1098511e620784130c35) (q (ReplayFast.packedGroup 6 0x18e2b180630b8e144c37286ff0b550506209840f09fe3efa031c1f71f6500961408a3b00c63a141408a3b00c600dc0128a63091e104c2078415090229c41a38a6f140a13e453b81411bc6063c5158dad082e29cc1ee83c912be057c1318a5d14ce09f4129414182820a0451d84f914ee29c4534863b004a298c0ba843d08921964502834714de123c240850914e60f740e783c912c204bc4b34141850228ec0a0806309f229dc53480371b5605fc121825d14cd13e6209840f06ed108e01b818f00d10d1e2078281147636141d38063940a018c4f5424388261054224844b04aa34bc1294141804a298c1408a3b140a2d2c1a380a713d504de0c8813680c700940538a62804b0a0451d802503be29aa012c2811476090c6d184f913d60a0451d82431e6628ac012815102f606240c68a5d14d229c40228515084629bc1cc80630d721b540a0826f04e604e45334423850215bc51d424389f20a0451d8a770486179c0a8817b0312063452e8a6914e213ac31d842314e214544f5804514de00a41cc87428bcf0a0484d8a3a84870a0451d849309021944534824314e2140c67b80f8848728ac1408a3b0ca229a40c48d7914de105c27c89eb088e10f4296839907620d4c502840f12ca123c240808713a60f742f382428ca313e44f58a2b004a0a0451d840f0ca205440bd818d14ba29c4022851509d618ec7f08a6f1b0a0e5c3a1465189f227ac1408a3b081e35e4537841710f205840bc8a5d1df629c227cc2811476315c1408a3b068e124c24081df01f10d1e01b8e288503103c20a8347050242f451542819b3600bc50f8a7109de0d1c6e78a690ca206541a9806f072e0a0452e81590a2a13e436987271b7614f2140c3471b9e29a40ca83530926112c7e1811905020452328c26b14ee19440948a7483f714540fd4d9b84d629dc328812914ea373c5348347009206541a98f6900de026c200824094eb31c40f54a1f9b9e29a450f8a2b0c3209ac53b4a1f9bc60d1a29dc39700dd0d1e7278a631b9e29a41a983471c9e298c2f68dcf1b9a29a21a3ce4f14c627ac01386511b9e29a40948a7109de05c427c86d30e4e366c1cb8a05014237f46da8a1f14e607bc1a38a750a76144428a8e6514b914ee24884490a7618e42f786ab1d72102253ac5c10b8610241f98a749b3729c44f5802702e213e4369872709de393c5318dcf14d212442248d9b14ea144c29e853f0b8218e41aa86ab140a36d434d4e658302369a6cdc9eb1b36287c0508a049b37393c53185df14e227ac013817109f21b4c39386cf0daa13bc3288dcf14d204a4223843d07e63a4420483b107ae07bc1a382410302297402285151d0614fc1378d9a9ca317bc31c86ac9c9f27ac0538a049bfb103c1cb839914de0f5c83a44f98ca206f46e78a691a7613e42778a770c3229c26f1c40f082a42f24b5c2811f8519463288f3b12d51ade1cc86b68ca325ac6e7835314d11866209840f09fe194430c496b9b9e29a4207896b14ee193c30b496b94c625ac0e58a0492d7298c44c840f1bc61834304896a9bc7373c5348413082a1954538816b10d60abc129826114cd373e1328a6b01e228aa6dac0a1014e287c1a08a629a7f06f40e18d3f1689323666a8b8b039232326d4cf171fb607046514d599e2e3322684cd090396073c0e08c3e9a132d5c5b181bf17012d5e0e181cd16ad294e0e581cf14a532ce7a78d3a98ff099c8054c758bde102a638c50508f130d620790349867005400d80989863117c7274c238a2a3f821fac4b9088e0fd424d4c17833e09025ecc07901312e2660b8cb317d2099c6114b5598b23b2a5a5c493090203e231fc63f08152d2612c8cf48dc3158c10286e086830d04584c11102311b867dd86e103510b3e16882ce85170a2c6844af7a0022e3a579c4c5094616b2571cb8915c631140e08c3a95c7072c0e28c8a95c303947814adf8c0e41f21b4c39906d12ad62ef8e9085570c04155494b86463b6235bc0291dc9038611086b6806700cc070484380f2414240ec1cb1cfd150e25085428fa7006c3e9481983b636d20a1c0d3028516e62dc808285b3077416c43c380fe0f0a3cec4ab0f391ffe10e821711111fce6d384d51b9d051e14681468fd715c482f46b781221ada3eac0e917b11f4e00c8f008f9b129c55a47c9854a42920a1c0650285053e195814f00ae36a23d8c22f12960cdc23a8ee90e1117f633785fc89f712bc256838281c313ec070811a862f12ac18b416f98be073c5ae415582aa05bc6ac817502e62bda0b7c15515e631c40bb8c7e82ab05540b7815d02be2c820b7c15516120594663415582b6058c0b08b1082a705540a98e6502b6058c625415582aa42fc0b3816f18e905566198c3102ea30d20a9c15302b205523d7cb2315be096c58e479f96962d5412e8b4889eb13d47d040e381c616fa3bbc25f04d6099465a8ef519991c56068904e87c30bfc75b41039d762102041c71502060f8404187b48e2b1c5440987151fe6040c1f0884101fa209c77e884306021dda38ac3e106f2040e3c881170f22040c3d383e10c721c5435346898b520bfc34447399bfa207238ac3e10c721c5422b90651c651c5619180e50036005457043e187c21ed2341c7c50d3a1ee21f2c3e51ca110e60ba816f15c50f863d887bd0f5e1ce420384df09c6136426883e10fa6) (ReplayFast.packedGroup 6 0x12ae20784aa8c5f18bc1258e748c6b16a40488ffa828b18d40a24a05897a28126cdc12f03e12f2e58580a1179504fe09f909f0b55351e77b81f08e0b0d8c76a47039076220a217ce6110ad0fa638087030e0a1c6c701873720f20fa421784370471252610e894885bb3c6c16e4ced80c2220243ec32d10f929fe53f8b57839e2d5a1b4c4ed06d125963368cec804f009c4b244eb8ba613aa40ec0531a8d1f4e277881c8b63003c3e945af8b6216bc2d9808309cd147e26b851e93a70b9c7db49b79b3626da20fc50d083d131e28284c69373144c4e94997843a2272344cda9132e0bc44dc43f781ca19b473383f720ed1a1e04885a905fe08746e786890d0e1c0421b847720c10f9e2d483e69c7312e431a90a899330fc422c46039ec207aa278c60309e110ee31980d1064a426421d49df86be0d8464c47b187c638e217cc2f90f61153e23586110a9d25a64ef89691131262e117821d1315389677f8d4c8a4f039425e85269b6b0bfc6da4db1843a22aa293c62b1b610fe602a83f9133912ae293840f0f3a12ac0a6cd67029938563148e3d1ace3a726edcddb13ad0ace315846b081e0acc1484da985fe36a26fec62b08d60abc7e446ff8c5611ac20782af1bae1bfa6f1c40f212a3662159c297055e0aca6edcedd098526666cb859692f30b0c162829092e725e44cc82f112e525e617b89789bb30bdc83d4dcf85fe41ea344ce530d11373617f889e9b370bfc6cd4dc99a4222746dac21d14b936c64c68e6680b3116429380589b5b384c75a4da985ea25da6cdc2f512e925e617789789ab33c9422c4d3b91ae34be41d88ac9a430bfc17d889c81a7034c3c18b152115278e30689e29a2f164c7d54d118c6619b419089669a1335341294d018c660c947674cf79c660c8c22b8ea699db0c8c07282e099d70a6c4634cdf853623022ddc4d70b7531f6176891084ef33ac63e82771a0d27860488f968b7713742dd49d58a46149422c865705290f9e04883e6931b0fd422c4987931a337c4ea85a5130d277e4b4857f13bd26364c689e099bf16a42d1898a994b125424b82da8b5b128c33185ac90770bc483d4839907620e401045519c2a1cc221dc551200e389421d458d844e02a22c3c5870b191db63b68640993f140c286865899330fec0414c97a18e1df2646c6270d3531fe219843121821c0262fc46d1fd90f2e2d2821f079531760f881e7212a411a049c31501263a4a1fac055088e126c1fa901298b73a5424d415382a6055401b8dac98af21cc14d886e98572ffc6668263196921f63e482a310f92dde68b8d0104b630aa50fca1f19462ddc0e28c5e98ab31545ad81cd18fd315612c825d1eed290e1358cc0945328a4521826314b12d6e5ad8c43039e3152628cf751ee130de57186c704b2097453e4c31977a098c5cf4c018382072465e826319cd2de658c8c3696df1104221852a9597120c243808092c7330c5d181cf1a1904d678f8134927f12946184939862a249a49ac93912c624d4185893e95832b040af815d15952b06560817716dd2a0e5628b6902ca2e42536ccc31802096c65b4a13950629b40e08a1294f7323453d8b7903822eba5bccca714f7073c0e18b7892a329ec4a84c4d996a31440e68cee9273258c49c495192a23112531cd0914c5312e0e08bfd181a09745ff4c3b839e32225f8cbf117e632941318c9897e32fc45fd825b193d2fc6134825d17e130de5fc8c1997de073c5a24b59992e2e140e78cb096332c640e081c918112c665a381c316a52b861348cde954736a46ac4a99a18638c22e8c5650ba2376a531ca6314ff29fc0e88c3694ff2d640e38b7294f73f7c53d4a7d96ca07046204a7b9876070c62f4a5594aa280c53d81cd153209645514a7b94fe096453d4a559fa229f452a81cf148129f612c81d1153129de53b8a7d17fe097c65a4a7d84ca09645fe4a77988a3e545f14a7584ba290a539c1cf14f905be0b78c4494e3073c62f4a6f899a133c74081b892a7344460c826b18b525467ee8c8a929f037c16e494d874a10924a2c6690be21a6a4a1c2d71b920b7214fc29f19d91d3e6838c631286099c1328d210e9e307a4a1cd0718c6096467943038606250c4a2830712990c0e4a7830b060625424a7c94f0622254a535c4ab08d638c20b6ca6b02da05cc6254a6b998e05a462e46d981223a4a278c4f10db129a6394847a94cf19b41704a639a12313464a81c51725297619a87010e1228ee7098e2f1d1528ae10e82ff1d4906d60db8def036a03a424d4a1f96ee07240e88c3a8fab06d43ea81b6940b0fdc08a46c78d8e28146608259189d2816133825d18851b1e6668c4504c232d2179c0d705e61b1c19949eb86462b824f3c04907e626724e9c5c31d59267603c809a92cf177434d496589de05c469d428388d61162089c28308b1014602881129237246c794845d124525865928afd05762c623a1ceeb0e8505160a282948b5b16b4260414f8a4e053a4afc6090c1a2672435c0531ead1d0e6d0850d1d1d1bee20a86fa8dff390c14a46e5839e2aba0adc1fd02b51ae627985c50abe0f242c146518ca205ac0b489f48ca3279c0bb8a4e8823049420984110ad6142427341fb82be07ea2f3c1f91da517560ce815310d513ae2b28e9e868f17547c842818a2613ac0ba863b1b61090e19d8dd882b7056c13985170279))) (q (q (ReplayFast.packedGroup 6 0xc341718e611d750b8e20782e90d420c7425d835701be1c3433682e31b4a1bf483b8efd035e02fc3d884cb121d0c361bc81170636119480b872b0a821bf405d830c8637398418d43138626107218dc379022e215a189c4190cea02ec1b185790c090c3620e885e81c3242449688b301c22452064c11701910c1611085a51d11032618680c9060a268449b808f133625c44d340c9861a0324460430f895a1732064c30d01920c3c35188c310aa227432e85511c450c3e186830511910c361868925022e0c3c32e830d11561684430430f861a0c14493430d822e0c3c1868866861f0c3418280c90d46128c08b8bec861b03ec182830f061a33a2187c305019203fc187890709421a8c702430f860a128c453830f11650c361868f28860b1a7c064c1170192248c064892f09462312064c1170626230418283131346249406488608627278c232830506263b2474e830593ba03f418280df0e1a1a8418d852e93bb27744f1c37910a927761bc83df10cd0c4e1898866918b231461988648a5f1e9433684af0dfa0f8c297497194d225c24edc9dd13c6276a77dc19d0a3e3c226d7cdaf0375359e5aa8e2d17112c560748d67162a008416d824d05b9366e6cd8f1a81a7034c2fe4ee79e1622aa743ce8708aa0e443b84e878e3e0fec24b8c6499d324cc46d8e8710cd18a62368628879b33a4680430986123962153c2a7079933a683b8ce91ccd381677d892a97db21a45f688529bef030c77342e385c60c6c3368f1e9277128424f88fe88fb11f449d430d9e6a38141868df69e533ca479ac8d5124e3a1c4604df789463ca433180d71bee3812794c4a311ba229c45a4ebb86f2215a37ac4330de936fe1bc8866860b2354492886111820c1449149439d763d4249cc93910c1052e1eb81f081d303a400b89428293052c0a484d71b7d24c6434837912610c4e189892e94d314dc5344f2588fa240a5f6c86317da21523f8cfc30fe13c7e00d800f000e005c3ab4c6398c6097c67940c9924e03248204e9d87be0c4a619c30f115d16e661985b881a7425c097812d1aa63a7477780d305213c6e84b81ed03e206b40d7812d09ce1e0c0a24d4f8c56353a3abd0970ead381670288c89e2f215c42988691e26218a1cdc06107353c0e868869a9d9321a442a90d310a5251e11689469cfb0c7c84b43e581220f924a3c221128d385e2ba849a8c5318a473e43118622228270ac4430c5a3d6a4a1c1ad1285376e7128f3887cb16a41f24d4f9d920a526a3ce6111d931566c38d4696af073c5ab46e79c2e1b9a35cc1cf0d71149e06885268567112470a42ad855a0aca4eac62913a90cae1098c54829f0cac0a74d3f8ce2353a5abcd3f16ad2a0e63890ae8a3f18a428f43f7897a0fda226c4a11bb50fd622683f494fb2b04541415382a2054a0fbcf3514f9018e0fb80629e03060c7e245cf8442173a77dc8b117da24ca155c30105553b966da889e94771dd451d877c860f0c1c185889c85571c04155809f1c2611d42398fe2834f11d423981a69dbb3024670841719cd3b660928f110ee13b26207846b00b11ec625787b09abb11ec6ae847b0e561c647644ed584463e12769c32517c93b3e2c08bbc9d970ad43738a1e9ce30ad470b8a1e9cdb08844bd4d099cce342222fc4a906ca117c3068e709cd3087433c4289894e0a226a1c57d0b0224ea53cca2d14f2098c5464a099412071451f46e78dce350a6a5c8cb1cda22da49fc8cb060e22da020c36f00810fa61f48338820315f411290a1020211d46a5461f8c1a24fc47d4285837a0baa089c2850225085679e821520210da679e8e69211108e632e861f202a08e2144c4a911fd0a1e1438288805300a41b44ec5816a093a379c0870de53aee004824e9d73292c54081cb14213ade5a68bab082e2eca756cb4d04b62e62752c0f901b2046274ec5f1203d05ae0b58cd3198605e4585416982d2311c585817119a53a5618589cc82eb06f40db40af82ea02ba02dc45700b502161cc80851bd13a4e1cb840a9aa30d0468f44cd80963542098c1330262133478f4ddf88d611b46c24c11890a3b125f4cd0b1bbd2f2e287803f1b5608d46c4487d90fa314c12d8be890fb09641328c108f931f2443e88ea92ff13bc0b88fd3004d0a0e207828292b325a447f494987920d9a057cbcb1715000e05780028437252410d897e929325244ac4d0b897a4212632c6b302292cf60ce85251e11095e16a85fb04ad0b462f982d11c8504fe28b813e80a301e4028417582ea2b240518ace82eb02940538b3c82e7029c5d740018dbe00020b5c16b165205cc685416b82ee05d458f416982d22ba40bb8c6482d305ac0b48b289903144c28b8c809d170e5c1bf4e81832e0d4c1204e7f895e0f8a73ac4af0ed5013601b804d02fe01a2732c053133933c66788f6685130a2422c46bf83a63a6a1b3c02d0d7e0d9a6b5c1bd078d16660de859884eb09d474149d9872e10124c9c3f31ad501c623680708b4f15cc72445a38b4e16942d145a793b2169c4c94e539202428c47940b7816e126a6d7c5751b5d108e024842281fb240443080fd1245393e2e484e91a6537862678de09c8715cc3394989837a08fa2d1c5a3131129c60e58a709b9f133c8554da986223b8a5b1cb6304c22e7a5a4cb4918cd26fe4df857d0afe27024dfc9cf0b0226fa16ecd6705b9) (ReplayFast.packedGroup 6 0x165c11382a7810e0a9c4174227906e1a844238093093e0924424808f0106089c6a2872f0eb60ba41fe8823213a167c4ef808b0b190ba6049808f044e137c268859709c6092430987df17262ef41db83550c762e92171c0871f010afe1e488fe855b2c4c1cc8ce084930ab43da85c10d0609243d587971b6a1f02156c2bd04921eac3dc822f0f821ed439887350e5e1c2c3ad82bf0f8a189c17182ad0f4d0b8e77e8e330a721eb215fc7ab0f6a1cc43948e1307c21e5a15ec24902310ab6737879684930d6404984df003609240dbc1b70126023c00684d11b12298a153c4af133d0926049808309be13442cd83ff0b2d07b653d81ed011d09166218c4f04c62f8a107c60d0a8507be49d84c2827307bc7be808e81a70bbc12383330e021c2437b8e2f041e1302047c08f01a6224c44c82bd112d023e09c8889011e1a7c44d413981a604e419682ea81a704e4172811901a604e444c82e51112224c44b9087054a1cd438582bf0671034e122832301be19b472d88930272226425182e511121a743138eed0b3e1e5444a82e3045e2c34394872f05320a6c38d875b110a3a2468080d11cce18bc44680d301ea3be44418891111e278423b8772847f128c7004139811e226c4498899094609243c982ad0bfe0b8c3958e031c4e221c59882491126226425182ad0bfe0a9c44482e30e56380c7138887207a27ac191888505be225c313869d1dda04e43a2864f0c9608fc2ea42e38e62224a16fc4650eda421a15fc7ff11050ab644982ad1122351439a870b057e221415388891bb2220a15fc893055a22446a287350e161e4c153888904922cc43818886855b224c44c84a3054e092406c84bd095a0afc44b862708d610ac05e82df01a20c941418f2b055a356c1fa42df9112224c442869d05362c3444a42bf9132224c15f83df11090afe3c988990492224c59882bd9cc2221a153c1170493224c124837910a109261248896851b19b406f84bb05be3c62124c245086a1a7c4444245811e226a11bce1d202d08ce25687790e25023e1198851112619fc047888d14d2220a119c1171112224c44182ff0ffe297444c421189460bca107c47508e60af20d2c6010d4d066e17f83e508e611c436c84371d55055638087090e3638bc7d341439ce23b2a09dc2171cb1041e32e83b481fb0b4c21f40e18ade2a6206bcc970c79034e25e846b01ca12aa064c4311b59031e2798948818704bc096890e8127030c08b8867018e1a8c04940c78186045c43080c3018e032408b886310d2216c42985a5060a1d643af8e131c5e3ad42188f668193032408b886310d2214c2d282210cba1e4425784a305d20d5c39883e50e521cb439a872f10ba384c38b86c50eb60ee41fe8f171d6a172c42c83190dfa10c42bc839b07ba213c212823302a9031e34f80938186024c08b88648187030c06389248187032408b80c701c219fc07e89350cba034c315835711aa22ac06186a31241030e04680d71e26169411087850f121e2c37c86e91bda0af41088107048a04ec061829281fb038433f80c901a618ac063811706ae0c64351892111e222ac6b085a5011a24e43c4878b0dd237b4108813b1bee0a52070c0c701a61a7c49340d3818e024c49140c7818e034c33f80e1011e050c78380fc8287128448340fd936629a44bb40e181fe22c4534890681a7024c063892f0d3e24ca063c0d30946031c0708f07011e227c53488ce81c3388415f40c781fa1a8c063865d01fe128c39887290e5614dc70188a5115a15ec33d40c7819203f41ab86a301fe18ac06984a30286084c1198881125a038445989090e6215ec39587350e5e069438c8e030d8a1d6c47d8ea30b9e11b41c4805d0a5a196406383b08287034c0648117063203f41ab86a30b7203fc06f862b05d224b407088b312121cc425c857b0e561cd439785410d8a1d6c75185cf00ba14b40a1891f095a11ac1878c5d1bc6196405f8c9f1b56183c6cd41438c1a187c298846d0e0903f60698093022e023c49888af14d22412069c69f0126032435089290e621ca4397809f0eb6034c46c8f0b115d034e07f9077115e24142cf81428127024c4928093022e36fa049c11701a6024c31c80fc81a70de40698117085d034e0cd820f046e032408b837908ca405c395872d0e6e0c6470184a30c720ba41ab89310f22197430482a70cea213c2bc8d9b01a63c72107c1170126066c1bc8465202e1cbc3ad8639065a11f4498885b060a214a0cdc0930c72045c07e811706f210bc23290170e5e1d6c1bc80c90d42024c08b832d20ee167c792885b10a6050e1108e888127050c08b809310c105562fe8d9a812705540a18639124e197435283ff0806243445588f3070e024a0aac143022e2184064815505c61a840a1892111aa0ba44788309115505560a1811710c203240a181550c72246c17488d5122e198c0cd86c91dcd066e30384a7095e1504701831282ab0d5c18e828d05d21c3437e90771dfa0d641258249018200d401d81f11a2e149428c819b02aa21ea0a1c465202e1ca438d8e130636050c10783ff08060de431c811707cd083e1bc81171e2d050e186831b08ca405c394871b06f218e4064811705d20d5c18c86fd051a083c11b859107fe1bbc0f881ed013a06b4806814307cf24c442c885d07ce214a0a1c42702863baa18dc0c9022e)) (q (ReplayFast.packedGroup 6 0xbd412d8b5717dd0bd661d8b7485df2c640e181c904b62e1a175caa305ce096c16f42e989ba40b47ec861a857b0af41748cef04c6346a174c2bd04d2096c68242e7997a2e7c0e08c9c85c7096c5cf42df96322fe215ecc2f1826097460d42bb96b632f40e58b9e847f08fc0e88ce7039608fa155c2ab17c10a9e1538c4085572fac0e48b42854f31ac0e48b64853f28fc5298a0084ef25042bf893c84e3072c0e88ce704c232f2124c23f16c609840e68b86847f2ef40e68b94846f1b1c1958c4d14e22e9c1308b5c844b3dec65a4211986e31420fbca831bc907a663681cf16cd06de6488b7c834b31dc67086b719c9050e5178aa704c62a3a080c1f71e86313a07fc6270c560ca2005c103044a002a00cc4a308ca08e2005c7bf0f66002c07f801905da1f0c0d18e630f361e3c3dd80d1036d006607f87b30f7e048409381010862050c32e8e07003238320a1c0ff0f85040625184e50242048c09384c11f0a1cd4109870b06660a6415184290bfe3644703819d0fb903fe00587b30f7e040407f81431cc206940a98e6104220a6414d81e884230ccc11b8701086610c43788d490f35069634e87ce8287002c3c78125024e25943d140ff8cfe0bb407f81430f96069417b87e682870bbc17882490f8d03fe092812701be299a005c0ff06021f0c080869d024e04843d987bf04220de4005880681ff049c09087b30f7e084407f87c300161e8a07fc2ab1c120ccc00cc5ff053210a2005c127024a037c533832100320b9c04781010f66002c270812109a603fc2cd869d0285089607880198f7e1ecc0808225047e1e3c3d181250242398413887bb00321a743e1423f8242049c10887a2844b1ecc11f8225212e0bb4092812100321f4427284e109b6134c07f882d14d21fba11fc7b3044a429c32d909705da139427081250242136c2698e7d00321ff43f7829b1c221e343858e44844b051c3e140199476128c45e8a5d0af2084c00c4101847e1e8c00587b304ee0a7c15386a901be128c0928127028e299c17382ed011e040411284331f090a9e14f80df024a049c3f682a714ce0c844d888c2854f002c354429f80161aa4092812712ca1e3a13bc23f0f66002c40482770fa2211427284e109b6134c3f780df024a049c1e5884b14ce0c843fe829b05f109de092812712ca1aa211fc7bf047e1ecc13884a312221eda138c2ef05e20bd43e1824982a61f9211fc7b30242049c3c787bf0423084414c823f0bfe3164113c0f1085107a609181270f761e6c0689066836f18ac84c41a590161fd40a9c6330246049c19280d1052d051e33690a6820b0e741ca410380161ea204fc0f10039020e634864f0d4d007609281211bfe069200cc1e91cee023a005c00b09c2020c1a584d309ca0d3c049808f024a048409386a10d3e165c30a8951182a09747bc400b801a138400e80830696002c00c84d309ca0cf40a3834f01260484091812705ca027c2cb85e10d4606740a987db0fb20c0c14f87d6813f020c1a78093011e04940908a628107024c0478125024e0414270812109a606dc0818083013e314c0e38d8d2009040e0068125024e0b5c27284e10242007400580190246134c08183550e9e051c3fa827104ed06de09281210126069679b808e820b024c04784e509c2049409084d3024e0d0c73b85970d460cfc7ae8b548207049409382d7024633cc64d8af118f1027e0418125024e0b5c09082bb06aa1d3a041c1250242049c64d8c3d04b20d54650401f8e021c2404f8e2f2086041200dc00d024a3c4200ac2e7011d00363e087b5057a0034256867d0cb6397c12487bc801b092404181b702060ba40068817102a204440786070a8620342008226801b1e5c041836106be089c82982490206003441b82271a8a1cac2a082e9105e0874153808b015220a408185e30a620f24171400d844e0bac1748103001a23fc30384650106405c16f87290e561fe47098e03061a4244418908110050036113810305d6119415382490106069420084c10e52384c186800d1052040c153846509821cb439b872b1c0641c432080150a86201483b87fa802b200483b87f6801b040c006801f0036005441c8e990a862092186c2ff1d1906960db8249034a020a184ccf11d110bce1e480a885d709240db86ad0206092441a82e91056020c20088211052150a174c08307fe089a153c49f094620da081c249036e1ab41538249036e20cc41f81031026138c268861301060d7441382270f2e0874200881f18ea0d9467142e38492138c26886130bde339a113c2490d5a06de0db8227049220fc081809309c61344309808309be136417182a70b2e0ff42ae42e3836e089c124883f0206024c04784e309a2184c26f88270b36021c5de42279082024c047857d0b0220f41538826836f024c113801b09be13442cb8359036d089e11386a10106100415382e90126023c26f84d10b360bac124835d106a0b8c41542eb8492119c25184c10e56380c17588ff1062181c31e42eb8126023c12488291ea50ba6049808f09c60924268861309be208439c82a70b36206c0438ece844f089c41b82491092020c153882f08023c9c41142a787fe020a113c227109a20dc12488490126023c0418847054e3514397875b05d20ff441185331e2a1e5a153c4df09a2165c15342278126023c26f84d10d42) (ReplayFast.packedGroup 6 0x12bc481849d125602344318d6d04221cc417b872b11861504733860d06f2022c1798530827704ec490432d88d6378a09dc117011a218c06c813b125a0cb421388c301a20c94795856f11ae045c04988e9115a0bc41a7456f8c66024c25d866d0b12005433e8ef907ea1ab404d82830e99109e08b809311d224ac4568dd907ef431c384434f822e024c474892b094635b410884270cf10cb64818117012623a423d87350e160cb44618dd911590cb608b809311d2240c23d87350e160234431813b125a0cb41fb8d3a865b0234431813b125a0c940688f2b09223a447604117811a218c817813b125a02344318117065a0a141918921125612ec6ae8903095e0d3c4e9844b08923a9c29b8e32869f04ec4968117124224ac6ae8903095e0234431832d050a0c8c2d080d914ce15bc1a78dda8adf04ec496808d10c6045c490832d050a1684456856f131224ac6ae89030ae203641918a67095e12ec06886331cce092c35683f5050624641bc860d14fe072420f8b948ae30c8c19680d90976323c01282f70d5a230c068907713aa1ec208bc92b022e04ec496808d10c615c4191867711ad15c608b808d10c624ac09d892d097624846ae8903095e19dc46b903d0cda1ab4313859b1c663a9c2b8844b036919de49088e90cee0bc445646779aba240c11184a30cf23b54213c5ff08ba118c48c842711e9045e046811710c50de66a2860d0ced0236046892085fb0584639408d92560de447488ad003f0bf4046801f20f50de609d892d0d3e0de449446e9891e0fac7868458862b1cd43858d2e85cb105477f83f1085508466b68f848277248449584a30422024c08b88631e0e235c17288ad062a04ea108c92b11d236d445641bd837a0842364c1bd12b11b060de8db68d6706f46e7428d837a0a320fbc1bd03ed03f60de8f40818706f407e408f8186023a070c1bd01c11a0e6b8808e8297052c04740e981d2023a33ecf1f011d10ee21d808e8127024c047467b98aa023a33ac1bd13a104c60de81308cc706f46f0463b837a39d216ec2dd011d180e301808e87cb0f940474635837a266230fc1bd1b1d04d60de81348c2b06f44b44613837a29ba302c1bd1be506d60de81b48c0306f43ea44eb837a13aa2fec1bd0fe517560de8f0487970f2c04745cf837a360a2e6c1bd0e39107e0de841e898f06f426345b9837a40222dac1bd1b4516860de8e2a8b3b06f479d459b837a252a2cbc1bd1d99164e0de8e0e8b2306f46f7458f837a3cc22c6c1bd1d3d162e0de8f208b131bf404745878b9a023a2b7c1bd2031157682c808e8aa706f46b94551837a303a2a1c1bd0e9114e60de8fc68a6f06f474d4535837a3dba095c1bd025514ce0de8f328a5f06f4598452d837a35e2273c1bd1aed13960de8d6889c7162c04741e583ca023a0f0c1e1011d04b6096808e89bf06f46c441e383c6023a0efc1df011d07760ee808e83b7076c04741d983b2023a0e9c1d3011d075e0eb808e835f06bc04741d583aa023a0d8c1b1011d04ce0de8132847706f411d423d837a08f20d9c1bd0365136e2c4808e846b08d404744d98b22023a26bc1bd0b3506e60de81b883e307c404741eb83d6023a268c593011d04be097808e83cf079c04744b7837a165a255c1bd0ed506b60d6808e88fb0bdc60e44378c6a10dc36c447787b6196223ac1f91f4911c643880611199105e686863b1a4d000636a800084e33ff475b81cf1842348c20b8d2c849309c412442338cba199c4da400d801a08ca061c00d0185119e0068e86887f00347b2443b801a1d5a219c00d1db110be0068be888570034685441d801a319216ec00d05b90536006814c87cf003421d43e5801a345a159c00d05650f86006858687b7003471e43cb801a163a1e3c00d0d650ede006900c876b00343c1439b801a154a1cac00d0b690e1e0068e4c86ff003471a4361801a1b021afc00d0e410d76006877086ab00342734021801a00821a7c7a507c508fe11f8f7685a7257c29a89a481ab359c5c4813916aa0b4c22880d5204a03cc5c440d596aa359c5c48139059a34f4337845701aa023c0f8835512ce0d3a1aac0d5011e07c4049844508ae27da1a7c69b07da3fc206acd671712015c5aa800502720b340038457037a0d547768b5f08ae111406a811713ed015e02b8d6717122d5469e866f08a202cc06080df186a0d3c6f7813886ab167409c40579ace2e245aa80b31a7a19bc060845101be30d42228d55079e00340058b8916aa34f426784d71ace0d3c33784510166030406f8c3502720b3458a804b00ae07c404984451aaa0dfc1e184b70802305a14ecc57053a0a8c45b434f9ace2e245aa80b31a7a19bc060845101be30d42228d5509ba133c22583db1dee166c3b285e503ce10041e1434b86a212b47de834b01da378a1a5c3d71fb10d0e00684591a1604346af433f8a0a2342195c6270d590c6e18d8a47154e0984547431b863629d452c431b84b2099c54d43018656280a112cbf1044a0c72108cae30202084413482671a7a0c6c1808be2867b2a147398a2c86570704520422584d2098c112431d98961e7a05bc6fb016d0c6e69e825317e62fec0048267078e2f82189c64b1a810c3e1a582b0861b281c51e81cb14c90c0e5f0830183822d0a13bcd4304ed0be617c8b59036e105c60c42f98386072457b42ef85de))))) (q (q (q (ReplayFast.packedGroup 6 0xc7418681c11982096c666430d844a10e45d34301861a0c040e281bf141510e6112879f04b62e821f0c4e109ad0bae26f8092837b33dc2e6903d0cda03941918e5b1c66189c318862d20ee10e41f0903705d60e1c32f8509037910e6191832a82f305e421c45b586b20d440f345ad876640722d0d0b70125162e2c884c70b4115c66938b2b02f234322a3caa1154a170c54f452f8b220b3c03ec5910b2601f40d941339b8204cc0048dc4898f187c0038d7e88ff421c70d847c82bf057c7274477884e1bc213bc35104ed11d60058476889f0c942b840c385aa030a13ac6271c29058e0b1827482a7054c29742e38bf60b8a19dca6303d50bbe2c680cc85d7131c06641e79e6e079a16ed09705b90ace22782b283e32d7c0f842e785ce079a174cf3705cf179409c42e385aa390a170c04900350b6609681f083ef0e3c2a38ec282eb01e42c5812a810b14cc286858f0b6a42dc01b82e9067611e4175870506ee17cc0ba82d9010a2b744f281f70b890b6631c8151181211d435985c10aae0f1423f40858a660ba438290cb06ee137417082990b1e001c042858d05dd0216382837721960ba41708533010a0f141714085867616d42ab85c102ea18e41748151216e14cc16c8c25010a309a16cc33b0b6a155c2e081750e0a0ddc2f982eb0a1a11e431c8151216e14cc16c8085146a2d3c0e081f717e90b660ba870506ee17cc175850d08f214cc2d68a3703ed05d6382837709ba432c17482e10b1e001c12d82d90b1a05d417342d98a6616d485b82e906761c14865837705c2096c16c87190c5e0b8e35980a705c518be2da82e10676155c85b87052196096c16c863902a218ba38cc63902a232f465c84750d6617042ab83c5010a32ea16cc7052196163c01b82d9160d1c16856833a85b30bac286847905d2163c01b90cb06ee2c6c4f88ac70be6070457d81f785b207dc24d462f84b60f142e0862f1976021465c462f8b820f140538b9d010a2e6a2e2cad303822afa2d6cbf703822d4223fcc0715aa021460242eb85d6120c20f83d10d650bae241850d0a6642dc39082e905c20a642c882ea86770b8419d83510dcd0cee85b85330c2e3f5c80f8d5305c20a64818833b050a18bc08c42ef82ea0baa171c2e316a50ba6174858f000e16b2174c57905c214cc28682ef0a6617d485b86a285c3163c00390b70a66143417481750a6642dc2e286a30bea17cc142847f01da0b8432782b506421a9a351c3771fb2407a314c6850dba1c9c28a84ed07321adc7c9853c834b021c0d245f193de27b424d45c9950e2a2424d45c5869211fe2c7800708fe2a8c2d6d0b70a661434174817489d7283c5398aa083ef14cc85b81f708e911fe07a841f08fe17c427583510d4e0a14719811888ff31c407680f5083e17cc3598533216e11d43518fcd07b111d62d685990cc63d2c68c41f788fe12bc26386a303ed06de0e181e9036e2dec5bf8475158516b6816858c884f063c85942c98592109a133c5ad04ce096454e45ad94b609745224471844e2d521f1caa904c229221a5c34b07c6332465e825b18110f8e1f1847104b6302c2e18c0688e3331c2e18cca87c732fc2e18cba86970d2c2e285c9185233fc12d8d148697344c1a5825b184e171c616434b99fa171c681433f95c2300a13fc0d11d890916068831f052d059e0b38b1083cb087445241e38ba63b0435340fb89761a9a066c5e30126078c0f280f101f60334356864f067e08ae122822b17fa0984606422b84be290a07dc01501e2033404986ad0cae193c389827f0d5a1aa414c857901da03d41a582af0456239c07d8860845708ac42f80fb11c908ae6a283790e6a1c2c476870504560ce21a5c25107c61d9213fc0cd01261ab432b86a90976192400a86fb001603641a5827f04f6116479580f507ea356c00b800905c90d2e04980150d52036425d86fb04a217ec1ec8764867f024c0eec08d045e07720a4c27d029103363a480cd01e211ac1a541dda0d20232066c75701b2005438c86fb067e03c43a480930d52189c25d81dd03ca078c2bc800b01ea365c3b684d107b21a3c348866906fe356c1288017001203346a682e50c52051422d8ebd0ed635b423885ad12a631241328c0288e3227c2388afe8b5b0bc445885ad11551db6786903b0cb11dae47288ed1196432447347578126046238bc16d0e2e05c462243e38df60c9c1288ff10cd20f8a38cc09303ca03c435487190eca10a42f98c710976046406c83d88e9f1bec18d474981261ab23a2ce1907c90f661ec8d648e7314ac1f247218bea3a3a38ec6550d591c6621486ad0c9a0d2c68c471782ee05b2386c40f08d60c5c215470581f6218a381cad115c909de4df80fb04ed1576797855c8dfb39bc455461d876e187237cc5e10d511bc601b8c9f09bd1bbe01b858e886b318445840fb81f610d2360c46b20b90cae1958eec8d3f04bc11a81ea8cef129c6e945a1a16e0f720aac15510750c5e05f83168ae3399c3368ec10a6e299a2b7c3230d22385a2a1c4e90a2a059429e44b78a1212da298ccdd18ee080464a44279a7e06d21a7c5090d810c565ac8ce703922e5217cc2f91db90bce1ed82828423150c6af413b8a560d5208bc9bd1386272c4e6845f1375023608b809311d224ac490808d11ae0c54398408d822e22b409d8921095a246422e809311d2) (q (ReplayFast.packedGroup 6 0xb7e622877717fd0aee1c3869a8527433414942778ab63612133c02d09e60f242c2425b83be3a140e6825b04ce2b640538bfe84cf07340ef8e8504ee099c12e80a715ad099e05387ae84b707340ef8e8504ce09dc134825b014e2c72133c1cd03be3a1413387af014e3332133c1df1d0a098c65a80a7162d096615e81cd039e080613b8c2a83f3021455182ef040107360fc879e82df099c1f18a90826319b43544029869a00a409882df067a0be41a880f10602073472b816f16b6073c12d8ffe839b072c0e68ba504b20aea17cc13100520d3417c433d869a00a409882f906790d2614282c514c50cf616f8131069a03c453b83490603193c35642df826200a41a682df06020a1453180f1058a08aa180c2df026200a41a6834905f21b1a16fc0f1026200a41a682df05f3298c162835105090b7e11f824905972d6c1318fff039e2faa13bc27704d2096c6604277981a09745fe4201862a09a458c8bee82630d4409841f983f22e8412d8ba683f309a41318b96826342dc1a6808500520a1406f80f101ea10b410082c5059604c42eb8300832312ec2a94131850a0d3401480f1010a03d485b842d04020b2c06f8131039e021485b842d0b1609dc36484bd067a154a098c285069a00a4078808501ea42dc2168201058a0b0c15e84270262086415e8151032205f417c82df166e34e46438d3503f234c217cc0a715b90b7e1318cfb19fa31ec67c8b1b03f307e4314421999ce30241318cbc84030a1485b808502520bbc18a820102660b7c10c8c0104d20b04664842704fa2c4c2988303034904ce85b8c91010a0a14177831505f207241b58bef0e1e098c13486d519122a8c160842704fa323c57c81e90962173c0998c9304de42d2258c42715f242dc64884f702a206446498629216a12c417b89c8840302141778315216e0be45c98b73168e2e3c30a826304d22e1c55182c1084e09f45c68ac516d2080435b830317210bbe85b808500620bbc58c81c318622ee45de82c104d22edc55181f5084e2b3413e8b7102ba18a45dd83038322173a13ec27d02fa04ca177c085006242dc5c08b59168a098c1348b7515460b0421382ef0b9e04cc13e81b685df06440be81b6806307040e7803080530d341a8828505de037c07880f5103212dc1a78d6b010a14d485b86710ad200dc0a88303044a06447de8d970d5a175c0a180250c7207042e48a8b0be20cf4289802886070a14160832b0d510bbe2cc834d050a037c07880f505de3ef431a81bf02020b1c1ec4101820208ac628826104c60c0a31ac34d050a037c07a82ef01e20b1411586351452072c2eb4635850a037c07a82cb06033ef42a942ef8b32182c28282ef0c6a15ac180434d869a2622339c33b02720d344c485ef06750c2e45088cb061623ba258c3990a2a12c429f4219987e329c018ccb1006203c45fc4031a16e32b427b826904c6328c64e8427160608642e78133195e09bc13e803118de1c3c28a81650daa3ed210cc151032205f40c48caf18de32541cc85150c5212c410c853c838f2e140e38bbc80530e642768fd50051182e247847918e2182a0dfc025141206fc0e08a0085930b0c16282c88c63159c33943938016183c30882f307260d52317ccc304ba32da30dd06f0935168671d894e8b1338ec6c5457f9b960bf22a1c0ad0d861cbc23d40d792ae1a9c4ad80d70bfe18347f7895481af257406b895a8a5b0454684827e89f32a8c275c3590b39138636e87270dae1c441cc8de90afe150a258c73f0e22021c6f442fd90fa415a175cb0b05fa330a12fca931496097c518428f8c1a19da0f9ca8d13fa029c50d415f8316090209bc17b0481031e27c80c703121382063c40f018e3b8427c8da1031e00fc09b83d7216e100c0be850f08260a3c30d84b105d61054275858903b2095401285450d5a18e453c840f0a5a18344fe8a61157607cc022815e8a5b262c73689c489f3031c27c8da089c3031c2968093081e138477044f9818e168420780c71dc2100c28784130892186c6ea86ac851f031c2078ee109f242dc20181df0126368401f850f0826105430d86ad1bae1e940608a79132a0a3c4e744f9818e13ae01f840f1dc2124c20a80c11f0d12c620780c7007e12c2270c403048104d650886e51501031e27085c5026a00dc063858f1ad6109c208c4eb0c6218bc4ff82691435031e2e2839708261054240841109f203340ec80250b0e09540a185d7018e1512040c081004110462e28b4a826b10f422383b10b8a124c24080f9026a173c2ac855b082118c62758a3904d22af2317c579039e13ac51682691519175e4ff8a1b04c628322a2ca39157a098c54b4143957228cc1318a94826b048421e84470762140c24084930b8a03e406681d90a8a161c04981350826101c0a185490aee0e5435441438a06104c207861b082a095431781428a8b175c2a2857682871f2415b81428c5f156435645c5881e105481944e1881e10548198447087a13841d885ed0b7206340498240818f01cc06344e1892612047ce80f8826b1384201848f088e120421e83dd1ad614d401b83b10b72156c09a841186a21ab209ac5090b8a0094208856b0a9a04d2316c0250b8b28440e08a8089c3124c247848107ba03347c3803b092638a47c344d7812610e62f18598863b021c483430d84d22d32112c22517e2) (ReplayFast.packedGroup 6 0x39400684bd002a03d40aa81150d62112c2e981c70935055607a8041002a01c4072800d021a055471984430892114c34681c70bca06f20e3c59109f105562e9853709f101c6006869d00820c8c33680e50c2e1b9c3e48e670c6641dc68880d103c6005407a80f11b2a104406d404180820034038832501a23b1c37d815480e30a1434e86170dce071c1278011001201a411a81c9199a2e9c0518bd5161201c20e4c6e7123607220e3c69d0dce03c41428617123619fc21481cd03b22fc403981c70393271c4ed82d301a63db20e3c42903b22fc40ef8201010a2ddc03185db1a390106142800d0d3a185c0208ec70dce03c421481cd03be071610080a7162e2c8c1318ad88083003437d827f00823cac03881559e563404029863301ea036434e800b01b61a6c6ad801700123bfc200846f05c9036e25e868f0b66316c502407184a2093c33485f90022005c79f869a808303d437d80d9050a033425e8085064a0a2c128824f0ade133c0048041034236ac0f54041801a00a634e90b8801b1aa40068ed301e200a414280cd01b21ab431384bd010a05540e8811505da1a4434b808d0082036c204807106023bd41a540719fde077403840db87661ba42d640418d5a1aa400680291da603640e8811505da1a5c348815501e203d41428627042607540ef804104a23bd412784cf09ba3fbc0e484bd00120a1406680db209601c6046906305321dac19887091c5e01c40e2892480e31cc40e3404181e2036400580b900e206540c081c9080e10243578e4700820082038c0f1017203d406c842900e207261d985ad18be31d2038c00b080e1024357860b00e2072401041d182aa1aa400680f101ea00a414280d90d5a189c25e800b021e07a40ea81df0436101c20486af03a107a6354800d005209fc0aa80f1050a0364356800b010a07d432781dd03d208aa10dc219092a0fb434d421988aa112c7fc83fa83eb00a422a84451da603c414280cd03ea2cf40f58efb0aea0fec29441f580520a1406c800b03d304b40ec83c707821abc20341d1883a07261b7840c82ab1aa40068ed304821aa400680f101ea00a414280cd01b21ab431384bd010a0a7418781551e561114225827f0cb2072434787eb09360cec1f685bb0e850726120834b128a086c3a182de82ab0c3c14e82410d5203c407a8029050a033406c84bd010a1a5c0468547069615bc4a1833a801b0434014800d02aa1daa006c6a901b21ab431384bd001612b42358283039203c4389800d0c221a6c1bf838f0a51072634883f4801b11ac291800c82ab05544928029038f248448b88d50f9a1dfc38586fc838b22c448e88c7043e117424f829b1de20cc20aacb0901ea1aa401482850d5a0554066862707e60fc434d84910b4e434481f845b0c7e13141b18ddf0e561cd40f585410e16084c19c808d038a127c20c8269083507164698e6f1151055635480290d5a189c0428eff02aa128c6b684090e6211b439587351c061c2c19c8299053619642ff8d7b1c4e3b1c45a41558116236c48981551161070e4c8898f12ea09e44b74029805200520dbcb211f462b9a071c0d1064a3b047d480e3022906960a28354832309bc85b842704f609f40188191036e072464881e919262be40b281a4836f2da453e8b91171e2b140d2c04509c23a0a0c8c1cf036d00c685b819100622b041b58b8117762ee45668b7103ea18a20b7cb7902de08640188c3082df2de40d281c9038605ba0d2cb5904c60bd20cbcce304d230120c8cb93162614c40d2416f970e2e541318b46828307140a08c3904c60aaa0a6c9b712fa3a544d44141825230e413081c481f7065411d40f78c96185a042c351010a192c1f14085838e0d4404286550d4e386435682b7056a0f9c08c408581e202140e3825b085103be3068aee810b071c07783030b72021430281cd044a08040e782bd0bc22062077c351038e002c07786f909fa1784331867509761c7414285991b220c6c06f84af029903be1a880f701de192c27f81411dde185c81680fb095a06d2077c0f701de071c2148197049208fc165822a81ef0d440e38c39067617ac07b81c504ba064450f40f786a20c4a077c0f706a2071c07785eb032e0744325831b02de0a14354866d059107461a88d40832f17ac1a88191832e08f2077c1c703a208dc124829f0caa03dc0778351050a1a9c3368190846f195407b80ef06a2186427f8eef056e3f2c2a941d181ee03bc0e3823714aa192c27f81411dde154a0e3c35104ed071615381c7038a0744658427784ee0f8e2f486ac869b23ac4658d4711cd09de1a684bb0ca6191c1f1801504ee1a5c216439b90ea0a8c47042f991aa239c17888aa84ef09dc1f180150caa0d3408c839b1c5a0be21cdcd01030a1d5217cc2f91fde0d341f1801504ee033434e824f001209042ad850118ea12bc31f4277869a0f8c00a86fb019a1a7425d82f901e203d40768fef073609442fd849b0aea07ac13b89430ab618fa1cdc34d07c6005432a8647001612c433486910cd6356c810839b00223f02258c34d09623b0408c44b187c60d3434b80150c8e194c25844f785461daa258c4bb085b10b408c427784ee3682216c6fb04fe1164795851d1b390f8e1a6869d00510cfe19f8cc486d732a45db81c316f50d362f486a8867b1c0c5688b1d04d62b5a17cc5f51b21))) (q (q (ReplayFast.packedGroup 6 0x3d403782ed1e560fd422c86fb052e014c6d3809b0996001c6d580d680df01c43b58e1f123e242c34388a8804b003402080a901a6390415b869d0c92195c052829900de0094038c14d00e101be06884bd00163fbc05f81a50505009600680a9050a0ffc02c804101a6390415b869d0c92195c05280cd01a2036414c85c1097a036c1768f2b01e203d41fa84590df6151401285d7052e158408f80731b4e132c28884010bde01bc1bd81f302860d6c1e484f104cd016605b800d0082034c15b869d015241246d5904d1b423f6432484bd01a2195c24880590012424c14b82ed053201c405b800d0082034c15b869d015241246d58285209a36847ec8649097a034432b849100b20024849829705da0334608829901b707bc39a870b06661daa05bc00d008202a40698e41056e1a7432480a5050a033406b40a5850a07540ec80b70b4e15cc17180f1037608ac7b480a5067902de2ba828503b2075406880d9097a02dc08a827b01ea03c424d822b0bae28a40518a1d04d6289a05bc5751c9213546d3811101a212f414b80f5016d034e05482850082003415786a71da6034c2d380e281a73b4c1928633046a0334068800b03d605f4097829701a61a3c6ad837f03ee3bfa069c5db1d8102a606c8041001a021400a8e6701e2034c15786a70cda344483b844f03c614dc1a48d530151034e73380150082021415b823b1c82192432b80d3058a17f412240d381e203d400a80a90a6a06fc08082c70a4d02a6531819102dd029605280a716722d041318b3a80ef111c209813a80e324944738927122e22ac3068677043a41ca020c0410d4e0214006807701a602a403880db1aae116c0768925122e183407240ed81da1dac1998e1f0e121e8448e40ed86161a2480b87350e160ce410e88b318c222a206dc0f500821a9c042800d01a602a4038862b01a2036425e85ff0c9a1a2c07280db05da0a4479586fb1319039649288e7124e235417c80e480e3034406c84bd08d6355c2ff80f100e2045417680db124a239c49388d501cb055445540db81da23b470388ee80e318ac1418b0900aa353c0a280708153010435380d30c56034403b80d9001a12f40428015063e25e407a80f101520392069c0770082034c06d40e595c6179427c40db91ce23b4477865d025a23bc47688b70c46239c06d8015037a118c0728e3e837b239c0de8311147506f6251863d117a17fc2c08f8a81b722dc311893f1a96232c7a48787048e1bd2069c07700821a9c06d8927119206f400a88dd01a631fc5e841bd924e24cc1fb900e81b7036c49288c705f637c4705870908e63ba206dc0db032f068c46040db8cba036c3ba8e131c22372206dc63d051e17fc36081a3117d01de02086a700ee036c14d8cdf118e372446440db91da23bc32e88e701b604b63b988e481b723bc47688b70c46239c32e80e5096a1e1470180db0c79039618888b681b717fc360407780821a9c006862b00ee0bb418f80db01ca065c477800d00821a9c03b82ed063e036c31580e5050a04b40cb81d901a212f400581bd11421dac2358283070a069436c88e2837b26b433389aa834b12b41ff84011f1e0e4430e419781de37f42ff80ed124e2354455892502ab08743438679121a12a41ff890081db03b449988b311ba128c73440ed9c0e22c4343891301da0ffc08bc47b120d03be077891f122e2474082cdb5115103be077892711aa22ac49282330f9a183425387750efa37e4709872308623e6420c890d07fe100472940ef88ba041449980ef11b9041663088b11a8a03b639a870b20f5039614281d903be0334076876b05460392076c46b095a153c3018daa81b700342f780da81cb21ec43f886d1b6a220206dc077063e036c37d800d050a103c3a784790aba29dc020876b043a22cc45484351155036e03b831f00820a1406681eb0aea036425e80f509360b8c168822680ef0104353862b01a2036400684bd010a03c407a8077002a25e405480db0c5603444bc85e30675036e00685e50ce502a6862862b12f20a5420f8d57087a02a40fc817b047502a60058d970a6a14240d24077850a02a40ef8076815312f402080d90d4e18ac068829101ea1bec0548285019a003406bc5ef03d502a61718e1680ef0344795808b01ea0104353862b052a014c0788291001a021406d8da11fb2432c27b85551aae035c22d807707fe21ec43f87690151036e06881450c560a5414886fb1e56022c07a805301e2036425e8071219615546ab8d8508b601dc1ff83ef0936196c06d876b015307bc39a870b12760394344832f0ee62bcc05482bf032d039619f907b03ca22cc45488b108be228a06dc14d022e36c419f40779c4a026c849807680e30a0c7ec83f102090106006800b0d3a010420780710dce1f24319832501a236540a280d9095a3b4c06d90770d360a142d3837f019a1a7a038c0e5001a010407a80f104ea01c4076840f0d3a12f40aa856f0d3619a42d38ea120450556072800d008203d4078827500e21a740aa82ed064a090c2f7834d06661c2471781bd03863ac445741bd843a322c665820917910556072800d008203d4078827500e20a14066869d0d3619a4811844508d23cac2f7833b203e35f47b183ff1d7a38946ad81c5039903962ed800c80e3103c25e80151c66274c2e984f8808301c402083230cda) (ReplayFast.packedGroup 6 0x362c245812b007642dc1468ca501c602dc06040e3801a03cc1ee853301c22f9c3f084410d4a176c202817507f5030e01d80b30182030c0704085801a037c85b80f90b1212bc25690cb04e223fc043800d061a021206bc00d0126135c2a88f8680df00340f6806f068a433a004c09300a642dc1ab8359001201bc6b58551000e17542f182250cc61a8a004c00d000607b4004811b0c26137a029c35706b2024c02980e301ad04c600684b71032159c2b48a130c5a126a03ec48d00f904ae0068134823f00345d681cf19a5046e004858f001a258c042862f04ba073c5cc4009801a001c004803b03da258c0dc84dd04aa29b40e78eac81c7003417e80e316a904262d1892081f70ef482d40f1801a079a06ec0dd0d5d03be0068c63183d03b62ee8f7e81cf13bc0ac8dc2818b00340628f8680e30dfc353406d801a07b202fc00d009226740f64029801a07c43508028808f19b42d340058abe0012021c55f0a2e160c3a985aa805f00342f781f0800b07f409f4003801a001466a800300862f5a001c00d000a33540018d2b008e279c0174047801a00140f640138bb60232002c359001a01b40018d2b008e2f5c038805f155e2ac42ef83f31caa0d0412085bd0b76004c77f80e70d7e01e41fc899d18ce1a4c0028f0f156a10bc1cb83c5074600cc69140e7801a347c6418ca7027240f40c4871504aa25b467a406d801a000c69581510bba0902023c00d00e22ebc02f8c83000634ac02380a11656177c0af800d000634ac2ef8baf18ce04e4015806d048206640ca8d271a1a03b436786d502c63a0c68f826f04e633d41668697065101c64c4800d00061774695406d801a000c695815102b209042ec8d2680bf00340018d2b1f722cac1ac85df026e01345eb80a1175d01360068525132604e2001c00d00be3354001802f82e62caa001c00d00be07b4006805f19aa00bc5d7804d1906000c211806c809b01340174003801a2ebc02f8cd5000601b60518bd68007003402f802f01ce03bc36a86eb19aa07f468680370006167c02488431a3e0cbc1188071032601b2077c00d19aa145c68680030bce083468f884317ad039e006802f006e017c66a85391a4e144c073818f02fe343464180ef17ae03c469682810e7a1b542f3815b1a3e33d4166812a81e31bbc01740ef801a00bc0fd86dd0e4e0a042c78d2c81cf42cc017405f805e017c27581d280bf0034001802f194e03d40c4818b031a05ec5958d2719063204022820500be3eec36d86dd0d761c9c0738d2309da0e6429f90bb082e30842998d2c81cf42dc017405f801a000c3708073175d000e080800d00062f5c66a804381462eba001c00d02a2010c595800301ce3352001c00d00862cac0a88003030a320c0b08d0d06a60502001c00d00862cac0178baf00460544693857102ca320c6c08da7103a052465384cb1a3e33d416b9005023e158c039904d040e06ac3f48c2100be000c371404382a200bc01b8caa805f0034017815101ea07c2017c00d03e203bc02184eb005d010e00685170a2604ea017c00d01de319c0178d270bda06147408c831a1a010c36b86d102361f8c1328d23129a3082021c00d1a1a03bc0788c66805f003404980ef027201e40178b2b18ce2abc55884ef004e1b3c36986d50e4e03ec4bf853f0b820e5c1cc8d2318ea0f541e780430212126c0988dae8087003403c8aaf15622f64366804319063eb4741820b04de347c167832681f7024c728402f801a03bc0998359032a36ec0068c6701de3e24610802f06b203ec8468397075e349c27785131965050e1ac81418bd6090209dcd27030a320a099cd0d001a01246338b4904ca308401a80b3003604e2076c00d1a1a319c08d8e7b1a46349c3f18265075203b2078cdd11aa103be0068bd7175e03bc00681f101e217b40cc812d86b20902078c00d03e203c4080c15101e903c60068baf01de00340f880f1030603d61ac8d6e81e300346338d27175e00ac0f88c83041a1b5c36884eb1cf503be0508b2a81db109461040e7801a05740bb8c831ed6349a042c00d010a34b2072c00d0646112c224859b1d4d038e006853303ce15ac2f1858c81b7002c1aa4077889201da06bc00d16bd01f6243849301be01f2069c717036d03362518b0c816f005c2c8807d09ca039c24d40a9801a2e22052cadb15d609ac599408599b2073c5d9407199aa349c2e38d2a80df024c03785e30cc501be02980931ad600242a8800d04aa094c18c85a1098e024a029c5b5012601c404980530ad6135c2578359001a01ba038c2d50b2501be5268eb903690166336859680a70d64020c1f1001b0d44006403189723262012c60f0c220edc0d88354802b06ec2df8f44801b04640068041004a0ad4158864f002a0a1401882c10586014c2f2818901e20502029c015050a00c416182c10082009415a864f001a178c19d80f102dd00c600a828500b2010401282b102a20ad43278639010a03d4078805300de01c419d8b79084e42dc0be82ef00620c540998ac5171e2da46118b9080e3178c006406f897a0b144e9844b0bae3cac2e68545039e29e2029c59d002b00940068041056a1a7402c80150ed6014c07740598082009415a864f0d81014e1858d2112e5009602c800d008202a40698e41056e1a743248657014a0a1406680d101b20a6425e80250d82)) (q (ReplayFast.packedGroup 6 0x6202cc66d01be0f62028c0510bc602bc2e680f10a1200741a7828b04d219d41bf82b7191901460a4805102ee02bc036811f051612ec02c411f80da014405783ff1cca04da02cc0790c7501460a48177015e10e4036811f0a6e01e4134840708160a2c786862700b232340288e78823f10e4020806d0006052405785e9026e047c732840102b504de09b8003029217a40028165023d05de0bb80a70391056e00c8d8700860e6405381bc829304cc09d81cf03960704001817d0236178c40c413f8806006209ec68f0515047611782c2808704cc169815a800b178c00185db0bde170402081cd015e04dc021800502b6069408e820b056e05d208ec55f09d20114699811d027d001602280a7038a064427481fd000a34cc08ec67f0525010e05785c1026605740cc81fd09d214542af811d007e010c0fd839708023ec47f2873d0e4e057c36a87250dda04f42d582fb0461010e2af851509d207f42e083c507fe010c2c18fe50e8e1d2c35a815f0daa1d04376868103f104760cc855f0a2a13a409981fd023a06e4130814906b6010c3a3874b0d6a132436a87410dda19940fcc13d1b66406c11841cd8bc617bc00185db039a00640fc81cf8266073c09d41f98bde178c001811f073207e40538275037907e613a81b6839b000c08f84e90b820e5c13a81370a2a14f439e873f0daa1cec38881490d0a085c0fc8de9036d052609981b902761ae40cc4137826e052405381cc852718e41374273872a0fea120c5e30515058614c814904820584149827310dd0b7e646828a82b314540ac8dc685bb09a4313828a85b7191434a826e85b30bcc13742d7870e09ba16ac29f0af60992169c399036d064e0cc81b50732064a168c0d9064a3b4c760843f082a2812166c041208e03c2032c06500310b2e20a842a84ab0c9425e80b304aa1bec6ad8ff11b3e3b02164c59f08990b1e1c48018821309c426c40718afa000a02fc1090836261a02ac3ff046a155c03680551cca017c0d0405580f208d400e83ff0c9212bc04d809d04360154386874c80130024038429380120a4a162c00907350b0e00489468583002485c42bf80120caa07fc00901fd086e004821a857b002437342b780122c2215ac0091bf90ac600490cc855f002475942ab8012238a153c00911c90a8600489c0853f0024470429d801223aa14bc009116d0a5600488ee85230024439428f8012232a146c009056d0a2e00486a8850b002435542818012260213ec00912f509ee004897c84ef00244504275a16e0102138c3d7216e00242ce804084df002435340c7881e031c6c2425180123f320f1c1e30aa604e20a6c91d116224940a6893284930024744859f0655035e08880d6834f087423e404d80da03c42848594803f38dc0264019803e069c12888fb011a006434e88f6803f007c12888a305ee23cc12488f881cb07ac33680d9097603942a9401f9172007c0d388fa84d715ec001401f803e09ac42c401f91f223cc128801f114509ae47c88a311e6094476985c10e621cd43858e6f119a3c3c83b41a7834e09420a6c49f0299069e47988f91b6a228a0a6c2ff08ba08747c24019803223e208cc21d08fd01be00490810d5900a600489888033002408c88f30052006447d40298c7200a445c8325029a09a415286091cc2260c00486391d5e0874178870100de19e40ba86f7056e069c11a426980121ab20a6c6390c12053432d866d1bea26ba0a6c00920ca3b02014c009054209bc31c83df04f226bc0f682b50c1205343568f5f1aa600a2133c0d9097a3b047f58ed284cb0024476426380120adc1e6426183720f2409d4037806e01020f2c0090cda1a9a041c0090106079212fc009095e086a12ec0090231096e00488e684a3002446f424f80120a72124c4a31221091e00482b0848b134c1f04053892e03e2004c00900a5090e1e884e700d900261ac8008801b003412f4241801a0baa11fc00d0c3508f6006857e847700342c44237801a0b62119c00d05d108ae00682e6844f00347c34225801a09c210fc00d12c1051e006814680af003402b40d5801a035210dc00d1d49020e0068082841b003473e401d801a007207ec00d01f908260068682829700340a540e9801a03a2102c00d0cf90806006843a83f7003433d416b801a05aa0b4c00d02d102be00680ae83f3003437941f7801a0b720fac00d194907ce006896283e3003430041ed801a27aa0f5c00d207907a60068c6883cf003471d41e5801a0bf20f1c00d14a1077e0068ed083bb00347ac41d9801a3c620eac00d0b61054e006815283a300341b041cd801a2daa0e4c00d1421071e0068a5e838b00345d641c3801a2ab20dfc00d175106f60068baa8373003459341b7801a33420dac00d1a4906ae0068ab2834b003466b4199801a2cb20c9c00d1a5106460068bb0830b00345254139801a04e20bec00d15d105de0068a8082eb00346674173801a27ca0b7c00d155503e600680f882c7003416d4161801a32da0afc00d164905760068b2882b700346694155801a2cba0a6c00d1a1d05260068c7282830034623413b801a2b2209bc00d15e904d60068b8a82670034585411b801a2bf2071c00d159d035e0068bd2818700346614093801a2e8a042c00d163d01be0068d0680130034049800900de037c06b8357068a258c04280f30186) (ReplayFast.packedGroup 6 0x14024803500d601ec13a802a80f7002403d80051e5600d4024806b217a005c20a82ef02aa0b1c77f415582420b74215407b9e560014024803500d632ac02e80f3011603640ce82130bde002c0fe80ab0d8a1d8403d841501b23bfc1f7802280f707f4046804905c2008409c807b0af2172c134828b0046167c2488c8c823b0f0c7aa806c814f0b7c134405583ca058a023c0e7023d00ae004874d1e5e1d9a011c2690516038c346400580121d34797800b01e63cac06c84bd000a05cc011809b00560fbc24d402b8bde12f4046812d008a011c015828b0d1e0662023c18707e60662022c047051500ae0b9802b04d20a2c329851b09fa0dfa011c0050266057c0b980090e9a3cbc0798f2b01b212f404d83ef07e6126c0cc81ff004619b4337828b04820ffc02080031dc20ddc130815511fe18344c2402382e601440668daf041237ec10f400580121d3479780f31e56036425e802302ee001404d83ef093607946d7806d0bc609a2002c4bd02ee1d34797809b07e6011401886470c4a18ac3248d3d10d605ac0ad80050342058408e808c808b0144329865701c6056c02281930086029c0df81ff065e09da022c0e3007a0ab46ef814a80473cac07980090e9a0b0401180451e5e026c028800b0bde03d41f983f105160afc64690d10cd219ac326865300aa0954716817b08e101565b78355025e067a022c6270bde0a2a011c2c100a200243a68f2f1e5619543248657013603d41f98031031206040e481ab02de071c0e18185004601141058158809b09f43b1827a805308d40978040801302f4795800b017e10fc06c84bd0012015434e82fb0c4e01ec1418c3500521e741bf82e3023500a60048055097a036479582fb00f630d43358627050601e4007869d011a11ac00580f31bc6013409c8029025a04bc1bf82f90235002613480bd1e56002c05f843f01b2103c07984bd001208ac03c84ab02ca051626c802e8013002405e8f2b017e03cc0a2826e82cb01e46d781e5047d0516005843f081e036425e814500f236bc0ec8ff70bb638ca0a2c1451c620384151901f046a05944a24145888605740a2869b12ce05962e9806c828b12540a2850907ba27620a2cdab09be08d4084c5e300d9002605e8f2b001602fc21f80d9081e03cc25e8421021208ac85b8da1179604bc03684d904de0bf47458c350d1a046c004410980f236bc00d81e51bba058c7fb826e80ab002c06c840f01e63cac25e846b051605143f083010f3a04241388055054608ac03c8daf056605920a2cf2b017a002c06c80bf051611ac20784bd0c22183c32786451bba08f4219807b045630d42998dab046a01b431883cb028a077a180cf2b01e602f400580d9017e0a2c21f840f097a358c17e8301045601e46d78ea902ca192423843019ac63cac05e800b017e0a2c235843f081e12f46d090b7179604bc37f8ebf1d1621ac1808079048201b2180c00b081e0edc0b280650c92068217ec3c300f608ac7aa8bcb00d90bee005840f0c4e059217cc00b076e1704795809505c50b2e215825c81af0b2c01040a3840e222a049c0c301ae028c04942f58236078408f42ef81c609a2174d0770199095606c8ed304aa3b1a029c48300a509160908125048a04e2151cda11fae3bac6aa428f84ea0232066c28f11aa033404682a311b21a7446d8ee511b90a8e46a88db210e1cd4385828f054a41b419c40cd91b60a3c46a82e9094622d448880cd1b9a2372066c28f019a0a8c46a8003094631f417740cd851e236415280cd11a90a8e2bd88cf051e18cc46a84a312222c341768299054621c46ca825f11aa12ec3d180bb0b6e234c20780bd076e097407d8d5b1d8d0bbe46a84a30c6612ec14787a30b8215e417a840f08d612b484a8d93062e2c34261829905461cac4388e031b2a19841af81d11dbe0bba17ac57911aa0de446942ef80420ed46dc42eb8902124c07c42e991aa0ba4046829b161a128c46d42e991b60ba446c869d03462372174c8d50232227a173c69d01190b9611a808c847b103c0b24091843a02441f442198972086203ec07d0aa508ce11e80a881f712bc07d40b7882a02da115c23304550b8e1cb840885a70e5c23742c3872e0e02156c39706f900661b9801885270ff400c427588020062118c3a50031085e1d38018840f0db400c41fd874200620fdc39d003107e62ac801880cf019c00c41e18a9a00620e7c371003107361ba80188397152400c41c1875600620d4c39f003106361d7801882fb0e8c00c4169875a00620aec469003104ee1c6801882370e2c00c40e388da006203ac4bb0add018e0a887f080570574028813b0056075c0ed813302fa05a43e984ef0da61c9c6d9863904d100ae09d815d00a2046c039802b03c204cc031867f051500ae0ae817d01e2046c096813b0056158c039805102a239ec36786df00ea06a407182070682057a0c3c0030272170c0c6815c82f31704134416d888e4152073c55b0031009e01380a117ba2efc5e08bdb01ce13d2013cb6116da2ed401380e79e9a039a02bc47100ae35620a4c64b0291059e0c3896a81a7034c0bc816d02ce2bb20dec6cb0031016614584bb00b106e61568ce4834b0dfc145416588d637741db415b8186024c0538084826f014405781d30d5d014609b85ef00a10526327819e826f00a4028411f8762)))) (q (q (ReplayFast.packedGroup 6 0x29c0318009046207ec10b817d000a3cb41c181e705d603e40208139000e1274109812d051609a431c862708b20344087810d1dae00540a4819f053202c413280c7004e0292063cb0d13220bdc4d040b1811a02c412d81ef0e5e1d6c124829e8163000c586857b1201029e00481fb000a141c1eb80d304ea09740809029018e079c05882cd014e0d041fd410181b209d425c83d70a0e103c2568d9881f715941df40e1895a036407080f880ff048c256807e81a70f5c2f18406818f125c2418f2d01f102c6283834680c700241188217000a054403180b08167079c053406382020014004817d042e07ec11880c7000a002410b823113d2034c0a881fb02fa023411680b300c503de00283d70271031e0a885ef01a627a4031865101672a1c51f817113d902c607a815680c70a1c7d7403f897a0b3c7534009807e002400285e30081016e25680110b0d00fe2f78009800a0b8c74983d707aa00240a5401180360972004c00504ba036407c801b0682036407c801b02720a2c03a869702d9001600280091f3e048401f850f09f63b840088e8b018e016c7c883d300c6020409d80b081030d7c040406380c60d7c1288d9880c7097404b840680b7178c002c063024200fc28784fb00123b840088e8b02ba368406380051796074c0bd80b3080e0f04163802100b60b2a059c40700ff004421f825c8023004405e81d0800b018c004850f007e3a2c27d80c7024201b403f800f0166097400783c701b2001407c40b384ea0f0c10d825104ba02cc167801a816703ac1288dae80ff01b40048ee10a1e00fc745815d09f6031c090835f03a20edc128807f035a03340fd825d00d2043c01e40b187f6101a031cf9b0013002412f404b81b20972004c0eb00c61d3410384210096003c287803f09f6031c090825104ba0f1c0048111079e0b8c24d83910f0211642fb80b28097018c12f874d040e143c01f82c309b2368411a806d00c6004402582e101c20972025c4d91b4208d41ff8063084201b4287803f09f6031c09080eb015e013c025825104ba1164022803d077602c201ec45909360b3c34c803c80c7143c01f84fb1b4204841af81d101ee0b0c1db8063046a1364036807900d604da070c10d01c1018e01f850f09f604840e880f7058610841db80c707ae01ac07d845108aa115c03183bd0242074c1a1825c80c704841db806d035a01e412e810f00c503ee090803f0a1e13ec0e880f705860edc1eb8da101f6048401f850f09f60744036835f018e0974002c00500ea0a2a07dc1d303160374070825c81ef00fc28784fb024207441af80c7040e222c09f83cf03f6008a070c1110009035619180cc816f07b406640b38ada14841aa40b187b60b5a051c3210199027e2f7808c80f717a404640598bc6023201ec5f71c85006e00d845500b201a4066802b007a07b40fa9053051500f606c80f300d2033401e812500b2006c06880b1089612f479182571d5235d41e3803b013e178c22581e300f5027e1f680a680f7010406a8235048d01a600d810d0572018e02c801b08aa112c0798063007a115c22280690bde0364079803d00b2006c22a844b097a01ec38f8dae80f7006c225803d01e612f409e87ea80d3049425e8041007610ac2338d750bb604f2031c5e30036016401e80d901e615ac724857504320a2a01ec03d0036034406c81de807b016400d80cf01a21154225844501b2002c7628f8f078e0edc01e803b006a08ac078813900a204b4031811f1d260f4473f84d105160434334827280c7002c27e80630aca14642e880db01ee3862031c4fd04d2152c0d280a680b30154031822b01e6018c02c801b088a01a415180e1046901a601d888a80b30154022801b08ae1154225844501b212f400e80f1007610ac02c810d01e201b42848acb1b31016608480558036033c4ce801b0896036402283c3097a03cc24d8573019e115c22a844500b2018c02a8d630be601a44ec85e9023d01a601a806900d607e42f185db008214340bf852b01b5015603d801b019e00d40358445042e015203dc059015d018e022840680b301142f7840680ab3554445404580360344058844b01b212f40228127021a01541e3803b04fe14b40ef84af095605147f8828a80ab03ec12b80dc808b006c067802b008a015401e8059027e01ac05740598036015401e82e3014501560158045013e12bc00d80d108ae11542258445097a015407d80dd1de615cc2f18241011a09a417188190d1e19a425783c503e20f940e5852b00c60162026c221045e013202cc059044208bc13b4059828200cc0db405581b2011404f84af0036112c25e83c7007603c40208daf0c3e136402c4045803600ac06c84eb08ae115422584450bde04b402281d70d5e09a402a83d7008f0b8c0234055806a002c215404581b212bc00d844b097a01146088ef302c636bc09c812100760f1a022c5ef05c6006c01e80a28057043400dcf2b000a00d4655802b031e3e2402085e31e56001401a8cab0056063c024806b01b212f4078801b082a02cc02280e30c9207f422c404580f20a1432f8055205500ae03d8045005501ee7958005009200d40358cab03f2039c13440459e560014024803500d632ac00480f301b212f4091817f030603c40208079003602dc81c80b302c60794337804501c6147c1e5402b9e56) (q (ReplayFast.packedGroup 6 0x96a049c923018612b448b891b0125030e12e80858036036407c401392463e0c12d8de71155003e12e80d9010a006c07c8001010a2404007815d122e129422d84431246096c24289250472249c009869a81272494303825b118219043b7870b034e22aa042c00f02ba245c491808504b6097419280230c86249a042c9231f060bb4007815d122e097404280d5124e12cc4924085924623043108f83001e057448b84611249010e12d8a2b1155003e12e80d905a612b407c82d3095a10f412d825d097a006c210808501ca003c455821d0085003e12e84bd087a0b4c256801b010a039405f806b001e0124491825b054a097406c88ab043a030c0c78092818712f406180f10cbe03b403140e585ca014429790b101c90216491825b054a21ec29d828d00c2021206bc0010946128415040c580021cc408b40a5813e06da02fc3c90269010e03d8042808f013400982ba805b031405b80f705d2017c016804700520292025c02f009601b204cc0d70131040634b802a819b039c09d811e801b170400640b38b8202ca01fc03f0199016e02d80cc81ff1704749408d8b82101a014c029011903f62e082cc81ef098c066406f80de033200fc5c1003d03b615c8dae81d308ec06640e58456023206fc5c1065903762e0859881a7051c06640c7857203fa062c20d0199023e04780cc818303a406640bb840a0332058c201019902a615c8ec4814f07dc06640a58b5e0232050c5c11d2d02760f580cc8113170481d407f855e033203ed053011901de2e0904480eb17043b2407383ba0332031ce670199017e0a980cc80af38cc0664055849a0332026c66d0199012e26d808c808f174c04640458aae023201ec2b9037500ce06f80cc805b092c066402b8b820a2a011c31f0199006625d8fe8800f091c127808500c233b4148887f034621ba000c25f004600640058045027e097412880eb0036043c15b800102d207f414586950b8a1162000c13f00021a441454001800e04fc1e2826905161a5c0718695064a0c8c716802b088e06a41ec814f00da04b40a88001005a06440e285631372144c59f820316e100b65c08b7f13722e0a000c007078a000401680a1178a2f1c4dc8bc2805b2c0c58089b9160900060038005078a00040da802d1372000a016cb3501422f7a000c073005a0d9c04484f309da1af464280011a6d00ae0718007000a047c22c80570a06072c2bb40238032001c12f800b008a0a4c09f84af000a04e407883d104ba0944075801b021e008c12082c10d2e1a44071812d0216011a011c13907a204fc0fe818d006a00ac2488022805703c400383d90892104c78082410d2e1ce200cc02b000e097c02284af000a0974075801b00323f9c2ba8323008a00f200cc13f011a001c26884e303b6075c12082690d2e01d400c8a4f14ae171c51f402b84ba04a4015800704be011409f83c5097a036400d804b027203c409681510066090400380050d2e1a4455b83d88097001c12f801b056e036405d800b008a12bc02581d704821a5c026404b800e097c00d80d9097a011409f84af000a3f9c779848f1b5e0c8c145402b84ba00ac2cf800704be02ec0058045052604fc2578005078a12f406c8055021e0adc02681d7025a3f9c7798151091e0eec2ba803306460c7c02f83b7017e0574718804b027618dc215404d825204fc0468007000a0f1402084d109c60904134807519ee0c940718447081e006403b811f0ea2059c0a88475006617fc0268a84805704a400380450526097c078802b01ba04fc096813909c613442cf800b000a018c03e82ef05e901f608d81e10306019c032852b00423dcc14540638272002c022813f04ba12f400384d109c60d5420980d907b219a4145402b813a0d0401540578396192c3a24045895e001c002804505c60ee41ee825d01b2089c00d811104821a4434b83b2808b17bc003800509b203147f3848907760074020803b095e3bcc12e83c700da15d400d8323008a0444057404b876e0e4c535404589b2010401d801d0a7601ac014804f05b21d32003c4eb00a212bc003825104ba03941388241095e3044095807d00d900f609f828a800f090c06684af007a003c00381d500d6085c12e83dd00d20444108403d895e06cc07e806d0096178c098402f835e0332013c41501820baa00cc4130396036a004c4cd00d5001600480a7000a009c096804080130014004817d042e07ec11880a7005e073c00c8207095a103c0208139046a101c01e819f00fe015c022826880af12e424b849901be1fac1fd404581f21d746b18474807b00240178207000a029c0208235080e12e409c8125042e07ec0e784ad081e00f412e80d901c203e43ae801b021e0bca01ec02f0012081c20384b9081e07ec10b817d0cbe044c12e80e117c900be12e8015802a009e0538005005d005606c84bd014e002411881fb042e05f4002808d002a101c1ea83cf029603dc11380450222043c01e80ed004e015c2e18a15144202844fa4057942e27e40508a22804f27ec51280a114310056004829303f605f40028015099e134c28581cd04d2003425e82b101a21164868848105a20a2a006c4bd004e003402b864900c6116202bc0570151003620a87a501820032031c0d9111603e2013c4bd09020a2c313842b08b2005c445825303d1005604680d9097a) (ReplayFast.packedGroup 6 0x195c32a800b01020a6401f800100ee01f419c82c700ba097438386c30156022c769824700ce06540c7800d099e01d2036c25b001209440138083095a01b2041c009002a192401382a708ba432412e805704ee167c00b806480db00e40408fef01d601b400140818c9e002203ec00100f900d6282803480ff062c07a407d80ee001416381bc80d3036403480f8800f0404003407b84d6001a006c00d000d01e605980068003000407f800680ef001c000808c80eb001c00080fc80e3000416a8006803f007c003406f80020b12036c0070002037a035c00108710196184800680c30c14003405f80020a2202ccf93000d0156488800680a7001c00080a080a300040448006809f2c34003404b800e000403b4049800201d400340479d12001a022cf47000d00fe1178006807b169400340398af6001a01ac0011b7a001a018c001120100b600088fe8057000445d40298b96001a013c001053d009600089088043000448340178442001a00ac02b000d004e00088a4801f000400380dd00e100260bc8007800e005433f826e800f0024003853b002d001e000809f0012003c01080171f1a1cd43628007120e21fc1148061015a021c002805900f62c3c1e481b8800f005c00480150cfe001c00780171f1a1cd43858021013e002400a825d004a009c088801318c221e2013c063107621b2012c22900c204ca010c025051e0aac0108276804b0004004800f053e099408180150cfe097425e8051041e001c15380d10c5600144ec840f095a11ac1418fcf0fc200c471c839107d602fc05e80250101005e0048015001e0a3c00b802704ee017c0624027802a003c01082ab1b6a244a010c001002a003c0cd85a9053e041c1324017852221b40cd88768013008404f800900b200da004c021002e0a3c004805300d6013c024807c80130004010800900b201047cd8017051e14cc3f0802680130b9401e800104ba036400b828f004212f400280090052120c0078463127613043948e13002a19fc03580cf009e012479583fb05da167c3cc814d005900a607c8035004f1d340354009881e12b423587e1007219140044021802e0a3c12e8051005a0b9401080e1015d008600780150cfe024200bc01700a2000412e8021019e0344065845708aa005c4ec804500ce011c087801b04663b6c0494021800209744ec801701c6005400784bd00a20194033821703fa009c0108029003602f4176807f044601bc52e831c8053191404f8fd90c56016432481f3044a0a9c14d88be80430004312862b00a2091400a867f0042094c01480830b1e35ac0c5818f04b100a612e801b1e5e0b6c3f0402788b20a0c0134017800227640718045000a00a400b8447082a103c17590bd023d00a6172801d000a038c0228015001e097406c845501a2047c03383c7021e006c06080f9093a0c1c1368175132e0a5a00bc001002e0b944ec8085007e00a403c805900d900a612e82e5003a038c25e805900da00a40d883db08b207f4057403f85ca0074010803d80b208da00bc00104ba276404282e501c612f400b803d0096026c0578f2b03fa031c22c403d80020b9400b811d04ba276400e808501c612f404e812f07b6116408d80db00b201b400b809b007a00fc02a80f301710276172809380b20102048c14d18c20412042c0e300ca0014066407f85da0054007825d04ca0a9c22e90c91c7e008c311829680df0004028805d0446150c52e8906808f038c85b8477023d00b6000800f08c6005433f825d01ae0a7c13284c10e521cac709820f054e00b42ff8fef056a006c14b82ed1dc500b67018265001e035c00a825d1c4e09dc6d482970046004a00ac001002a0a54132800f053e128412e82e7053a119430484c10e561cb470187371c4e409c0168296802b00540238001001e241c458847b0e6a1c2c41d404780020054007825d008e018c045807f05ce01bc17489070592244a03fc0151265011e00a8001001e241c45888c719d611ec10e82f71c950056000807f008e220400789091aba0b94459821d0029011e173825d01b2003c0428d5d08f61cd43858091009a035404e80931dae00bc06982bd0cbe0ce4109821d00f6011c436812f0339024e016825c81231cd4385872b1c06003c251883b1cb9021600082e7114a00040078905210e1cd4385825d1076046402688bb1d8201bc2cf82a5012223f203fc00100fe242417380010452003c4829087055239aa03fc00f08f6017e39a870b0e6500560028059014a017c001400f801e00541738926802b249412d81970002003c492890104b60b9c493865d002a243445582ff086d0056000808500fe245c00782e7124e240412d88ab043a0bfc1478365002a027c66d401580022404007825d05ce249c12d88ab05fe249432e821500fe0052042c00100fe245c007892505ce249c32e890105da22ac21b890d08be0a3a03fc001001e249412e82e7124e197448084a904b6004c176802306d222ac10e86790bfe010e00287e0802712b4042400f80fe004c007892304ba24940498043124d024e000832504ce006c334902280ff000412e801301a2003c491890104b6245c492807f1fea424449387750efa18cc1928ed30e361c8c0458adf051e243483f89d7070a167c781407f80fe004e492825d0126030c06a8013124d030e49188c104f2))) (q (q (ReplayFast.packedGroup 4 0x38c00c400f9162003612e80130006002400a8039007e0034022877b0efe1d6c3858029066a167c1768c8d090a01a2006c0d9004a01240258009002a189c007805701aa029c02984fd00220a64006800101c500460098003007e167c0238deb0ec1000e009826504b611ec001872b1c060112005c01300d600aa001c25b0042002c00180a30021000e00180210016012469e80b704b9002e00180210012189c01180130942002c25f872f0eb6000c01080090c4e15e401a8fef04ba015c2cf8029002e0a04107827c8017000c01680510012038c0108627006a1964005801308f61cbc3ad800300a2002407180210c4e00d432c806b01a615e414080170052167c01382e9048d00b600180210012189c011c565004500860108294805713ac02c402780260004026847b0e6a1b14073808500fa0174033825d0156035405b808b06ba02d4058402580f6004a011c05704b9000e03880028043004c132827704b600f400b806100ca03243ac401f800a047a009c021004e004c01884a3009e0a6c01540138062004c013800f04ba008c019801b01f201cc01781e70176016c02f802d01d2018c005804f18c201bc012808f1a02007c1744013804e00c4251805505e2004a006c6590c4e0052005c00b00120204007804280170024036800f002a) (ReplayFast.packedGroup 3 0x5b40878018800b0974163801b0022097400d81e701b2005c16381151a9a1114067801f000a02c401b806701e9001612e80d9022a03440548017058e097406c8115088a007c00d80050006003c012802719ba2e340098cda804f01fc07740138792004a001c03f0005003600689a0804b0bc4001402385ee000a010c337000500760068990802f005c001801d007e04d200ec25d03820b1c00b8021012e0254012801d00460102012c01d09fa01d4011c0090c8e004401d80988043000c0098017004608c401f82c7179a0f240108bce804706340458017015d008607d8050802f0024073814280230bac08680150012)) (q (ReplayFast.packedGroup 1 0x189c02980e30cb2006c03c829901f200442cf849d1da600a43af87611c5e1c2c2618021003a008c0064005800a001e12e82c7002a002400380e30222) (ReplayFast.packedGroup 0 0x201dc005825d01b2000c00b82c7000a15e41208009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23763 : (runProg 6 (evenMask 217) (s23763,get4 s23763 0) p23763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h64 h70 h76 h78 h80 h87 h90 h104 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23763 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4520,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1159,(R Z6042 u70 70),Z1159,Z1159⟩,⟨(R u104 Z2081 104),(R Z7229 u30 30),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2947⟩,⟨⟨(R Z244 u70 70),(R (R Z4951 u12 12) u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1391,(R Z6458 u30 30),Z1391,Z1391⟩,⟨(R u109 Z2314 109),(R Z7534 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3226⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5031 u12 12) u76 76) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,Z6813,Z1582,Z1582⟩,⟨(R u113 Z2551 113),Z7725,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩,⟨⟨Z1020,(R (R Z5549 u87 87) u126 126),Z1020,Z1020⟩,⟨Z1781,(R Z6967 u70 70),Z1781,Z1781⟩,Z2754,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4612,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1211 8),Z6150,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2196,(R Z7261 u30 30),Z2196,Z2196⟩,(R u43 Z3009 43)⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4969 u12 12) u76 76) u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1420,Z6554,Z1420,Z1420⟩,⟨(R u45 Z2331 45),(R Z7588 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z6843,Z1611,Z1611⟩,⟨(R u113 Z2612 113),(R Z7774 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨Z1040,(R (R Z5700 u112 112) u126 126),Z1040,Z1040⟩,⟨(R u104 Z1870 104),(R Z6990 u70 70),(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2793,(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4704 u112 112) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1252 u72 72) u87 87),Z6304,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2228 107),Z7421,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4997 u12 12) u76 76) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1493,(R Z6717 u70 70),Z1493,Z1493⟩,⟨(R (R Z2458 u16 16) u64 64),Z7641,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3378⟩,⟨⟨Z960,(R Z5308 u126 126),Z960,Z960⟩,⟨(R u80 Z1659 80),(R Z6899 u70 70),(R u80 Z1659 80),(R u80 Z1659 80)⟩,Z2653,Z3795⟩,⟨⟨Z1098,(R Z5766 u126 126),Z1098,Z1098⟩,⟨(R u109 Z1931 109),Z7087,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2840,(R (R (R Z4116 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1316 26),Z6394,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2245 43),Z7451,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z5013 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z6779,Z1518,Z1518⟩,⟨(R u113 Z2517 113),Z7669,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩,⟨⟨Z997,Z5394,Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6938 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2688 49),Z3832⟩,⟨⟨Z1134,Z5859,Z1134,Z1134⟩,⟨(R Z2017 u40 40),Z7189,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u128 Z2877 128),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4546 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,(R Z6054 u70 70),Z1164,Z1164⟩,⟨(R (R u104 (R Z2100 u72 72) 104) u112 112),Z7234,(R (R u104 (R Z2100 u72 72) 104) u112 112),(R (R u104 (R Z2100 u72 72) 104) u112 112)⟩,(R u26 Z2959 26)⟩,⟨⟨(R Z272 u14 14),(R (R Z4956 u12 12) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1395,Z6476,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z7567,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 Z752 80),(R (R Z5035 u12 12) u76 76),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1586,Z6819,Z1586,Z1586⟩,⟨(R u113 Z2555 113),(R Z7734 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨Z1026,(R (R Z5567 u87 87) u112 112),Z1026,Z1026⟩,⟨(R u107 Z1815 107),(R Z6972 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2764,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4636,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1218 8),Z6174,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2203,Z7284,Z2203,Z2203⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R Z4973 u12 12) u76 76) u87 87),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1431,Z6564,Z1431,Z1431⟩,⟨(R u45 Z2337 45),Z7608,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩,⟨⟨Z883,(R (R Z5051 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1620 u87 87),(R Z6851 u30 30),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2617 113),(R Z7788 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩,⟨⟨Z1065,(R Z5712 u112 112),Z1065,Z1065⟩,⟨Z1879,(R (R Z7001 u30 30) u70 70),Z1879,Z1879⟩,Z2807,(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4724 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1292,Z6312,Z1292,Z1292⟩,⟨(R u107 Z2233 107),Z7426,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u43 Z531 43),(R (R Z5001 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1500,(R (R Z6722 u30 30) u70 70),Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z7648,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R Z983 u87 87),(R Z5336 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1663 80),(R Z6906 u70 70),(R u80 Z1663 80),(R u80 Z1663 80)⟩,Z2662,Z3811⟩,⟨⟨Z1105,(R Z5777 u126 126),Z1105,Z1105⟩,⟨Z1962,Z7108,Z1962,Z1962⟩,Z2853,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4936 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1323 26),Z6410,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2270 107),(R Z7459 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z5017 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1559 78),(R Z6784 u30 30),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2523 49),Z7685,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩,⟨⟨Z1001,Z5495,Z1001,Z1001⟩,⟨Z1755,(R Z6947 u70 70),Z1755,Z1755⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨Z1143,Z5972,Z1143,Z1143⟩,⟨Z2022,(R Z7193 u30 30),Z2022,Z2022⟩,(R u128 (R u104 Z2883 104) 128),(R Z4379 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1173,(R (R Z6066 u30 30) u70 70),Z1173,Z1173⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7239 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2986⟩,⟨⟨(R u8 Z310 8),(R (R Z4960 u12 12) u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1409,Z6496,Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z7571,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u80 Z758 80),(R (R Z5039 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1590,Z6824,Z1590,Z1590⟩,⟨Z2575,Z7746,Z2575,Z2575⟩,Z3633⟩,⟨⟨Z1030,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1030,Z1030⟩,⟨(R u107 Z1828 107),(R Z6977 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2776,(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1223,(R Z6198 u30 30),Z1223,Z1223⟩,⟨(R u43 Z2213 43),Z7399,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z6588 u30 30),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7628,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3322⟩,⟨⟨(R Z930 u90 90),(R (R Z5055 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6860,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2639,Z7813,Z2639,Z2639⟩,Z3762⟩,⟨⟨Z1078,Z5728,Z1078,Z1078⟩,⟨Z1887,(R (R Z7006 u30 30) u70 70),Z1887,Z1887⟩,Z2818,(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4922 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1302 u90 90),Z6332,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2237 107),Z7434,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3093⟩,⟨⟨(R u107 Z557 107),(R (R Z5005 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1507,Z6749,Z1507,Z1507⟩,⟨(R u113 Z2509 113),(R Z7653 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨Z989,Z5362,Z989,Z989⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z6912 u70 70),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,Z2667,Z3818⟩,⟨⟨Z1114,(R Z5786 u126 126),Z1114,Z1114⟩,⟨(R u104 Z1972 104),Z7116,(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2867,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4941 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1361,Z6430,Z1361,Z1361⟩,⟨(R u45 Z2299 45),Z7502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5023 u12 12) u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1574,Z6794,Z1574,Z1574⟩,⟨(R u49 Z2527 49),Z7695,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3572⟩,⟨⟨Z1005,(R (R Z5530 u87 87) u126 126),Z1005,Z1005⟩,⟨Z1771,(R Z6955 u70 70),Z1771,Z1771⟩,(R u113 Z2720 113),Z3866⟩,⟨⟨(R Z1147 u70 70),Z5988,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u104 Z2029 104),Z7216,(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u113 Z2921 113),(R (R Z4416 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4588,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,(R Z6090 u70 70),Z1205,Z1205⟩,⟨Z2176,Z7249,Z2176,Z2176⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4964 u12 12) u76 76) u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1413,Z6520,Z1413,Z1413⟩,⟨(R u109 Z2327 109),Z7578,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3250⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R Z5043 u12 12) u76 76),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨Z1599,(R Z6830 u30 30),Z1599,Z1599⟩,⟨(R u113 Z2602 113),Z7763,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨Z1034,Z5662,Z1034,Z1034⟩,⟨Z1853,(R (R Z6983 u30 30) u70 70),Z1853,Z1853⟩,(R Z2784 u126 126),(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1245,Z6218,Z1245,Z1245⟩,⟨(R u43 Z2223 43),Z7412,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3052⟩,⟨⟨Z455,(R (R Z4993 u12 12) u76 76),Z455,Z455⟩,⟨Z1466,Z6646,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7636,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3351⟩,⟨⟨(R Z934 u90 90),(R Z5263 u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6884 u70 70),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2648,Z7844,Z2648,Z2648⟩,Z3769⟩,⟨⟨Z1093,(R Z5752 u126 126),Z1093,Z1093⟩,⟨(R u109 Z1918 109),(R Z7018 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2835 u87 87),(R (R Z4108 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4928 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1309 26),Z6342,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2241 107),(R Z7444 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3102⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5009 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,Z6754,Z1514,Z1514⟩,⟨(R u113 Z2513 113),(R Z7658 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨Z993,Z5378,Z993,Z993⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z6934 u70 70),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,Z2673,Z3826⟩,⟨⟨Z1126,(R Z5846 u112 112),Z1126,Z1126⟩,⟨(R u104 Z1983 104),(R Z7143 u30 30),(R u104 Z1983 104),(R u104 Z1983 104)⟩,Z2873,Z4270⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4946 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z6450,Z1383,Z1383⟩,⟨(R u45 Z2310 45),(R Z7513 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1578,Z6806,Z1578,Z1578⟩,⟨(R u49 Z2531 49),Z7708,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩,⟨⟨Z1009,(R Z5541 u87 87),Z1009,Z1009⟩,⟨Z1775,(R (R Z6962 u30 30) u70 70),Z1775,Z1775⟩,Z2734,Z3875⟩,⟨⟨Z1153,Z6014,Z1153,Z1153⟩,⟨Z2041,Z7223,Z2041,Z2041⟩,(R u113 Z2934 113),Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R Z6044 u70 70),Z1160,Z1160⟩,⟨(R u104 Z2087 104),Z7230,(R u104 Z2087 104),(R u104 Z2087 104)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u8 Z251 8),(R (R (R Z4952 u12 12) u76 76) u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1392,(R Z6460 u30 30),Z1392,Z1392⟩,⟨(R u109 Z2315 109),(R Z7535 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5032 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1583,Z6814,Z1583,Z1583⟩,⟨(R u113 Z2552 113),Z7727,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩,⟨⟨Z1021,(R (R Z5554 u87 87) u112 112),Z1021,Z1021⟩,⟨Z1782,(R Z6968 u70 70),Z1782,Z1782⟩,Z2757,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4616 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1215 8),Z6154,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2197,(R Z7263 u30 30),Z2197,Z2197⟩,(R u43 Z3018 43)⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4970 u12 12) u76 76) u87 87),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1424 26),Z6556,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2332 45),Z7593,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3308 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5048 u12 12) u76 76) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,Z6846,Z1614,Z1614⟩,⟨(R u113 Z2613 113),(R Z7778 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3713⟩,⟨⟨Z1041,(R Z5701 u112 112),Z1041,Z1041⟩,⟨(R u104 Z1874 104),(R (R Z6992 u30 30) u70 70),(R u104 Z1874 104),(R u104 Z1874 104)⟩,Z2795,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4708 u112 112),Z88,Z88⟩,⟨(R Z1253 u72 72),Z6306,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2229 107),Z7423,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z512,(R (R Z4998 u12 12) u76 76),Z512,Z512⟩,⟨Z1494,(R Z6718 u70 70),Z1494,Z1494⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7643 u30 30),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3395⟩,⟨⟨Z970,(R Z5328 u87 87),Z970,Z970⟩,⟨(R u128 Z1660 128),(R Z6902 u70 70),(R u128 Z1660 128),(R u128 Z1660 128)⟩,Z2654,Z3799⟩,⟨⟨Z1099,(R Z5774 u112 112),Z1099,Z1099⟩,⟨Z1939,Z7102,Z1939,Z1939⟩,Z2841,(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4933 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1317 26),Z6402,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2247 43),(R Z7453 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z5014 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1547,Z6781,Z1547,Z1547⟩,⟨(R u113 Z2518 113),Z7671,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨Z998,Z5460,Z998,Z998⟩,⟨Z1731,(R Z6942 u70 70),Z1731,Z1731⟩,(R u49 Z2694 49),Z3854⟩,⟨⟨Z1136,(R (R Z5866 u112 112) u126 126),Z1136,Z1136⟩,⟨(R Z2018 u40 40),Z7190,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u128 (R u104 Z2880 104) 128),(R Z4364 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1166,(R Z6056 u70 70),Z1166,Z1166⟩,⟨(R (R u104 (R Z2101 u72 72) 104) u112 112),Z7235,(R (R u104 (R Z2101 u72 72) 104) u112 112),(R (R u104 (R Z2101 u72 72) 104) u112 112)⟩,(R u26 Z2962 26)⟩,⟨⟨Z300,(R (R Z4957 u12 12) u76 76),Z300,Z300⟩,⟨Z1397,Z6482,Z1397,Z1397⟩,⟨(R u109 Z2320 109),Z7568,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨(R u80 Z753 80),(R (R Z5036 u12 12) u76 76),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1587,(R Z6820 u30 30),Z1587,Z1587⟩,⟨(R u113 Z2556 113),(R Z7736 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z1027,(R Z5573 u87 87),Z1027,Z1027⟩,⟨(R u107 Z1818 107),(R (R Z6973 u30 30) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2770,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4640,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1219,Z6182,Z1219,Z1219⟩,⟨Z2204,Z7285,Z2204,Z2204⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R (R Z4974 u12 12) u76 76) u87 87) u112 112),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1444,(R Z6570 u30 30),Z1444,Z1444⟩,⟨(R u109 Z2360 109),Z7610,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨Z906,(R (R (R Z5052 u12 12) u76 76) u126 126),Z906,Z906⟩,⟨(R Z1624 u87 87),(R Z6852 u30 30),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2626,(R Z7791 u30 30),Z2626,Z2626⟩,Z3759⟩,⟨⟨Z1068,(R Z5715 u126 126),Z1068,Z1068⟩,⟨(R u104 Z1880 104),(R (R Z7002 u30 30) u70 70),(R u104 Z1880 104),(R u104 Z1880 104)⟩,Z2809,(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4730 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1293,(R Z6314 u30 30),Z1293,Z1293⟩,⟨(R u107 Z2234 107),Z7429,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u107 Z551 107),(R (R Z5002 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1501,(R Z6726 u70 70),Z1501,Z1501⟩,⟨(R u113 Z2506 113),Z7649,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R Z984 u87 87),(R (R Z5338 u87 87) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u128 Z1664 128),(R Z6907 u70 70),(R u128 Z1664 128),(R u128 Z1664 128)⟩,Z2663,Z3813⟩,⟨⟨Z1107,(R (R Z5781 u112 112) u126 126),Z1107,Z1107⟩,⟨(R Z1964 u40 40),(R Z7109 u30 30),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R (R Z2864 u40 40) u64 64),Z4210⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4937 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1327 26),(R Z6414 u30 30),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2271 107),Z7484,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5018 u12 12) u76 76),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6785,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u49 Z2524 49),(R Z7688 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩,⟨⟨Z1002,Z5496,Z1002,Z1002⟩,⟨Z1756,(R (R Z6950 u30 30) u70 70),Z1756,Z1756⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨(R Z1144 u70 70),Z5978,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u104 Z2023 104),Z7198,(R u104 Z2023 104),(R u104 Z2023 104)⟩,(R u128 Z2884 128),(R Z4384 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4572 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R (R Z6068 u30 30) u70 70),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7244,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2993 u126 126)⟩,⟨⟨Z320,(R (R (R Z4961 u12 12) u76 76) u112 112),Z320,Z320⟩,⟨Z1410,(R Z6498 u30 30),Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z7573,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z767,(R (R (R Z5040 u12 12) u76 76) u126 126),Z767,Z767⟩,⟨Z1591,Z6825,Z1591,Z1591⟩,⟨(R u49 Z2576 49),Z7759,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨Z1031,(R (R Z5580 u87 87) u112 112),Z1031,Z1031⟩,⟨(R u107 Z1830 107),(R Z6978 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2779,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4676 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1238,Z6206,Z1238,Z1238⟩,⟨(R u43 Z2214 43),Z7401,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4978 u12 12) u76 76) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1461 u90 90),(R Z6590 u30 30),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7630,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3325⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5056 u12 12) u76 76) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6861,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2645,Z7815,Z2645,Z2645⟩,Z3763⟩,⟨⟨(R Z1089 u87 87),(R Z5730 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1890,(R (R Z7007 u30 30) u70 70),Z1890,Z1890⟩,Z2821,(R (R (R Z4102 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4923 u12 12) u76 76) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1304 u90 90),Z6334,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2238 107),(R Z7435 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5006 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,Z6751,Z1509,Z1509⟩,⟨(R u113 Z2510 113),(R Z7655 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨Z990,Z5372,Z990,Z990⟩,⟨(R u80 Z1668 80),(R Z6913 u70 70),(R u80 Z1668 80),(R u80 Z1668 80)⟩,Z2669,Z3820⟩,⟨⟨Z1122,Z5790,Z1122,Z1122⟩,⟨Z1975,(R Z7128 u30 30),Z1975,Z1975⟩,(R u128 Z2868 128),(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4942 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1362,Z6434,Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z7503 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1575,Z6796,Z1575,Z1575⟩,⟨(R u49 Z2528 49),(R Z7697 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3574⟩,⟨⟨Z1006,(R Z5531 u87 87),Z1006,Z1006⟩,⟨Z1772,(R Z6959 u70 70),Z1772,Z1772⟩,(R u113 Z2725 113),Z3868⟩,⟨⟨Z1149,(R Z5994 u30 30),Z1149,Z1149⟩,⟨(R u104 Z2032 104),Z7217,(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u113 Z2924 113),(R Z4420 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4592,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1207 8),(R Z6094 u70 70),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2177,Z7253,Z2177,Z2177⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4965 u12 12) u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1414 26),Z6526,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2328 109),(R Z7579 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5044 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1602,Z6835,Z1602,Z1602⟩,⟨(R u113 Z2603 113),Z7764,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩,⟨⟨Z1036,(R Z5685 u126 126),Z1036,Z1036⟩,⟨(R Z1862 u40 40),(R Z6985 u70 70),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z2785 u126 126),(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z6298,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2224 43),Z7413,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3067⟩,⟨⟨Z459,(R (R Z4994 u12 12) u76 76),Z459,Z459⟩,⟨Z1477,Z6682,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7638,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3357⟩,⟨⟨Z936,Z5288,Z936,Z936⟩,⟨(R u80 Z1654 80),(R Z6890 u70 70),(R u80 Z1654 80),(R u80 Z1654 80)⟩,Z2650,Z3773⟩,⟨⟨(R Z1094 u87 87),(R Z5756 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1924 109),(R Z7027 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2836 u87 87),(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z4929 u12 12) u76 76),Z139,Z139⟩,⟨(R u26 Z1310 26),Z6344,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2242,Z7445,Z2242,Z2242⟩,Z3105⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,Z6756,Z1515,Z1515⟩,⟨(R u113 Z2514 113),Z7660,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨Z994,(R Z5380 u126 126),Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6935 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2674,Z3829⟩,⟨⟨Z1128,(R Z5854 u112 112),Z1128,Z1128⟩,⟨Z1986,Z7147,Z1986,Z1986⟩,(R u128 (R u104 Z2874 104) 128),Z4302⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4947 u12 12) u76 76) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,Z6452,Z1387,Z1387⟩,⟨(R u45 Z2311 45),Z7518,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z724,(R (R Z5028 u12 12) u76 76),Z724,Z724⟩,⟨Z1579,Z6807,Z1579,Z1579⟩,⟨(R u49 Z2532 49),Z7714,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3593⟩,⟨⟨Z1016,(R Z5545 u87 87),Z1016,Z1016⟩,⟨Z1778,(R Z6963 u70 70),Z1778,Z1778⟩,Z2748,Z3877⟩,⟨⟨Z1154,Z6018,Z1154,Z1154⟩,⟨Z2048,Z7225,Z2048,Z2048⟩,(R u113 Z2937 113),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4532,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,(R Z6050 u70 70),Z1161,Z1161⟩,⟨(R (R u104 (R Z2097 u72 72) 104) u112 112),Z7231,(R (R u104 (R Z2097 u72 72) 104) u112 112),(R (R u104 (R Z2097 u72 72) 104) u112 112)⟩,Z2957⟩,⟨⟨(R u8 Z260 8),(R (R Z4954 u12 12) u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1393,Z6466,Z1393,Z1393⟩,⟨(R u109 Z2316 109),Z7557,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z5033 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,Z6815,Z1584,Z1584⟩,⟨(R u113 Z2553 113),Z7728,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩,⟨⟨Z1022,(R (R Z5564 u87 87) u126 126),Z1022,Z1022⟩,⟨Z1784,(R Z6969 u70 70),Z1784,Z1784⟩,Z2759,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1216,Z6158,Z1216,Z1216⟩,⟨Z2201,Z7274,Z2201,Z2201⟩,(R u107 Z3028 107)⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4971 u12 12) u76 76) u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1426 26),Z6558,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2334 45),Z7595,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R (R Z3311 u112 112) u126 126) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R Z6848 u30 30),Z1617,Z1617⟩,⟨(R u113 Z2614 113),(R Z7779 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨Z1042,(R Z5705 u126 126),Z1042,Z1042⟩,⟨(R u104 Z1875 104),(R Z6997 u70 70),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2796,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4714 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z6308,Z1254,Z1254⟩,⟨(R u107 Z2230 107),Z7424,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u43 Z525 43),(R (R Z4999 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1497,(R Z6719 u70 70),Z1497,Z1497⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7644,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3399⟩,⟨⟨Z971,(R Z5329 u87 87),Z971,Z971⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z6904 u70 70),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,Z2660,Z3800⟩,⟨⟨Z1101,Z5775,Z1101,Z1101⟩,⟨Z1943,Z7103,Z1943,Z1943⟩,Z2844,(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,(R (R Z4934 u12 12) u76 76),Z177,Z177⟩,⟨(R u26 Z1321 26),Z6404,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2248 43),(R Z7456 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u109 Z660 109),(R (R Z5015 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1548 78),Z6782,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2519 113),Z7678,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3525⟩,⟨⟨Z999,Z5475,Z999,Z999⟩,⟨Z1742,(R Z6944 u70 70),Z1742,Z1742⟩,(R u113 Z2708 113),Z3858⟩,⟨⟨Z1139,Z5964,Z1139,Z1139⟩,⟨(R Z2020 u40 40),Z7191,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u128 Z2881 128),(R Z4374 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4556,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R Z6058 u70 70),Z1167,Z1167⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7236,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u26 Z2965 26)⟩,⟨⟨(R u8 Z308 8),(R (R Z4958 u12 12) u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1407,Z6486,Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z7569 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3238 128)⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1588,Z6821,Z1588,Z1588⟩,⟨(R u113 Z2557 113),(R Z7737 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z1028,(R Z5576 u87 87),Z1028,Z1028⟩,⟨(R u107 Z1819 107),(R Z6974 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2772,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4642 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1220 8),Z6186,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2206,Z7287,Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R Z4975 u12 12) u76 76) u87 87),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1446,(R Z6582 u30 30),Z1446,Z1446⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7614,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 (R (R Z3316 u112 112) u126 126) 128)⟩,⟨⟨Z921,(R (R Z5053 u12 12) u76 76),Z921,Z921⟩,⟨Z1625,(R Z6853 u30 30),Z1625,Z1625⟩,⟨Z2628,(R Z7792 u30 30),Z2628,Z2628⟩,Z3760⟩,⟨⟨Z1076,Z5716,Z1076,Z1076⟩,⟨(R u104 Z1881 104),(R (R Z7004 u30 30) u70 70),(R u104 Z1881 104),(R u104 Z1881 104)⟩,Z2813,(R (R Z4092 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4732 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1299,(R Z6316 u30 30),Z1299,Z1299⟩,⟨(R u107 Z2235 107),Z7430,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u107 Z554 107),(R (R Z5003 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1503,(R Z6727 u70 70),Z1503,Z1503⟩,⟨(R u113 Z2507 113),Z7650,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R Z985 u87 87),(R Z5339 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u80 Z1665 80),(R (R Z6908 u30 30) u70 70),(R u80 Z1665 80),(R u80 Z1665 80)⟩,Z2664,Z3816⟩,⟨⟨Z1108,(R Z5782 u112 112),Z1108,Z1108⟩,⟨(R Z1967 u40 40),Z7111,(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R (R Z2865 u40 40) u64 64),Z4224⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4938 u12 12) u76 76) u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z6416 u30 30),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2276 107),Z7489,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1572,Z6788,Z1572,Z1572⟩,⟨(R u49 Z2525 49),Z7689,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3551⟩,⟨⟨Z1003,(R Z5521 u87 87),Z1003,Z1003⟩,⟨Z1768,(R Z6951 u70 70),Z1768,Z1768⟩,(R u113 Z2718 113),Z3863⟩,⟨⟨(R Z1145 u70 70),Z5982,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u104 Z2025 104),Z7200,(R u104 Z2025 104),(R u104 Z2025 104)⟩,(R u104 Z2885 104),(R Z4406 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4580,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,(R Z6082 u70 70),Z1203,Z1203⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7246,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨Z341,(R (R Z4962 u12 12) u76 76),Z341,Z341⟩,⟨Z1411,Z6506,Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z7574,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z776,(R (R Z5041 u12 12) u76 76),Z776,Z776⟩,⟨Z1592,Z6826,Z1592,Z1592⟩,⟨(R u49 Z2579 49),Z7760,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩,⟨⟨Z1032,(R (R Z5582 u87 87) u126 126),Z1032,Z1032⟩,⟨Z1833,(R Z6980 u70 70),Z1833,Z1833⟩,(R Z2781 u126 126),(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1240,Z6208,Z1240,Z1240⟩,⟨(R u43 Z2221 43),Z7406,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z446 65),(R (R Z4991 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z6594 u30 30),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7633,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3328⟩,⟨⟨Z932,(R (R Z5230 u87 87) u112 112),Z932,Z932⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6864,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2646,Z7828,Z2646,Z2646⟩,Z3764⟩,⟨⟨(R Z1090 u87 87),(R (R Z5745 u112 112) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u45 Z1892 45),(R Z7011 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2827,(R (R (R Z4104 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4925 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1305 u90 90),Z6336,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2239 107),Z7440,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5007 u12 12) u76 76) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1510,Z6752,Z1510,Z1510⟩,⟨(R u113 Z2511 113),(R Z7656 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨Z991,Z5376,Z991,Z991⟩,⟨(R u128 Z1669 128),(R Z6915 u70 70),(R u128 Z1669 128),(R u128 Z1669 128)⟩,Z2671,Z3821⟩,⟨⟨Z1123,Z5839,Z1123,Z1123⟩,⟨(R u104 Z1980 104),Z7135,(R u104 Z1980 104),(R u104 Z1980 104)⟩,(R u104 Z2869 104),Z4252⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4944 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,Z6438,Z1365,Z1365⟩,⟨(R u45 Z2301 45),Z7507,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5025 u12 12) u76 76),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1576,(R Z6797 u30 30),Z1576,Z1576⟩,⟨(R u49 Z2529 49),(R Z7701 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩,⟨⟨Z1007,(R (R Z5537 u87 87) u112 112),Z1007,Z1007⟩,⟨Z1773,(R Z6960 u70 70),Z1773,Z1773⟩,(R u113 Z2726 113),Z3873⟩,⟨⟨Z1150,Z6010,Z1150,Z1150⟩,⟨Z2035,Z7220,Z2035,Z2035⟩,(R u113 Z2928 113),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4600,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1209 8),Z6102,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2178,Z7255,Z2178,Z2178⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z4967 u12 12) u76 76) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1415 26),Z6528,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2329,Z7584,Z2329,Z2329⟩,(R u128 Z3295 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z6837,Z1605,Z1605⟩,⟨(R u113 Z2604 113),Z7766,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩,⟨⟨Z1037,Z5695,Z1037,Z1037⟩,⟨(R u104 Z1864 104),(R Z6987 u70 70),(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R Z2786 u126 126),(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4696 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1249 u87 87),Z6300,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2226 107),(R Z7414 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z492 78),(R (R Z4995 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1489 u30 30),Z6694,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7639,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3372⟩,⟨⟨Z958,(R Z5290 u126 126),Z958,Z958⟩,⟨(R u128 Z1655 128),(R (R Z6892 u30 30) u70 70),(R u128 Z1655 128),(R u128 Z1655 128)⟩,Z2651,Z3793⟩,⟨⟨Z1095,(R Z5763 u112 112),Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R Z7032 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2837 u87 87),(R (R Z4112 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4930 u12 12) u76 76),Z141,Z141⟩,⟨(R u26 Z1311 26),Z6350,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2243 43),Z7448,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5011 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,Z6760,Z1516,Z1516⟩,⟨(R u113 Z2515 113),Z7663,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z995,Z5381,Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6936 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2675,Z3830⟩,⟨⟨Z1130,(R (R Z5855 u112 112) u126 126),Z1130,Z1130⟩,⟨(R Z1994 u70 70),Z7148,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u128 Z2875 128),Z4310⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4949 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,Z6454,Z1388,Z1388⟩,⟨(R u45 Z2312 45),(R Z7522 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z741,(R (R Z5029 u12 12) u76 76),Z741,Z741⟩,⟨Z1580,(R Z6809 u30 30),Z1580,Z1580⟩,⟨(R u113 Z2549 113),Z7723,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3609⟩,⟨⟨Z1017,(R (R Z5546 u87 87) u112 112),Z1017,Z1017⟩,⟨Z1779,(R Z6964 u70 70),Z1779,Z1779⟩,Z2749,Z3878⟩,⟨⟨Z1155,Z6022,Z1155,Z1155⟩,⟨(R u104 Z2076 104),Z7227,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2942,(R Z4506 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4542,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1163,(R Z6052 u70 70),Z1163,Z1163⟩,⟨(R (R u104 (R Z2099 u72 72) 104) u112 112),Z7233,(R (R u104 (R Z2099 u72 72) 104) u112 112),(R (R u104 (R Z2099 u72 72) 104) u112 112)⟩,Z2958⟩,⟨⟨(R u8 Z263 8),(R (R Z4955 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1394,Z6474,Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z7562,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z750,(R (R (R Z5034 u12 12) u76 76) u126 126),Z750,Z750⟩,⟨Z1585,Z6818,Z1585,Z1585⟩,⟨(R u113 Z2554 113),(R Z7733 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩,⟨⟨Z1023,(R Z5566 u87 87),Z1023,Z1023⟩,⟨(R u43 Z1789 43),(R Z6971 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2763,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4632 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1217 8),Z6162,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2202,Z7283,Z2202,Z2202⟩,(R u107 Z3031 107)⟩,⟨⟨(R u8 Z365 8),(R (R (R Z4972 u12 12) u76 76) u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1428 26),Z6562,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2335 45),(R Z7601 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R (R Z3313 u112 112) u126 126) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),(R Z6849 u30 30),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2616 113),(R Z7787 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩,⟨⟨Z1044,(R Z5707 u126 126),Z1044,Z1044⟩,⟨(R u104 Z1876 104),(R Z6999 u70 70),(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2797,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4716 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1255 26),Z6310,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2232 107),(R Z7425 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1499,(R Z6720 u70 70),Z1499,Z1499⟩,⟨(R u49 Z2490 49),Z7647,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨Z982,(R Z5330 u87 87),Z982,Z982⟩,⟨Z1662,(R Z6905 u70 70),Z1662,Z1662⟩,Z2661,Z3810⟩,⟨⟨Z1102,Z5776,Z1102,Z1102⟩,⟨Z1949,Z7104,Z1949,Z1949⟩,Z2847,(R Z4198 u87 87)⟩⟩,⟨⟨⟨Z183,(R (R (R Z4935 u12 12) u76 76) u126 126),Z183,Z183⟩,⟨(R u26 Z1322 26),Z6406,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2250 43),(R Z7457 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1553 78),Z6783,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2521 113),Z7683,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3536⟩,⟨⟨Z1000,Z5485,Z1000,Z1000⟩,⟨Z1754,(R Z6946 u70 70),Z1754,Z1754⟩,(R u113 Z2712 113),Z3859⟩,⟨⟨(R Z1142 u70 70),Z5970,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z2021 u40 40),Z7192,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u104 Z2882 104),(R Z4378 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1171,(R Z6062 u70 70),Z1171,Z1171⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7238,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2975⟩,⟨⟨(R u8 Z309 8),(R (R Z4959 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1408,Z6494,Z1408,Z1408⟩,⟨(R u109 Z2322 109),Z7570,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z5038 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1589,Z6822,Z1589,Z1589⟩,⟨(R u113 Z2558 113),(R Z7739 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨Z1029,(R (R Z5578 u87 87) u112 112),Z1029,Z1029⟩,⟨(R u107 Z1827 107),(R Z6975 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2773,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4644 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1221 8),Z6194,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2212 43),Z7288,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1448,(R Z6586 u30 30),Z1448,Z1448⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7623,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3321⟩,⟨⟨Z922,(R (R (R Z5054 u12 12) u76 76) u126 126),Z922,Z922⟩,⟨Z1630,(R Z6854 u30 30),Z1630,Z1630⟩,⟨Z2633,(R Z7794 u30 30),Z2633,Z2633⟩,Z3761⟩,⟨⟨Z1077,(R Z5720 u112 112),Z1077,Z1077⟩,⟨(R u104 Z1882 104),(R (R Z7005 u30 30) u70 70),(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2815,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4921 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1301 u90 90),Z6330,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2236 107),Z7432,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5004 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,(R Z6739 u30 30),Z1506,Z1506⟩,⟨(R u113 Z2508 113),(R Z7652 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R Z988 u87 87),Z5352,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 Z1666 128),(R Z6910 u70 70),(R u128 Z1666 128),(R u128 Z1666 128)⟩,Z2665,Z3817⟩,⟨⟨Z1111,(R Z5784 u126 126),Z1111,Z1111⟩,⟨(R u104 Z1970 104),Z7114,(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R (R Z2866 u40 40) u64 64),Z4242⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4940 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1360,Z6422,Z1360,Z1360⟩,⟨(R (R Z2294 u76 76) u112 112),Z7497,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 Z703 78),(R (R Z5020 u12 12) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1573,Z6791,Z1573,Z1573⟩,⟨(R u49 Z2526 49),Z7693,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3570⟩,⟨⟨Z1004,(R (R Z5527 u87 87) u112 112),Z1004,Z1004⟩,⟨Z1770,(R Z6954 u70 70),Z1770,Z1770⟩,(R u113 Z2719 113),Z3864⟩,⟨⟨(R Z1146 u70 70),Z5984,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u104 Z2026 104),Z7215,(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u128 (R u104 Z2886 104) 128),(R (R Z4414 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4584 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1204 8),(R Z6086 u70 70),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2175,(R Z7248 u30 30),Z2175,Z2175⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨Z344,(R (R Z4963 u12 12) u76 76),Z344,Z344⟩,⟨Z1412,Z6518,Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z7576,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1594,Z6829,Z1594,Z1594⟩,⟨(R u49 Z2588 49),Z7761,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩,⟨⟨Z1033,(R (R Z5586 u87 87) u126 126),Z1033,Z1033⟩,⟨Z1837,(R Z6982 u70 70),Z1837,Z1837⟩,(R Z2782 u126 126),(R (R (R Z4068 u12 12) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4688 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,Z6216,Z1242,Z1242⟩,⟨(R u43 Z2222 43),Z7411,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3047⟩,⟨⟨(R u65 Z449 65),(R (R Z4992 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1465 u76 76) u90 90),Z6642,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7634 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3337⟩,⟨⟨(R Z933 u90 90),(R Z5256 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6879,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2647,Z7843,Z2647,Z2647⟩,Z3765⟩,⟨⟨(R Z1091 u87 87),(R Z5746 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1904 45),(R Z7012 u70 70),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2830,(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4926 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1306,Z6338,Z1306,Z1306⟩,⟨(R u107 Z2240 107),Z7442,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z5008 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1513,Z6753,Z1513,Z1513⟩,⟨(R u113 Z2512 113),(R Z7657 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨Z992,(R Z5377 u112 112),Z992,Z992⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z6933 u70 70),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,Z2672,Z3825⟩,⟨⟨Z1125,Z5842,Z1125,Z1125⟩,⟨(R u104 Z1981 104),(R Z7141 u30 30),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R u104 Z2872 104),Z4266⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4945 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1371,Z6442,Z1371,Z1371⟩,⟨(R u45 Z2309 45),Z7508,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u78 Z716 78),(R (R Z5026 u12 12) u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1577,Z6801,Z1577,Z1577⟩,⟨(R u49 Z2530 49),(R Z7703 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩,⟨⟨Z1008,(R (R Z5540 u87 87) u126 126),Z1008,Z1008⟩,⟨Z1774,(R Z6961 u70 70),Z1774,Z1774⟩,Z2731,Z3874⟩,⟨⟨Z1152,Z6012,Z1152,Z1152⟩,⟨Z2038,Z7222,Z2038,Z2038⟩,(R u113 Z2930 113),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4604 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1210,Z6118,Z1210,Z1210⟩,⟨Z2195,(R Z7257 u30 30),Z2195,Z2195⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z4968 u12 12) u76 76) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1417 26),Z6550,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2330 45),Z7586,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5046 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,(R Z6839 u30 30),Z1610,Z1610⟩,⟨(R u113 Z2605 113),(R Z7772 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3686⟩,⟨⟨Z1039,(R Z5696 u126 126),Z1039,Z1039⟩,⟨(R u104 Z1869 104),(R Z6988 u70 70),(R u104 Z1869 104),(R u104 Z1869 104)⟩,Z2787,(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4700 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6302,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2227 107),Z7419,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z503 78),(R (R Z4996 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1490 u30 30),(R Z6714 u70 70),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7640,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3375⟩,⟨⟨Z959,(R Z5306 u112 112),Z959,Z959⟩,⟨(R u128 Z1658 128),(R Z6897 u70 70),(R u128 Z1658 128),(R u128 Z1658 128)⟩,Z2652,Z3794⟩,⟨⟨Z1096,Z5764,Z1096,Z1096⟩,⟨(R u109 Z1930 109),Z7074,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2838 u87 87),(R (R (R Z4114 u12 12) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z4931 u12 12) u76 76),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u26 Z1315 26),(R Z6366 u30 30),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2244 43),Z7449,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5012 u12 12) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,Z6762,Z1517,Z1517⟩,⟨(R u113 Z2516 113),Z7665,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨Z996,Z5391,Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6937 u30 30) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2682 49),Z3831⟩,⟨⟨Z1132,(R Z5858 u126 126),Z1132,Z1132⟩,⟨Z1996,Z7153,Z1996,Z1996⟩,(R u104 Z2876 104),Z4340⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,Z6456,Z1389,Z1389⟩,⟨(R u109 Z2313 109),Z7526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨(R Z746 u16 16),(R (R Z5030 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1581,Z6810,Z1581,Z1581⟩,⟨(R u113 Z2550 113),Z7724,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨Z1018,(R Z5547 u87 87),Z1018,Z1018⟩,⟨Z1780,(R Z6966 u70 70),Z1780,Z1780⟩,Z2750,Z3879⟩,⟨⟨Z1157,(R Z6034 u70 70),Z1157,Z1157⟩,⟨(R u104 Z2078 104),Z7228,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2946,(R Z4508 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23763 ok23763)
