import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s42192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783935) (lf 1044936275599491120) (lf 57349)) (node (lf 119307280490633) (lf 123156846370912) (lf 119307280490633) (lf 119307280490633)) (node (lf 1432213955031851066) (lf 9371756724247253647390) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 14564270233) (lf 14966980688) (lf 14564270233) (lf 14564270233))) (node (node (lf 40133852274697) (lf 3227941) (lf 9003056057440805912656) (lf 40133852274697)) (node (lf 1368227) (lf 6862873421732043227152) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 104462731952136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3440975) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936279962468488) (lf 918817891967795224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121509793800333) (lf 7822338327135587500096) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108407095464) (lf 855761998687109134) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3422724115) (lf 927831143100301328) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 1144001175226662940) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 14161281072) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 13959954512) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 3326211) (lf 1062963868517138480) (lf 1335435)) (node (lf 3959676955) (lf 12886237248) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 7822284265248361283614) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827019) (lf 1099005867393450088) (lf 1827019) (lf 1827019))) (node (node (lf 110510650499205) (lf 3178801) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412490009117514285188) (lf 7526983229984559317008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 9371846808334429126708) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 666609713886167052) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431691) (lf 3408225) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739125901) (lf 9371702677753190219800) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 1004384089891045384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 9932505108) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 89620801110044) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 12885426204) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 950357388916310052) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 6789149506826970382372) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 130854232637496) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 113260972589096) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241755165) (lf 78074452492296) (lf 6241755165) (lf 6241755165))) (node (node (lf 2885787659) (lf 3244351) (lf 2885787659) (lf 2885787659)) (node (lf 22542605918217) (lf 102264245534736) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 112163608428616) (lf 7181295691) (lf 7181295691)) (node (lf 16443547845) (lf 8560036924712169029644) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040386703) (lf 113259898847256) (lf 16040386703) (lf 16040386703)) (node (lf 5436465229) (lf 1071979315988381704) (lf 5436465229) (lf 5436465229)) (node (lf 8523735119) (lf 90170691289124) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087250813060) (lf 139651063988252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288703145) (lf 1144019866924613660) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038938879508502) (lf 14161362986) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693417238545760312) (lf 127554355527716) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 129755526299716) (lf 9597689991)) (node (lf 123705863954585) (lf 1008911880586788928) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 7822347321140702724136) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 7231862342004387381256) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 7527136375461634375738) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992845) (lf 3383707) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289920812058490978322) (lf 8265042148516679974936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510223377) (lf 1004417075643023374) (lf 6510223377) (lf 6510223377)) (node (lf 7449747505) (lf 101165807632432) (lf 7449747505) (lf 7449747505))) (node (node (lf 10330428896601853558792) (lf 11274838056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104749883086422042) (lf 6862945487022662680606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777753) (lf 130856849883184) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 127554489745446) (lf 2056437) (lf 2056437))))) (node (node (node (node (lf 155659) (lf 2089185) (lf 12751192112) (lf 155659)) (node (lf 119309428072601) (lf 12080021539) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575583) (lf 112160789856286) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 15839518828) (lf 761883) (lf 761883))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10773132748219717271556) (lf 756683904920027152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99135164195684672269221896) (lf 116560312827956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 129751499767816) (lf 1876163) (lf 1876163))) (node (node (lf 918828891447050372) (lf 3375445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1342130966965346338) (lf 6198817661073102192664) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8117504253868195217548) (lf 9371873836529263165504) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 114358739402766) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 810731499300347928) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 900812289282998300) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1826976) (lf 1990867) (lf 1990867)) (node (lf 7852679253) (lf 16375873652) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 101167015591986) (lf 7158066364012550996100)) (node (lf 12550627475) (lf 13423108168) (lf 12550627475) (lf 12550627475)) (node (lf 12953575585) (lf 9371846796239801221150) (lf 12953575585) (lf 12953575585)) (node (lf 2056403) (lf 720652915320127496) (lf 2056403) (lf 2056403))) (node (node (lf 92919001391241) (lf 3162419) (lf 92919001391241) (lf 92919001391241)) (node (lf 1324080283297005574) (lf 6862945479326081286160) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107668971721) (lf 109963645616186) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 10738565132) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671497359) (lf 3514795) (lf 10671497359) (lf 10671497359)) (node (lf 1062944631225090188) (lf 954857689203769368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 1004396184519131144) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726061) (lf 97866467393556) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980840614172431630340) (lf 107214463729692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 14227767324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1004407181514620964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040503) (lf 7674611236765148987428) (lf 1040503) (lf 1040503)))) (node (node (node (lf 10000375941) (lf 3440913) (lf 8707800052675719594040) (lf 10000375941)) (node (lf 88521357615247) (lf 17046986878) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 7379535391378320605224) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 747685508200841224) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885902347) (lf 3408193) (lf 2885902347) (lf 2885902347)) (node (lf 57727649128487) (lf 113259361976336) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 139651399532616) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 882782497342357516) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 130853293572238) (lf 7379535382582227583000) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523123217) (lf 1004393985764278284) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 936838893184614436) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910023) (lf 13087522846) (lf 1677910023) (lf 1677910023)) (node (lf 105565532881064) (lf 1144024264971190300) (lf 105565532881064) (lf 105565532881064)) (node (lf 2023641) (lf 1044957720505810986) (lf 2023641) (lf 2023641)) (node (lf 8523833403) (lf 7674728330355460833316) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 134154378182736) (lf 10134610055)) (node (lf 123705863905425) (lf 918844288233209928) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302181895) (lf 12081004596) (lf 5302181895) (lf 5302181895)) (node (lf 1585320401457348688) (lf 6789149491433807593480) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3539273) (lf 42333143965709) (lf 42333143965709)) (node (lf 92919941079177) (lf 9371846788543219826704) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 7527172404258653405242) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860261) (lf 10738581518) (lf 860261) (lf 860261))) (node (node (lf 114909770817679) (lf 3506559) (lf 114909770817679) (lf 114909770817679)) (node (lf 133603213598867) (lf 9371873814539030609944) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573321) (lf 950349691261059092) (lf 123709085573321) (lf 123709085573321)) (node (lf 7047094321) (lf 127554087092272) (lf 7047094321) (lf 7047094321))) (node (node (lf 10330573028832560988168) (lf 900827139132686376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001260109995) (lf 8264898036627138740254) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 14161477688) (lf 5973385241) (lf 5973385241)) (node (lf 1941725) (lf 11408900138) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 1204357) (lf 17047486656) (lf 15838576688) (lf 1204357)) (node (lf 7969822190145161576596) (lf 900827139937992756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200551866527) (lf 139648580960286) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 16376389748) (lf 614427) (lf 614427))) (node (node (lf 84122371432583) (lf 3309863) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517413531813) (lf 927820693310242832) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 7527109350565335220276) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547))) (node (node (lf 43431850270727) (lf 3539285) (lf 43431850270727) (lf 43431850270727)) (node (lf 15772000427) (lf 7084261376612771282968) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 8265060189303468556360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 8560226076996030562318) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1144006672784883740) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 116012436684880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 1044949473497514064) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 8707908135768241799218) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 13690830915) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 11544100904) (lf 614467) (lf 614467)) (node (lf 2056347) (lf 76974940848136) (lf 2056347) (lf 2056347))) (node (node (lf 6198790635083801870468) (lf 3309875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766215) (lf 9371702673355143708688) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769540) (lf 123157785346106) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 1071944681640542220) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3260771) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819194023) (lf 7379508360984463310872) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 14161084424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 129752305074196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190661) (lf 1597468) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 900822184887795740) (lf 4362543157) (lf 4362543157)) (node (lf 729111) (lf 122606686961702) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 1044925280483147812) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221666949) (lf 3391763) (lf 8781713129760258621496) (lf 13221666949)) (node (lf 105014166282383) (lf 900827140340645946) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111478853765) (lf 7527136365566029725736) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 855771899257929736) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061861) (lf 7084387473004291375120) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 139651667968076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 1071933684510490636) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477609) (lf 9371783742546483036184) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 1071979316256817164) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 91270202916902) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 918821190502735902) (lf 10671562903) (lf 10671562903)) (node (lf 864792845361676440) (lf 1144026463994478620) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728663) (lf 1728560) (lf 1728663) (lf 1728663)) (node (lf 2056435) (lf 828753594659766310) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 134156257230956) (lf 13356032135)) (node (lf 1008911880453079184) (lf 1008919579315667022) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 13691617356) (lf 15503843527) (lf 15503843527)) (node (lf 15101206689) (lf 9127198728) (lf 15101206689) (lf 15101206689))) (node (node (lf 9887797112474236461066) (lf 3375437) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 128104447402121) (lf 8265069165716397735952) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 9371864826031473524794) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 6125057700878335901710) (lf 7047028777) (lf 7047028777))) (node (node (lf 114909770817673) (lf 878300893047848976) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061900174174208146) (lf 810734797835190300) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724066449) (lf 14161182740) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657385142991847472) (lf 936846589766008882) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462613) (lf 1008898686447255592) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004372998013082) (lf 918828892587393054) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 729161) (lf 1044957721445335096) (lf 729161) (lf 729161)) (node (lf 14093884496544902529118) (lf 129753781469226) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1044939574134423600) (lf 1204359)) (node (lf 1269787) (lf 12483584058) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 7600896314765679738910) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810643) (lf 1062972121565462608) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 3244331) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229469349) (lf 86871082516496) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 7600923348458071916596) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925283) (lf 78074720927756) (lf 1925283) (lf 1925283))) (node (node (lf 9961376916589078724614) (lf 3391835) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15772115115) (lf 8264852997332330070040) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 8265069198701746569292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 10738630676) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190509587) (lf 878304192119652376) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 837768490630152220) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 129757338665068) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 1071984265401319528) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 107764488110136) (lf 4630618117)) (node (lf 1279072873654419468) (lf 14228414548) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1613893) (lf 102265856147496) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 720654014831771656) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399558) (lf 3277113) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1035920284480454790) (lf 7379508356586416799760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769480) (lf 113262583201856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706439) (lf 3285391) (lf 13892706439) (lf 13892706439)) (node (lf 16040583339) (lf 102264782405656) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 1044957718224109576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735147) (lf 8781695095570539806740) (lf 8523735147) (lf 8523735147))) (node (node (lf 810731505810817156) (lf 116561319460892) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543145) (lf 918839882200645660) (lf 4362543145) (lf 4362543145)) (node (lf 778263) (lf 14966636582) (lf 778263) (lf 778263)) (node (lf 1693418338862825560) (lf 101166076067876) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 130854635290686) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 900825483422728227) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 7600959370658021179432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 6125057697579801018376) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999397) (lf 9371783738148436525072) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 950360685974847502) (lf 5436448785) (lf 5436448785)) (node (lf 7449976913) (lf 1071947981517602854) (lf 7449976913) (lf 7449976913))) (node (node (lf 711652314142883974) (lf 1144003926154002462) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 32439015923739) (lf 1008922871206674460) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023623) (lf 122609505796144) (lf 2023623) (lf 2023623)) (node (lf 17114816747) (lf 1062940778772693030) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40133852209159) (lf 3490079) (lf 8781587032269226901566) (lf 40133852209159)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 17047060606) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 1044909887320358920) (lf 827459) (lf 827459))) (node (node (lf 112711552835723) (lf 3490125) (lf 112711552835723) (lf 112711552835723)) (node (lf 128105521160329) (lf 810731499300290584) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542568) (lf 91268994875406) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 936836693155233932) (lf 13087408144) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638579221) (lf 900806791724777500) (lf 31339638579221) (lf 31339638579221)) (node (lf 941365585509941392) (lf 1062972117538930708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577896691) (lf 1044936279357980728) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954912905) (lf 1409091) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244511) (lf 6862999530218191224862) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 14966833214) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 1071954575231434800) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 90117) (lf 17114718399) (lf 1062950674377408560) (lf 90117)) (node (lf 119309428007061) (lf 123158389948512) (lf 119309428007061) (lf 119309428007061)) (node (lf 1432213954964701214) (lf 102265185058846) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1008925627771322520) (lf 15570985064) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 40134926016521) (lf 3260709) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400995) (lf 7600743184681767469072) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 3457359) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1044936279962452104) (lf 927825091356753944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 936826793187737614) (lf 1925227) (lf 1925227))) (node (node (lf 82814444134824463330082835) (lf 1144003925214478352) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638464533) (lf 810740295393411100) (lf 31339638464533) (lf 31339638464533)) (node (lf 679955) (lf 14966587440) (lf 679955) (lf 679955)) (node (lf 16846315699) (lf 15570567272) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1071971067906097200) (lf 1597579)) (node (lf 10671579283) (lf 12885450816) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 8265006123018195828766) (lf 175926222979120) (lf 175926222979120)) (node (lf 2056415) (lf 1099008065611399276) (lf 2056415) (lf 2056415))) (node (node (lf 92919001325701) (lf 3211569) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526037914533249156) (lf 7600770206279531741200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 9371864822732938641460) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 738678309214519308) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3440993) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 810742501127651352) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967755) (lf 1004392885984198664) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 1044916484390125588) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509573) (lf 107212987154460) (lf 46731190509573) (lf 46731190509573)) (node (lf 828761849185206420) (lf 13422362652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704470204565) (lf 1004403882979688484) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 91270471270436) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 3260687) (lf 134152767569976) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 116559507521576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 7010402333927667777544) (lf 15101305045) (lf 15101305045))) (node (node (lf 5033271307) (lf 3277119) (lf 5033271307) (lf 5033271307)) (node (lf 57727112241189) (lf 105562780467216) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 113263120072776) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 828739301008605196) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583311) (lf 116558433779736) (lf 16040583311) (lf 16040583311)) (node (lf 44535523155985) (lf 1099000913752653832) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324303) (lf 828752502127525924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 918844280247222300) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777875) (lf 14966669354) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 127557308317776) (lf 10134560903)) (node (lf 106113677910161) (lf 1008913531800387648) (lf 106113677910161) (lf 106113677910161)) (node (lf 5302198343) (lf 8265069178910537269288) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 8560027915313891016712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559947) (lf 3408201) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999369) (lf 9371810759746200797200) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827885064449117683724) (lf 7600923351756606799930) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 8560226075896518934540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059469) (lf 3408255) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816485367955) (lf 9371846792941266337816) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 1044957718626762766) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315726417) (lf 1310768) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330573011789929414664) (lf 13087604776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124557991190806554) (lf 7379454321087469649950) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 14161428530) (lf 6510288981) (lf 6510288981)) (node (lf 2056429) (lf 129753513033766) (lf 2056429) (lf 2056429))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089153) (lf 13153894448) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 12080930868) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200686117023) (lf 113260301500446) (lf 140200686117023) (lf 140200686117023)) (node (lf 680011) (lf 15973638254) (lf 680011) (lf 680011))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10773348927599102173218) (lf 9663905808) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135754527523827993837576) (lf 123157382692916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876131) (lf 130851011411976) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1342130965958639626) (lf 6641539518842936737816) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707800064226900869260) (lf 8265096213702441074752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960523) (lf 127552879132686) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403111059) (lf 810731500307120152) (lf 10403111059) (lf 10403111059)) (node (lf 11363446580124630417428) (lf 918826688060915740) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728659) (lf 116011228725310) (lf 1728659) (lf 1728659)) (node (lf 7852679221) (lf 936853186835775550) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3178761) (lf 104465550524466) (lf 1089541)) (node (lf 12550627467) (lf 13422362691) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 7600977379558972555294) (lf 12953526433) (lf 12953526433)) (node (lf 1728667) (lf 6051162634893771505672) (lf 1728667) (lf 1728667))) (node (node (lf 110511187435657) (lf 3195187) (lf 110511187435657) (lf 110511187435657)) (node (lf 1324114368224616482) (lf 7084306408210998558736) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 119311039013001) (lf 112162668904506) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 855771899526365196) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 3539297) (lf 113810124972175) (lf 113810124972175)) (node (lf 129753983303820) (lf 1008900884732313624) (lf 129753983303820) (lf 129753983303820)) (node (lf 113813078204559) (lf 122604673695752) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 101165002326036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 286748) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296204436) (lf 15033171996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 1044957720103157796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 828752495148138532) (lf 974951) (lf 974951)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 8781587028970692018232) (lf 11074117765)) (node (lf 105014166282395) (lf 17046683715) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840344261) (lf 7600896320263237877800) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810645) (lf 87970057420808) (lf 1810645) (lf 1810645))) (node (node (lf 5033517067) (lf 3440961) (lf 5033517067) (lf 5033517067)) (node (lf 31338833174537) (lf 116557896908816) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 113263388508236) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 936825693676109836) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398543) (lf 3375481) (lf 44533509398543) (lf 44533509398543)) (node (lf 130854635782286) (lf 7527109335172172431384) (lf 130854635782286) (lf 130854635782286)) (node (lf 6510223439) (lf 14161117196) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 1044925284241702948) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080563219) (lf 837756396002107422) (lf 2080563219) (lf 2080563219)) (node (lf 105565532881048) (lf 927853678659469340) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777815) (lf 1099000916034355242) (lf 1777815) (lf 1777815)) (node (lf 8255332411) (lf 8781532974780047196196) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 129757942218856) (lf 11208351879)) (node (lf 864779649745617040) (lf 954873085252239432) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893181639) (lf 12483657786) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457315920) (lf 91268592222216) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932933) (lf 3244363) (lf 42333143932933) (lf 42333143932933)) (node (lf 128104447402149) (lf 7600977371862391160848) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 7600959380553625829434) (lf 114912724082885) (lf 114912724082885)) (node (lf 860233) (lf 936836692953399310) (lf 860233) (lf 860233))) (node (node (lf 88520417976457) (lf 3539327) (lf 88520417976457) (lf 88520417976457)) (node (lf 837768498751226002) (lf 8265096191712208519192) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858284177) (lf 950350790772703252) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657385143260479568) (lf 129753110380592) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10330573028832560971784) (lf 927833893154439208) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855786745484361882) (lf 9371702681051725103134) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 14966784056) (lf 6510288969) (lf 6510288969)) (node (lf 16443613405) (lf 936842186350526506) (lf 16443613405) (lf 16443613405))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 15972810800) (lf 1335429)) (node (lf 7969822186296669536392) (lf 1008913530995081268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325151) (lf 7084387480700872769566) (lf 17114325151) (lf 17114325151)) (node (lf 1007643) (lf 1062965523690389572) (lf 1007643) (lf 1007643))) (node (node (lf 92918464454791) (lf 3522857) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119098552453) (lf 1008885487810871312) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 7600896326860307644468) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 6124958620587021942796) (lf 1892515) (lf 1892515))) (node (node (lf 43432789811215) (lf 3359063) (lf 43432789811215) (lf 43432789811215)) (node (lf 102815948431499) (lf 7379409281792660979736) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 7822347338732888768584) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 8781695092272004923406) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 1409052) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 122609506451536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 1062963872007028816) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 8781695112063214223410) (lf 4630585349)) (node (lf 1279072873654468628) (lf 13691805772) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1614019) (lf 98967321215016) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 7010393326728413020168) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379382255801213173892) (lf 3391797) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503532199) (lf 11543904272) (lf 15503532199) (lf 15503532199)) (node (lf 7969930299079227113608) (lf 139650460008506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 6125057699778824273932) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 11476983951) (lf 7527082313574408159256) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 14966390792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 134150351650836) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235077) (lf 109964249595932) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639465) (lf 918836583665713180) (lf 3825639465) (lf 3825639465)) (node (lf 680007) (lf 950357389050527782) (lf 680007) (lf 680007)) (node (lf 139654554599654) (lf 1062939679261065252) (lf 139654554599654) (lf 139654554599654)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 114361960628286) (lf 13221798021)) (node (lf 8191075032088930599054) (lf 918836589504331834) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 7822284270745919422504) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 936836692550746120) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 7379535378184181071888) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 116562057658446) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1098955282677366796) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288670225) (lf 7379562404179991855128) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 1098994316951322636) (lf 5436448841) (lf 5436448841)) (node (lf 17114718415) (lf 11141382182) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893319) (lf 927831144039825438) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 954876376337989660) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 1826864) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 11140464678) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7674728344649111994430) (lf 7305658333200028598407)) (node (lf 8265006124671624741008) (lf 1008922877850550356) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165191) (lf 13825835086) (lf 13893165191) (lf 13893165191)) (node (lf 8302034753247350751392) (lf 855758700152225800) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9887797112474236461060) (lf 3391821) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 101716168319113) (lf 9371873810140984098832) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 9371873833230728282170) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 7231862345302922264590) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 720655664502898824) (lf 9663963152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 10603446300) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085556881) (lf 14966489108) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657384043480219696) (lf 12349341752) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 88520954929289) (lf 1008913530189774888) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126002723126591642) (lf 1008900885134966814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973286937) (lf 1062965522885083192) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902398014) (lf 11945787440) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 936856480001851440) (lf 1335431)) (node (lf 2080612379) (lf 12482797626) (lf 2080612379) (lf 2080612379)) (node (lf 1441187619047669808) (lf 9371783745845017919518) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810635) (lf 1062977070374420584) (lf 1810635) (lf 1810635))) (node (node (lf 110512261111943) (lf 3260715) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517413499013) (lf 6862900443329807499280) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 7822284277342989189172) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 7010402336126691033100) (lf 1990851) (lf 1990851))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8633913990596238000266) (lf 9371657641756916432920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 9371954912317672259668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 936836693356052500) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 900827138058944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 864790088797028380) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 130856850292846) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547861) (lf 1099005863165591656) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 114361557975096) (lf 2483200005)) (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 105564391079976) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 6051171642093026263048) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379454317793767399556) (lf 3359035) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1384489) (lf 7527082309176361648144) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 116561118134336) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 8781388846397831544844) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892837519) (lf 3375473) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 105563317338136) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 1062965519663857672) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 8781713109969049321492) (lf 7449960527) (lf 7449960527))) (node (node (lf 954846693886673028) (lf 123156241842204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 927847081589604380) (lf 4362543129) (lf 4362543129)) (node (lf 974919) (lf 1004417077253636134) (lf 974919) (lf 974919)) (node (lf 1693418338862825528) (lf 8560118002699601379364) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 134153170223166) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 900825489529700416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 8265042157312772997160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827023) (lf 738665108900970504) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 57727112224777) (lf 7379562399781945344016) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 139652204838996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 114358605185036) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 3219847) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 32439150206995) (lf 9371810764144247308312) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510223433) (lf 14161133582) (lf 6510223433) (lf 6510223433)) (node (lf 7449976881) (lf 828755800662409258) (lf 7449976881) (lf 7449976881))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 1144030862041055260) (lf 67623924949035) (lf 67623924949035)) (node (lf 1630359) (lf 127558314950704) (lf 1630359) (lf 1630359)) (node (lf 17114816699) (lf 101166210285606) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 8560226106682844512324) (lf 13745036271621)) (node (lf 352291) (lf 6198790635077291409424) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 954875282731991116) (lf 40136939708425) (lf 40136939708425)) (node (lf 876647) (lf 1071931485487235080) (lf 876647) (lf 876647))) (node (node (lf 95117487743109) (lf 3539277) (lf 95117487743109) (lf 95117487743109)) (node (lf 828755251310133384) (lf 10200776728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510062301325) (lf 7600959383852160712768) (lf 121510062301325) (lf 121510062301325)) (node (lf 1049465172316979368) (lf 7231871352502177021966) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936836693155233928) (lf 864780748316999696) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864371) (lf 918821190502694940) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322190992) (lf 122606553661476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16846332147) (lf 1071957877122252856) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349909) (lf 1597612) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956091) (lf 7379508364282998194206) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 14161576004) (lf 14564368537) (lf 14564368537)) (node (lf 17114816759) (lf 12348489776) (lf 17114816759) (lf 17114816759)))))) (node (node (node (node (node (lf 90119) (lf 140204310388927) (lf 1071957873766367280) (lf 90119)) (node (lf 101715631349897) (lf 139649520484419) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575611) (lf 105563719991326) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 15571083368) (lf 761931) (lf 761931))) (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466531) (lf 9371630615761105649680) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 112162266251316) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349))) (node (node (lf 918813498284261508) (lf 3490127) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400875) (lf 954846689523630104) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 9371864829330008408128) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 101164599672846) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 11274616860) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 116010826072120) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 15839002732) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1062977062656868400) (lf 1335443)) (node (lf 10671579275) (lf 13087801408) (lf 10671579275) (lf 10671579275)) (node (lf 106115691389089) (lf 9371810767442782191646) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826971) (lf 1099008066416705644) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370117) (lf 3244337) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526040113556504708) (lf 9371657637358869921808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 8265069185507607035956) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 87970325856268) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3473761) (lf 9731956871) (lf 9731956871)) (node (lf 95119165653132) (lf 11543969816) (lf 95119165653132) (lf 95119165653132)) (node (lf 131405666967751) (lf 950350789967396872) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639370194860933196) (lf 1062930883168043028) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 46732801187861) (lf 92369915805724) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 13690830876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406084) (lf 14161313828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 7674593222366639472676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 8560172056890246201400) (lf 11074084997)) (node (lf 10551960982613777367054) (lf 15033983072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 123156577386536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 8781289765007005958152) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 31339370061863) (lf 109960827043856) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 116561655005256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 9395634188) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3506545) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465014505614) (lf 123155503644696) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750412361) (lf 1004380791624548364) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291535) (lf 11007164452) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677910035) (lf 810737553727979550) (lf 1677910035) (lf 1677910035)) (node (lf 101716973658265) (lf 927851479636181020) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827033) (lf 1004410480452206634) (lf 1827033) (lf 1827033)) (node (lf 8523833459) (lf 134151425392676) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 129756331606096) (lf 11208302727)) (node (lf 123705863954577) (lf 1144019869408149568) (lf 123705863954577) (lf 123705863954577)) (node (lf 6912811079) (lf 9371873823335123632168) (lf 6912811079) (lf 6912811079)) (node (lf 12986944728738600517712) (lf 8781388844198808289288) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3424585) (lf 42333143932939) (lf 42333143932939)) (node (lf 89464347826477860678565896) (lf 7527172381168909221904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114947084) (lf 7822284280641524072506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 738678309348737038) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992841) (lf 3441023) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 8265060162915189489688) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573325) (lf 1062972117136277518) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315726385) (lf 104464342564912) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330573028832560988180) (lf 837761900606865448) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 7527028273677414498334) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1062965522482430002) (lf 5973385289) (lf 5973385289)) (node (lf 2007277) (lf 130853024677926) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 1106053) (lf 17114603713) (lf 13959299120) (lf 1106053)) (node (lf 6789122479188201341064) (lf 12080144436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325087) (lf 116558836432926) (lf 12819325087) (lf 12819325087)) (node (lf 1007699) (lf 15973736558) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10773348921001831055364) (lf 864770297587531792) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877768) (lf 139650057355316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 8560226073697495678984) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 12550774955) (lf 86871619387416) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 9371900858127027437632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 129751902421006) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 878300893584719896) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 927833887449874460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 122608298491966) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 936856485370658884) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 872488965) (lf 3211529) (lf 129754318340146) (lf 872488965)) (node (lf 837756402512576650) (lf 13423370312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115624272032) (lf 9371864810638310735902) (lf 106115624272032) (lf 106115624272032)) (node (lf 2056395) (lf 6124949611188743929864) (lf 2056395) (lf 2056395))) (node (node (lf 110512261177481) (lf 3227955) (lf 110512261177481) (lf 110512261177481)) (node (lf 10847144904496058220550) (lf 7600815242275805528080) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 113262180548666) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 882793497290637324) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 3162467) (lf 13892722831) (lf 13892722831)) (node (lf 1062944631225090188) (lf 98966247473176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 950357387037261832) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676941) (lf 104463537258516) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235091) (lf 1335324) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 17046683676) (lf 1515577) (lf 1515577)) (node (lf 729159) (lf 1062965521542905892) (lf 729159) (lf 729159)) (node (lf 8523800691) (lf 11006246948) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 8707908139066776682552) (lf 13221601413)) (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (node (lf 112713432342661) (lf 7822257249148155150376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810637) (lf 828750301493657608) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999399) (lf 123154966773776) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 116561923440716) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 1044912086343614476) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 3408249) (lf 26939175837705) (lf 26939175837705)) (node (lf 130854635749518) (lf 7600896311467144855576) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412305) (lf 14966423564) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452495) (lf 1071946882005975076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563207) (lf 864780749256523806) (lf 2080563207) (lf 2080563207)) (node (lf 101716906541208) (lf 954875276826345500) (lf 101716906541208) (lf 101716906541208)) (node (lf 1728711) (lf 116010825220144) (lf 1728711) (lf 1728711)) (node (lf 8255266875) (lf 8560226089090658467876) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 130857453863016) (lf 13355835527)) (node (lf 1008894837821472912) (lf 1008916280780783688) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 12886310976) (lf 15503794375) (lf 15503794375)) (node (lf 15101272273) (lf 8560036922513145774088) (lf 15101272273) (lf 15101272273))) (node (node (lf 9887580933094851559428) (lf 3293515) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716168335497) (lf 8265060158517142978576) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 9371846811632964010042) (lf 114912724082829) (lf 114912724082829)) (node (lf 860201) (lf 1044923084010487822) (lf 860201) (lf 860201))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376486105250) (lf 9371954879332323426328) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 123709085573265) (lf 1004396185324437524) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657385143260479536) (lf 130852622024752) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 88520954929301) (lf 954855490918711336) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998078634) (lf 11544018974) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794713) (lf 950363987328352312) (lf 794713) (lf 794713)) (node (lf 137455329968348) (lf 101166478721066) (lf 137455329968348) (lf 137455329968348))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 16375513136) (lf 1597573)) (node (lf 7969822190145161576584) (lf 1144021519816441908) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1144019871287689374) (lf 7379535385880762466334) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 104576584825608356753915930) (lf 1062972120760156228) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499207) (lf 3162411) (lf 110510650499207) (lf 110510650499207)) (node (lf 125905692598437) (lf 6198817656675055681552) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 9371783757939645825076) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 639588116121894924) (lf 1990891) (lf 1990891))) (node (node (lf 43432789794827) (lf 3424599) (lf 43432789794827) (lf 43432789794827)) (node (lf 129205167038635) (lf 7526983234382605828120) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556239) (lf 8265096218100487585864) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 738678309751390228) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 116559775957020) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 127557510103144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 1071971071261786192) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 8781713126461723738162) (lf 1409392645)) (node (lf 1279072873654468620) (lf 13826023502) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 7231754255613330292744) (lf 1810525) (lf 1810525))) (node (node (lf 7379454313395251101828) (lf 3506485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774343) (lf 98965710602256) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560226109437932765320) (lf 109964048269376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 7231862344203410636812) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3342691) (lf 10671480967) (lf 10671480967)) (node (lf 16040419495) (lf 8264952076524132401176) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 1004407179635572744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1067481769849749676) (lf 8560226080294565445652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 113260637044764) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 954865381221548060) (lf 3825639449) (lf 3825639449)) (node (lf 974931) (lf 950360687585460262) (lf 974931) (lf 974931)) (node (lf 7986913337) (lf 1071946878650023972) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 127556100358206) (lf 7231862348606289805445)) (node (lf 8191210140627843104918) (lf 918841538850160698) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 8265006128515753967656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 1044923083607834632) (lf 1040479) (lf 1040479))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 57727649128485) (lf 7527109330774125920272) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 123159127523406) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 3506553) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362477585) (lf 7527136356769936703512) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 122606285078542) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983758) (lf 936839992696242214) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546515) (lf 954870333990141982) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 1008919572671741980) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 122608297689136) (lf 2023647) (lf 2023647)) (node (lf 2056379) (lf 936839987327270950) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1122313) (lf 3440927) (lf 8560226103384309628990) (lf 1122313)) (node (lf 1008911880453030032) (lf 1144030866671910996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503777927) (lf 14228488276) (lf 15503777927) (lf 15503777927)) (node (lf 843877) (lf 882780298319101960) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3440973) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160357) (lf 9371954874934276915216) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510062301381) (lf 9371900854828492554298) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108474212521) (lf 7674584203072756809742) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674566190327676371080) (lf 10939924496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1482805) (lf 837756396002066460) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1044957719029415956) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852679219) (lf 855785095008075832) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715631349911) (lf 1409059) (lf 101715631349911) (lf 101715631349911)) (node (lf 9224227823600260169882) (lf 1144008873956327454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729113) (lf 1071972722139840568) (lf 729113) (lf 729113)) (node (lf 14093884496544365527102) (lf 1044932977064558640) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1044942872669356080) (lf 1597575)) (node (lf 1946378251) (lf 13087752250) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028280) (lf 7527136360068471586846) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056413) (lf 1071984262045827155) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432581) (lf 3309867) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229502117) (lf 7084261372214724771856) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013061) (lf 8265006135112823734324) (lf 119311039013061) (lf 119311039013061)) (node (lf 8929278100447367282850) (lf 7674485122781442850828) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 3318163) (lf 87420906365067) (lf 87420906365067)) (node (lf 95119232770189) (lf 92369177608216) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 1004380791356112904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1044923084413141012) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 1144013269854748700) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 1004393987374891044) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547829) (lf 1071986464424575084) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 127555697705016) (lf 4630683653)) (node (lf 34636696838159) (lf 14228676692) (lf 34636696838159) (lf 34636696838159)) (node (lf 55531042054213) (lf 109962437656616) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 6124958618387998687240) (lf 6241820749) (lf 6241820749))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 7600869285471334072336) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 747674507178983436) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600770206283894702214) (lf 3408241) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161231) (lf 109961363914776) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 1062972116733624328) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735143) (lf 747687708834709540) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087250813074) (lf 123158389325852) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825541145) (lf 954868679756480540) (lf 3825541145) (lf 3825541145)) (node (lf 581655) (lf 1044951123167608870) (lf 581655) (lf 581655)) (node (lf 1693418338862694456) (lf 104464611000356) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 114362363281476) (lf 1543626759)) (node (lf 88521357598865) (lf 900827140743299136) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670170696942895236) (lf 9371846801737359360040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089183) (lf 6789140484234552836104) (lf 2089183) (lf 2089183))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 31339370061833) (lf 7527136352371890192400) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11289668610479358230546) (lf 7527172385566955733016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750363153) (lf 14966439950) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449944145) (lf 11409817642) (lf 7449944145) (lf 7449944145))) (node (node (lf 31337759301641) (lf 11274616867) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104751532957909018) (lf 6641584558137745408030) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023575) (lf 129756532932656) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 7674674288259443916838) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40133852209157) (lf 3178789) (lf 9003056050843736145988) (lf 40133852209157)) (node (lf 417827) (lf 6641512492847125954576) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 1008922876307046484) (lf 57729259986953) (lf 57729259986953)) (node (lf 843843) (lf 101164197019656) (lf 843843) (lf 843843))) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936279962468516) (lf 837753097467166744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323533) (lf 8265042170506912530496) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 828740400520232974) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936836693155217544) (lf 878307490117713936) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 29140480991253) (lf 954849988058529820) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322158224) (lf 116009618112550) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662515) (lf 12751994942) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307817394325) (lf 113261241024547) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823350956063) (lf 7527082316872943042590) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 14966882372) (lf 15101272265) (lf 15101272265)) (node (lf 17114816703) (lf 855785088431358000) (lf 17114816703) (lf 17114816703)))))) (node (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 1098979471933243440) (lf 155655)) (node (lf 119307817394313) (lf 139651064365182) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691405471) (lf 109961766567966) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 15839420524) (lf 1007709) (lf 1007709))) (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 711647907975233552) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 113261777895476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 127552476479496) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648401546) (lf 3539279) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1342104577679573002) (lf 1143997876691763224) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854109071898132676) (lf 8265069192104676802624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 7674674275065304383502) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 107212584484888) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 864783491727163420) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 1728672) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 15973220462) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1071986461069115440) (lf 1597587)) (node (lf 12550660251) (lf 13422362659) (lf 12550660251) (lf 12550660251)) (node (lf 12953575609) (lf 7527172388865490616350) (lf 12953575609) (lf 12953575609)) (node (lf 1728715) (lf 5239505895649074839560) (lf 1728715) (lf 1728715))) (node (node (lf 110512261111941) (lf 3309873) (lf 110512261111941) (lf 110512261111941)) (node (lf 1368103) (lf 92368640737296) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 105565599039546) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 828750301762093068) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431687) (lf 3490145) (lf 113809185431687) (lf 113809185431687)) (node (lf 129753983303844) (lf 927836091439497240) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912858267791) (lf 1004393985495842824) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726093) (lf 1071938082557001748) (lf 15906726093) (lf 15906726093))) (node (node (lf 83417800140907063963435012) (lf 13087637532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 13825064988) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8117540287063797563540) (lf 14966620196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974963) (lf 8560036937906308562980) (lf 974963) (lf 974963)))) (node (node (node (lf 13221568645) (lf 3375377) (lf 8560226100085774745656) (lf 13221568645)) (node (lf 88521357615255) (lf 17046683683) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943859833552900) (lf 139649252048936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843421) (lf 738678308946083848) (lf 1843421) (lf 1843421))) (node (node (lf 5033287691) (lf 3375425) (lf 5033287691) (lf 5033287691)) (node (lf 26940786663433) (lf 112159850332176) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 123158724870216) (lf 13893214411) (lf 13893214411)) (node (lf 9003074085041038983332) (lf 855760899175481356) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854089) (lf 3277173) (lf 26939175854089) (lf 26939175854089)) (node (lf 130854635782310) (lf 139648178307096) (lf 130854635782310) (lf 130854635782310)) (node (lf 5436465225) (lf 116009215295500) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 882795697656070180) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080579607) (lf 10940039198) (lf 2080579607) (lf 2080579607)) (node (lf 106115288604825) (lf 1008916274136809500) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 1004417077522071594) (lf 1777863) (lf 1777863)) (node (lf 8523833451) (lf 7674701308757696561188) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 130855843250256) (lf 13355786375)) (node (lf 106113677861009) (lf 1144021520621748288) (lf 106113677861009) (lf 106113677861009)) (node (lf 6912860231) (lf 9371900844932887904296) (lf 6912860231) (lf 6912860231)) (node (lf 1585320401457348696) (lf 747672308155727880) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 15944059559941) (lf 3457353) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716168335525) (lf 8265042144118633463824) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 8265006138411358617658) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 860263) (lf 87970460073998) (lf 860263) (lf 860263))) (node (node (lf 114908697059465) (lf 3473791) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602810945683) (lf 9371864807339775852568) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858316945) (lf 1071979316391034894) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315529777) (lf 114359947362352) (lf 7315529777) (lf 7315529777))) (node (node (lf 84628054252196339615170568) (lf 900812295390167080) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 7822176178857304195102) (lf 102816351084699) (lf 102816351084699)) (node (lf 729173) (lf 1071972721737187378) (lf 729173) (lf 729173)) (node (lf 2007261) (lf 8560226090190170095654) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 1138821) (lf 1843393) (lf 15570108464) (lf 1138821)) (node (lf 7969714099905612644488) (lf 13087703092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325179) (lf 123155906297886) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 16376291444) (lf 1007691) (lf 1007691))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10773348927598900822020) (lf 918813493921284112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485861384) (lf 7379535397975390371892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 720654015100207116) (lf 1990887) (lf 1990887))) (node (node (lf 17043571204107) (lf 3473749) (lf 17043571204107) (lf 17043571204107)) (node (lf 11611234443) (lf 6862900447727854010392) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 7600977402648716738632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7181262891) (lf 8781532962685419290638) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013756563) (lf 10200834072) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 1008898681950502940) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 122608701145156) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 1062957274937262148) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 134152364916786) (lf 1409359877)) (node (lf 1279038238836817932) (lf 13690830883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 565315) (lf 9371873817837565493278) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 630578717843881992) (lf 1663131) (lf 1663131))) (node (node (lf 110512261243017) (lf 3277107) (lf 110512261243017) (lf 110512261243017)) (node (lf 10847144904496058220550) (lf 8264898028930557345808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 116560715481146) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 936836692819181580) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3228003) (lf 10671480971) (lf 10671480971)) (node (lf 129753983254668) (lf 6862999526919656341528) (lf 129753983254668) (lf 129753983254668)) (node (lf 131405532684431) (lf 950360685572194312) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 127553281785876) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283283) (lf 548892) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 864793387331960860) (lf 35737953542169) (lf 35737953542169)) (node (lf 974937) (lf 1071972720797663268) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 936838887815643172) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 8781695115361749106744) (lf 11074183301)) (node (lf 105014166282391) (lf 900822190994817082) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377215173) (lf 7379562412976084877352) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 10738532360) (lf 1826911) (lf 1826911))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241161) (lf 139647641436176) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 123158993305676) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 1062926485121531916) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 8264979098121896673304) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465169) (lf 1044957718492545036) (lf 5436465169) (lf 5436465169)) (node (lf 17114718439) (lf 1098968479770247204) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 900827138461597726) (lf 10268893331) (lf 10268893331)) (node (lf 105565532782744) (lf 1008918473160097820) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023635) (lf 122607894986800) (lf 2023635) (lf 2023635)) (node (lf 2089211) (lf 8781587017975575740452) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 130857722298476) (lf 11208417415)) (node (lf 1008911880453079192) (lf 1144024269602144328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 13423181896) (lf 13490512007) (lf 13490512007)) (node (lf 15101272225) (lf 828737101985349640) (lf 15101272225) (lf 15101272225))) (node (node (lf 9887797105876965343236) (lf 3342667) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 128105521160359) (lf 9371864802941729341456) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 7600977394952135344186) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047028777) (lf 1071944681774759950) (lf 7047028777) (lf 7047028777))) (node (node (lf 114909770817677) (lf 107212047613968) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089970077883973778) (lf 756691601501437980) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709085556937) (lf 950360686377500692) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657385143260282928) (lf 11946688562) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 84122774184073) (lf 954870334661230632) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 837764099294576670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288921) (lf 1004417078461595704) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 7674674290458467172394) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 936853181466918960) (lf 1138823)) (node (lf 7969822190145161560200) (lf 12482723875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 7527109338470707314718) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 1044951125986181200) (lf 1827037) (lf 1827037))) (node (node (lf 92919001325703) (lf 3195179) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517145063557) (lf 6641539514444890226704) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035271) (lf 7527136372163099492404) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 6789041407241773760524) (lf 1925315) (lf 1925315))) (node (node (lf 43432789794823) (lf 3359067) (lf 43432789794823) (lf 43432789794823)) (node (lf 12550758539) (lf 7600770210677578252312) (lf 12550758539) (lf 12550758539)) (node (lf 61028197523471) (lf 9371900862525073948744) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 87970862727188) (lf 15906726059) (lf 15906726059))) (node (node (lf 46730922074131) (lf 837759151089598488) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322573477) (lf 12080021532) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974708232082422267924) (lf 127558315409512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662517) (lf 1062977066146562152) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 104465953177656) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 14227767331) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 6510321749) (lf 8559919828922833928200) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793297612932) (lf 3178809) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515783) (lf 6862999522521609830416) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 112163071557696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 7674584201973245181964) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3244397) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819193999) (lf 9371756720948718764056) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 1004417075240370184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 8707908119275567382548) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 116559171977244) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953443865) (lf 1008908577555300380) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 14161330214) (lf 679959) (lf 679959)) (node (lf 7852597305) (lf 97867541135396) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1105927) (lf 3277077) (lf 129755123646526) (lf 1105927)) (node (lf 8191210140627843104910) (lf 927843788759089210) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172896167502018) (lf 7527172394363048755240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778271) (lf 1071944681372106760) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 31338833158153) (lf 7600896307069098344464) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 139651802185806) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 7674674273965792755724) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429028706310520840) (lf 3539321) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1369129474381381648) (lf 7600923333064909127704) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395921) (lf 122605076348942) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976937) (lf 1044926383753330726) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 67624193450027) (lf 1144027563506122780) (lf 67624193450027) (lf 67624193450027)) (node (lf 1826967) (lf 116012436029488) (lf 1826967) (lf 1826967)) (node (lf 17114816755) (lf 1044926379994775590) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13745036271623) (lf 3473695) (lf 8707800055974254477374) (lf 13745036271623)) (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 15033794656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 936823494652854280) (lf 876645) (lf 876645))) (node (node (lf 112709673787531) (lf 3457357) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447385737) (lf 711652306021744664) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 9371954898024021098554) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542600) (lf 8781388847497343172622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 936828446616682632) (lf 9664225296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579237) (lf 864777994168942620) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229322191048) (lf 1062965520469164052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986896947) (lf 936849888300892216) (lf 7986896947) (lf 7986896947))) (node (node (lf 101715094462601) (lf 1409187) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 14161526846) (lf 15101272277) (lf 15101272277)) (node (lf 14093884494345342271550) (lf 1062947375842476080) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204363) (lf 3293443) (lf 1044949469739221040) (lf 1204363)) (node (lf 3959660571) (lf 12885426211) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 7600923336363444011038) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810587) (lf 1099005866588143720) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454789) (lf 3326251) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 7379409277394614468624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035269) (lf 9371810779537410097204) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 130303739125925) (lf 7527028270378879615000) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 950340894362599432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 90169885884436) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 1144021517937393688) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 12482723868) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 122606552743972) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 747687701318516772) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 3211535) (lf 129754720993336) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 112161460944936) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 639585917098639368) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174565) (lf 9371756716550672252944) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 139650862661696) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 16040583335) (lf 112160387203096) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412365) (lf 1071972718918615048) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 765702107344224292) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087049461892) (lf 139648916504604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511056563710483300376) (lf 1008911876090232860) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 974871) (lf 1044957720237375526) (lf 974871) (lf 974871)) (node (lf 1693418338057388088) (lf 114360215797796) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 127556503011396) (lf 2617368583)) (node (lf 106113677910169) (lf 927847087293972544) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172895966150788) (lf 7822338313941447966760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826975) (lf 90169080578056) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728186064937) (lf 7600923328666862616592) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 7379562422871689527354) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 130851279847436) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357093109794) (lf 7600959361861928157208) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5436416017) (lf 1004407180038225934) (lf 5436416017) (lf 5436416017)) (node (lf 7449944113) (lf 1044928582776586282) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759285257) (lf 11275624488) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 92369580261406) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798002143725928598) (lf 130856044576816) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846250171) (lf 8560118003799113007142) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 8781695128555888640080) (lf 22541666230281)) (node (lf 1351843) (lf 83572547584016) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 102266661453876) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 8560117987306438590472) (lf 942187) (lf 942187))) (node (node (lf 112711552868493) (lf 3408207) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 864774695634042904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 7600977398250670227520) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541313192) (lf 9529851918) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1204243) (lf 900827137522073616) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 1008893184392282140) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 122606687879206) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16846348531) (lf 13154648132) (lf 16846348531) (lf 16846348531))) (node (node (lf 101715094446217) (lf 113261241024579) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705567) (lf 7600869293167915466782) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272217) (lf 14161674320) (lf 15101272217) (lf 15101272217)) (node (lf 17114783983) (lf 936849882931986480) (lf 17114783983) (lf 17114783983)))))))
set_option maxRecDepth 524288 in
private def p42192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac3df46638bd6156c331520f8b1218ca906d0870051482e2dd848ca413066c119493191721a0449c8930a2ef45dc4af52078cbe101c84a52058c76469a901c12904e9470e46388cf12c224a44388927238609028adc58522b548068d381c71256090443dc8d310f547fe7b98f89070a3d128fec6450ae619ca8fdc63b0bde469c8fcc1e523ef248c8fac95110b9464e4b09192a3e714ec2465181a30209028bed17d12bd47c6463841aa3df197c2069094a3db197c8bac40d22e946f68de88708fb31f643eb869ca3d716243eb8784a3d319743ed8411100d479e0958532a3cb161432485a8a3c716142d451e1889216928efc4bd0a1d47760708234a3b708d48ecc0e102e5475e2c285a4a3ab24a449351d383120daa8e8c21f0465473e11991cda30e216a851d0a303c9472e0e3919e81770fdc20f40b98172003405d51c990e2471e4b091c5918e107a8e1c5b10ccd47063a4874f0d3946fe0ce918f8b02463a8ddc655237546f64b0891ea32719548c951bb8cce247c4b0919390e2257c8c951b9925221b411951b7844a047412951978bd216048cb51b5a11e46ce20e91b1924e24a446751af923e46b64b0895ea357050411851a986321a728d3c5ef0ccd46963f9895f12c2468e463841ca34311ac25c519f8cae0fe41108240a33b2484847519b891e242e48588e392ba238a486c951121946662c085e30b2a432c84751978b2a07948cac90b12ba216a8c9c2410b7e1fca8c8c90b12ba21ca8c7c595121a25448c6c8690465462e089815a90f324a443c5189a17e08ca8c3c95d10cd46163de9183924e24a44aa5181883a45fe438917d92c2231a8bdc23322f321c48bbc96110c945d60e89094a20719648815173844a0952146c03f051945c632484490b4d45be1dd85f503d145b626790aa911302244448959105545ae37086df0bbd44e614086e1227145a64aa8861925221828b3c6d72279459635a86f882171adc87186fc820f041c007810aa2c720043d9515f850a457a44bc70d22b90ab602f8277112e0ab433a867b051645548ae489784ee2224445895912b621f444b828b0cee45728b0c0690bbd457e0c4839922114576062830aa2b7190c2d44447885e1374223515989a603ba8abc633210e13c40845155912a21f28a9c28507261df41b748dd923a2372282d12110f913ce27985050c65454623684b8a29f062402481b8a29b1404319514b88de00a28a4c42f0b1e11128a3c3f917ed42161429084a28b06240df5143817e050c07651418b1e06a289fc5f90bbd44f635986f8a27701442d181bea27301c415c50d580a2435289bc22b045200a289ac40507d544ce02b8028906f256c41b51318e961a72897c89910324402409c81300150aae13c86cf055544b60a18356a25708a41f74815902a002a894c949126d117e219850308bd449e21786ad0b1e111a27fc5f90b5113be27f84ef0c6522a64ac88a890c707a4414c82910c522b645689491131449603685dea24710cc22f494780e2177a46dc6d10df51e4e21784470f26236c49c8946a2432564444511f84fe014c36282a2911b1b4437c48199032223288ed11d0e1224d644f88238d02208c49a452f886a01b429786db08ed1c4e38987150c6544763848308a237222c457c95b112d0d760c0835c903b20744574835912a20d288cc43300a61b1422d51179006204288ac43300a61b1422e511384f20aaa44ac9591129444644588ab92b622aa288c0570571142e288861b0a15443e265850c9077247441d510d9072442e4a488d8a2131df41b8510784fe014c36282a09103252444051058e3e037418d492f903224bc34051038c8617dc339510184f6017c15650ff908e43f64b08870a1f71adc37b50f98efa0e5c3d150f787720eec58e50f5877a2cea25dc05b097543ce18082fb0d721bda878c0dd0c652f8e3d487bf0842253c4a888ca904f1bac3768be2904b254c4aa8825104e239c430848d0b7a079a877c95321db250c47350eb8cb217f42ba86728e031bac5fd46ff8e021a0c37f50e98cb216142fb85dea1cf0b2415e8e62a1cb19642b284c70a6542b632d90aca1c7128c24985dea1c343843b487672099438680087632005437e8688754a1bb0fcc86dc7df0fba1a7286cd09f04b6435e112802889771b3415744b58976171c25a50d58866168c360845ea1a7200440850d18e361c6431950cf8c02084a866c6010429432e49090c992ba242a863c22501bd431631f85930462430e486895110d1430631d82310cca42fe433895d124142f625f84e0a177133c29c50b98cba177c3fd8632920b209c48250b7878a06d410945b98b7e16e43f950b58cb611ac26385630a6542ce3ea90b1861a0fc2857c6590ad242b62358536a15711ac32c85690a6542a63ea87eca14f0cec1f850a59cce39bc1668e78a14721c44b08858a143195c11087c904860fb63f9821790f224a44b4420d842e172c10643eb87da18c41f5509f83aa088c12d509d8d6a1bda84dc3b108391c9e393872d0d3942661aa855901d2056284bc7290e5e1a7284ac22704a9424e3ae875920d54246107821101520f22847c6510bc618dc333508d8c72155c270508b8ca215842f7866aa11317bc3315087819e034c319508583120dba75ac277051938d675a8037006238d275aceb5005a3982841c0490209) (q (ReplayFast.packedGroup 6 0xa8a22bc43308ad1176219845c8f0b16243c241918b160642150c27f05410a7e13f829e85730a0415c46738cb219ca2d5c5850b55169e2c285a689a310dc26844598866116298ac0cf2105116e219845a8a67196c2994477886a11da18dc283063514d632d85348a63196c29845378cb614da29cc65b0a71201e32e880686e30a141b84373850a0dca1b7c28506dd0dae142836a86db0a141b642598cbe0962129c65f04a5095632f825484af197c12b52f78bfa4bda8f5c7af23d544161419104a13f197c84f5313839e083a988c0470a114c3e02380b0a61b03840ae425b8cbe096a985c23f0c22146a984c46b0ad612e2983c4bf09bd42262f7865103d247dc8445305898e1432431c86312554c0e02080b0a6031f9428552ff8d1e1be293cc5850f3649e297ec38707123ee297dc211042a06b491551b78cbe46da97cc4390e46142a97bc6590c8a15bc339512986a61dc246cd12911b123e649488f891c7238c47952cb843608ca8d3c7370ed5249e35c86fa9217242c243485d8ca2469c4938923125225444aa885d25954816328920491cf250c2dd88e709194bd608e812300514b2e2fa83bd010a1bc496552f3896a12cc35a86d50df1199e3288666a5e3473c0f052ef8bea0ef404286f125db07a4975d1690f7d4ba626392e78c8a159428352e58cae071c12052e38c7e06748e852e18a8a4ab296fc9271252233c1dc8422a5b3156c3b841eb98da07ac96c880918ed4b763768870a5b330c493dc3b90ca249ea0f5cc6d18620ee463692d903d54b6e1fc91810b6221c296cd23d18f145f68be841a83d707ac63552d78fa61f4434e52d58c3e18c43f648e592a223922c9c581033a47448618592a5a747dc0f052d18e6e0d1a967c92b23a221be469886ea59b18fc0ce81e1239a4742965d24f03d14b260e8825d0156083a91ec6550f9248f2963c7bf1296257e4b0865512be1fca962d1830f7d46ee31d87c9043e0ffc8dd92c38b6216bc1f652c184ba074432f812902f6094c048809d0446435a8efc76b0a321c8c8ef528181064a0295fc5ed0f920ffc8dd51e78cbe11ac2b591e6a42b17ec90a52bd81c2139295dc8fd11c14ae607e8028a56f16042c945a5897e1392227c5a523c2113c39a52b5833649d6944842283d749d440481eb18f148ee32b923aa567189c2ef48718cae108446388cb12c22544438894f0482493e2df87bea38f461c46441eb83d631b432b8c3107fa0d4495985b10b5e471c92752b398620ff41dc929186a24a42940d2812563056c424c8e512a22122957c63f24d14ab6231848ca55723f442352558c824952954c26921d54a9e21d8486a54b0694119518f834a463a93ad27518ed207e005891d103d4a8e31d821b2403195c90052158f3e485293ac1eb18da1f54618927510214a86359869ca53f071c0f245a98b0a192c2d452758cba195c90c8927125225144aa83b90bda0d4437692250f7e0fdc3d288070e6e1d4c93a529d80fe07a294dcab301d231c294cc58103261652433c92112ba219c11a52978792083294ac5db041d4a3e2469095a1da217a0f5d09503d62fb2937c7bf0e8249bc4a9484f91a6213a47ec96111f907ae6368c31077231b411387d522ea07ac132928ea5271b443aa52918dda2f8a947c6470cb230c41e78ab3069e19c46e68fff0c66153c2ac8c73098e31c20f5cc31079e0d447b041e183d616c40f051758cb209848ba528d8c26181c119528b870208ca944c1e5250f47d446552858b02179c0d287910c7e16528f0c58523c14a0e074854302b145c62c29170a5031bc42f8808308c61524246527f86a2108a93ec651243246c484d444b8896142a937c7711283250c4a05095a4de42545f6527ba4320d4493852258ca2489284ad09518ed49e622785a4a4ef232c21152738f3a1fb284acc6d0faa104411383f10ca210446189219124e24a44a29273212a17748f487370ea61bb41a892758ee2152c63952738ca24864493892912aa0ee42f68227082219740e8825b067647a43d2926c89ff1614325879f09fd4256113865f212a480c12d521d8bd2487290ac5850c964852852cfd705c64292937cc7924de31b2938c9271252233c211526f98620ee43d4865518ee17b490c892712522554936c6ed0f7d49ae1a78422a44b489490c5269833a08ca8c0c6572301499e2c29214a2ff0fe40e3841d22fe467a932d1cd03c9498e1ff83ed8caa0fb2926c5f52499498691687bca34b19548d2525fa4ba0e9c3cc87a10d3949760db81af0051496e04092598dd61232904c21f2411495e32587eca4ab03a41185253898e18ca928c62f0a1d46162f6908f0f224612927c87112be090430987f2a49b07948b487bca497077c0ad5249834a18fc3c8918ea48f1d047c35245a4161ee21f6c3ed0481490e37f8f82a48317ec108523f8c3a187c1f7523d8f520fec8d2523b848245fc2105239a2fa107a91bc92112ba219c31d9235832608ca919c10d23b148c64ae8867046548be05590cca45b43244a6522b813a024401448bd92ba22f2914d1ad1295244e4b089130b81489e3d787b10d3948968d884208b5317ec2d448d191a62342911c9671207250c481508da11a184411a5221810207a290fc355084548760ce81e4a4370f0c10652198bda18ec33352178cbe104484a5215836a16a2909c5f12423) (ReplayFast.packedGroup 6 0x259c30687f0a85b086c120542b88ee177aa14c8f912d1509e2c89425a45a1ee2756c43b1d594e2648089652711503647988e50b821efc24681c3075a5032a11c225025e094aa10c86521fa23f49ecd3d9047d507e239813921c95076941875b09c9506e2c7848ea833132c2875417a596505685f8666a82723cc3de54118fb6201aa07c5d90971503603a8214a81711ac2985409812e074c10754078c9247942d3878708724c2aa02c60f09c9500e47988e52615500625f88c4a7ff17242ee820ea7fb177410853fb88c64a029a5c6370bc6154421d934aa7f3049c014534fa69e16529fbc25b27eb04bc09a8028a7e74ec43f6524581061bc492253f1856201ca9f7c7230ee54fb68de8664a7d702a410653e9815208529f3c51f028e1dc29f2c5c70bb6084a410c82100154f8e2638538a7c31b1489153df8bba08529ead3d5256d4f764818924a7b7074410a53d98b7a146a9ebc53f25014f5621c84b6a7a70cd418b82fb052e00a29e8c7410a3e14742de93cf8c2208fa9e6c3f70e6e201a9e5c4390f0e475a9e4c0e927214dde0409376a78f0fdc12053c58c5a1fb29e1c90312ce1fda8cdc43b0c7a466c95b5261a4c216529e0c7370fe14efe1ff92e4a77b013422d53bb8f0642129dcc51924461fc29dbc5bf211142de2318113276e42da8cad1950b294ede472848ca76b239424453b38872064c2d3537b8be61e1c2d58439091e4dec24453b18c5a143a9d7c67104e94eb6070850ea75723dc43553a98c2608c29d3c06101654e6e3d4939aa74b00640dc53a3920621da9d0d2d70c654a663c39298a73f0ed40f2939d8b7e1ef29cdc7410fe14e6602380410a154e5e21c8506a72b141c026845ca72319048c388ed27214e4e10c8230a72308c49c7c61109c14e36942879124c14e2e39384c90a0d4e2628c93878c1e1fc29c2c6130fe54e0e18b83f089cf184427353818f521fc21f4c3e90c654dfe113825aa6fb007c0dc50b790ea240485b537b8b7a1edc0f453798b7a12229bbc5ef0dd6123c24685bd0b76078c9bac58f0f714dce3e493718f521fca9b7c4390a1514b6868852d09a14db62358532a6d7132c284536988c6146a9b3c04708b14d963759244a6c7104c12d5361899218ca980d1e108924c029afc12d02f54d760e3821b047d4d6e8658590a6b318ec333821b123e4d5e87e823ea6ab45e411f5353a35e199a9a8c12d02ed4d3e86489210ccd4d3621d92b709be23dc48753358c6e1e4499a534ba56e43244908664921718f421d890b256d241628c876b120a25129a4c46324b14d1e0ea8028a68b18bc29c53438bde19aa9a0c5c108f64ada99fc6c108b54cf69168590a677131c29853398c22146a99bc10d047d4cd633290cb0b294cce0ea8190a51f4a3c0f453318b5644641d5532f903e23ba996c6b708b54cae3ab8518a65347d447985f5249e48728cad19503c54c9e0b2809f12854c2e98587b8a64b1bac24752b591e64ad497d84390f0e16aa991c71d06354c8602986c505494c6e8c1866aa61716ec24352fb8dd61f0295fd0fd123e19aa95ac8e511e61bac24385bb0f7d4a0625f8518a43318ec98d51fb91fa14628efd1d723c606dc22d51c380a2116a8dfd11d01dd46662638532a31f1d0428c515d8d6e115a88ec8171071065e017819721eb022440a882ca1cf010c02385a6a1b3019c2ef50c589be146447e88f0a183194c8ef50b78ca64c2a850c5fb25f5113e2c2844e92c30ebc95a495d84f644724adc5492501256631f918e92a319448fd494f8c7e46fa4a4c65123851e4e3568792904b17cc4124511850214424a1c65f21b124e62c090c492671944860492d84424afa494c637233124761ff90a0851b1ac4146491b8ca2486248cc27922b9111e3548446922f0ee487a4915858e439a1aec27d06b912ee16784ba91a717ec85b42438cae090a154c279055119ae328866a86c309f41b0435f84fa0d7a185c27b06150c1e13d8306861309ec1844443885e110a222c42f0889165e2c08596851709dc145428f84ee0a3a28dc6530a3516562c085948b2316042c846698ca219a23f9c6550fe508fe32b823e848b195c12247f58caa1fd23f8c6550fe11fe632a87f88a43194c290451f8ca6147a28cc6530a311476329851c851309dc144489391a6224a426c929109921b6494886c902f252440b485592922152417c949105d20564ad881491af256c46b485392b6214a43fc95b10fd23de4a188f69097250c42545c192a21702479c951129d23ae4ae88ea830725740c148ed92ba23ca459c95d116523164b088ec9177258445d4821918a208246fc8c511bd131648e84c4908b24744224831923a20c2461c939118522e649c88b890af24e442b468192b21a02409c959102520f64ac883c8d0324b434048ef92661a0230ac91b0c2923b648b861491d7246430a45c1922a1702262c8ed0989214647584c4904323bc262418390a2060a005c8210015206e40d800a902f205c005531f8f52498e3e4822124c54c7636682af84f20aba331c6510cc5090632b8240a63717bc332c6510cc94c661c9877d262f06341b751e18bf219248f047f78caa1fda93cc64b24f147f632c91fca593180496451738cbe45ca8e9c28523a5449e01e9126912f09ec44b50f98d8643e2884c285221142ee32d90ba854b09fc15242a384fe))) (q (ReplayFast.packedGroup 6 0x203ca9c80c3075a45c4aa28c84a2e317e48b8819312a22e5aaa2c5f9047653642f686390cce248c47991f503ca064c32591e30f0e1ef498dc7a910163232908c5ed0ab64c6c908554392821dbaa50d4a1124107962fa81e4aa83183c28c553f84b218bc2ed8538aa7b23cc909553b8bee190ca99d1d72a66478aa9cc3c1191554de113826caa6b478c8eb81892a6701440dc55318c3a187c1f8552f861a0c9aa67c263299d54b619a83f0a99f533c97a552b8f9e18caa94c57d2a3e15eaa93d09f2a4e096c4a1862f08e614caa93c5db03ae14cca92c4cf0051548e29b85350bb65486317825aaa3f17e48b8551d8ab203a476547158e2a1342a89c5f90971533e2048129299e095ca8985cb0c3e546e024804d0b4d54660499517824a05ca97ad4f525e94eee1f893bb07d554561588344a5eb4bd486bd4f504b2095c0eb90d6aa2753d4a67812903ae095c0b98225013e00a2a88c11f024a00a2a87c09f012600a2a4ec04b293954362f78666aa171a1c1b65499815a05ea061d499078e0f040618b2caa13098ca6755078f9251baa82c62d0a0d030e40794990782030c6455503844e095aa80c5cb0bb612da061c3c1293232242f7865129320f041d6863714122e5c0ce94ff17ee202c64687a928d648140e181c50392247c490918721924adc2159207018631faa7fc1c728d553f623981270a6553de1e08b96a9e31a9475a8505055d5266a7883c7101e2daca7b94990f2218dc0cf8595219225344888829273d52661e3949915f553ee34a87a2a9f33dbc78c837d1e8953dea4c8ba8a9eb088c0ea8254a69f18dc9a7474d8e9a110a999c223266553ce0ea9206a9e35264a77c80f175553b60e39472a9af0c3419554bf8e66143a9bbc0e726ed5266a5f842b29ae202c1d683c7101e2d0c5b58791034a5262932d265241153ae294857aa9d3010408254e78a7e539625f851ca9332d14a469498a9c71e1c926538d8bce4e32a70c5e72491537e18683eaa9bb1d043fb54db84520dbaa6cc1c717ed535e0cd8f18a69b1e0c1b7534783ae4d1a8c7c553097e118c8c7532b8aa612fc995934ca9ab04a412b54d3838e2dcaa68c7a91759533e20494cd82520962a65c5fd0aea12e2a64c40904b1531e10d92e4a98b23cc3df54c381d2190411a54c18276095aa5fc3c7078206f2a5ec881107152ee0c281d8a9731a3c3d154b7809e0a9636182a496d717b45b550a3838e428c97254b580a2448aa59c6070ccd52c6399832e96d7179c2fa8b6aa95f12a424b85dea95b1b5436985dea9571d541a454a5a94a14caa54c6370b29529e2a9919aa94b0d0c29854a3a45a1652a50c8ed09c95216a428f88a8df51bc332549d8d7e5272a4fc6e505fd527619182a4a9371ea456754998c6e4982a4bc5e70f2218f4930549588764adaa49c7a919b552463de948fa3061992a46c7a9168d522e3d48cdca91317d447991f50f7e16fc0f254878f024212a42cf6f06fe3d12a41c405216152061868324a8ff0c341f9547d915e228aa3dce8f1c72053477354798ac219a2a3bc5ed126551d62f69414a59718ec96554618c76518448d545fa8be12c2a39c19b12a151c610f8234a8df257c48f50cba1964a128cec3bd00fe07820e0d187233906f60e08011037951b62ab80e9126551ae0ce8950a8d304ec85a51ab8c7e51848474b2b98da203c5955195838e086c2f4819d0c7e46542ca8909122243f443791ab047d2cae5958c74a8cf066c1da8950a6ef03a4071844318fb237c00548218096040a061c42f235a18fc2c0821f0f9208c446287f10072030c26a882096572cac5c9946718fa2c928d4c0d7005131f66368c7728d6098c847892323ea2acc2b0819d18fa202c63c863f124243242ca92b70d5a10bc47288f3230e247c8d686510b0210a44fa93350f120ef49bb87a918d230c463791a918d6087c3e48231118a1fc407480e30e82513639e873927ab24bc42851a993f627dc0ce863f0faa089c1f783f106ca0d8c8d493d5038651a412d830101ae51329eac58103c6244c23093d4a35327ec4fb86f30dea46a29eac07527aa0c042e59468a8d7098c847892323ea2acc0ce8c7d101631e431f892121924adc2179187123e19440f281e1038616fc0e281c900ea01fc03d89f518624ca4372946b18d6101ca348300a8d746b431f8581043e1f2411888c50fe203a407188218e821ce441054698faa089c1f8833304b531f6847892323ea0eb40f281e118fa01fc2b08c31266a0f04634546798ee2fb4a318b2480ef208c03b800aa313067431f9188a8cb42fc9025463833a18fc90294619242461c9655189a31248129d1d3a30a3d46161da9184a53b0ef494e545f808e448aa2ec4370c65516e041815aa8b318dc3325457898e143aa2ac5dd04b54dde2b09376a8a71b4435a869ca8a31af425b544f8f521ef2a26c09b014e00a2a25c6f30dea1a72a24c2b105f5511e35d94458e221a72a21c8ef11ba110aa20c7db07dd50fe1de86ed0f8150f638e869ca79f044c9e7851ca7ab01d40ef93d4a8770c641f8543982260552a1bc113047d50d68858442a77f08849df4c7d838e2acc1318bec96572cac59485ef18f92cae2f485e31655221e147874d91be221a3a3c74d0e8e1a72a19c6bd08b550c6112813104a550be37585f10f52195425f84630e8214644808903281a) (q (ReplayFast.packedGroup 6 0x111422185810c7a193c6e1870d112e0c241858005019603246b9876109ca23c446283d71bf2357419e8db8801300ec02685030d7a116c694875f001100ee1ba828900760a2a004c6bd009a140c22d8d430e1a117c1ba86590cbe21f4441889510ae0c2c05e8003001234840da8105027e0d5c20b876104de365cac5849f1a6d34a61ba875f1a861c340188d2922aa0a22694c37500620a2444288310ebe34a46a1cdc9093e1d846e34d2988f2013418580bd000a022434fc13f02090026026850308be116c2c680091a52129c6e440098cb2197c18580bd001206a40ed8105027e0d5c20b826f1b1100ee35786a50d621a7c0158031007637f4281845b1a424354710958b1a85348669084a71ae919de13b88a51142220444a828d05120a2c001803100761a7c33b86a50d5e1aac6bc8321061637146b68dcb0a06168ca5a4d799af2386aad9c87d22420cdc19883391aae36c46f08e2580be35ca70ac3ff17bd35e669e8d791c4a38542d1959cab53017c157545990fa4c7689082a89c231b4432d865d0e221d526b9c6cf055d34e6395869c98cb033409e4be99066369a5c6c05f263920ce419831d1a9920ce4198d4c955b086c31d823091bf196c32c8aad0a962aba419cdd31b120a4441988df171a196c5538c4102de03fc0b08c3f0a7e35825c6c2910cb2311246fc8330522196446f8b8d18ca311411083ff048643f448f865b18822fa448e4c658cba311a626c5e328b12e36148865d188e0a4432c8c4506460a443128623171a0fdc1f88c38971b196c5c685bf048a43f448f8c4117d316bc2a6866a971b2e3432d8c4b0a9a188c30b87ed0f3e31342f686372b52184ca374b8d8c4a188c30b83f3072e1fb246fc2910cbe2f7a419cdc31b120a4431286230cbe20cc0b588df029635cca418d39171a2dbc32f865917d2087c31d88670cd12e3632d865d0cb2044c6328c6323762e326b9cd891a83196432f82709a73196c32f8be10226312a46fc3230cb2197c46f8270906736246e1883306460a4414e88df028e34f43ad87651a82223469c48df882e031446f87091c1120ce32c865f04e20c8c148829d0536196432f86170b8a04fc0b780ff04de56cc1ce839b23c6448c7048d331c0238446fe8d7300b2135c41955b38ba6175c2e28213036a52d42598e091a6638046fe848109ae315a6f8c0610279237e46f83569b9f00dc1444da3ab6637c46e782d51b4556de84f842904a556d61c18fc4ab6756cc6ed82d91b3d56ce16882df1b5556c616a82db1cdd56be1d285a3074551f6250911891bf51f41854833805e1204893808911be20caad6c0c10615535620494d4ab5717fc13491fcab53044c2a692bf0485569e23185450a3556962a5851ca9ab098ca6a55a384ce10b2ad0c77d06dd31f6020815f18f9343e2aa8d0eab3f15042a38d109a1f152c2ad8d0ea74319349d0559d894e1adc023845ca873150ca1c559b8b2a430c92a55998bd615143325597830e035401455958bd619aa8dec5ad0b7a19948de8240a80717c43759402ab27152c3a095930fe216bc2dd866527ba1462ac9c96712d2240c8ea85190b5a1992ac8c5fb013a06cc107558f8c7646cc333558d8bd6156ca37558b808e1adc253845aab1341247ff8765208d561e38b86bf063e1cd262dc6ed0dd6316aac2cf9d1eda1d947cc4109863a012c08455838dd626caac0c3b3076a2c72abfd57f1f763e9c1658e62aaff55fc15f82d71cd955fe73f82c11fbd55f6089895aaa8717b4aa1866aaaf725044925543aa862492abcc64b0c9a448aabbc4790ded51963768b889ccf399c16a82c905c23962733d46505b60b0c7335465a8ca396aabac6c3073a1e8aab9c01102093d5e72a8f5705823d2aab8c3ab2adf06241b9556d801a00640dd54918bda1554a48556b943228749135569804600540844a6d8dd629b200dc01b003a489aab3c0452acb1afc150556385020ae400e9096aac329c42ad855514d129c6536854714e14a6e94d8b92aabf213c495555d84be0952aadc6ed18655566074815caaaf18ec8dc55558dda30e2aa9c0c3079955469f6823ea91f523c3df5465859e3e7a8dcc5ed0dda4b1433348b5a8ca48221c6c787071a46e445a554f803e06faaa6c025004e489aaa5c049037d08e60098015244d08be11786090471552636987b2aa731fbca46421d878e0f0410e8b2ca9ef17b4333421d843a53da9dbc6390cc94de63f08632881718e42aa8664843b0f04205821d156942360268c7d819a041210ec80f2a72481449088ed230e18ec06183c1075a15849bc8c8501d242342c6863b240a24844918a09141a4de4642821d032623cc3258c7c843b03a48c3821d27914de6902892323ea2394479863b0bde19249bc8c7d032607940f085bf01021ef4641878723c14de62f784390892320c0409379211131f62f785a70b5617e43c38c830f7a02049db421da3ea0794118948903c207140e4821d0d4601ec0408c7caa8f0344082508d8872423263ecc7d08895516140827f05fd536602785aaa99f1b94a805171809e014c2d3440ba9b245c406183c1141e282c5fb840b299d536640795390bde45c406183c1075a2fdc5cb8c8d240a1ea449188f30f7a1e1ca8485cb038625440c9931b8c96478a8b8c80f2a720f041d6917119064c6c9085171878208ec1e38b2d29b2) (ReplayFast.packedGroup 6 0x3132700d219217e48226fec291060537e61dd81e49bd70a441d24de18f5246126edc121099e14ca6ecc4630c8217cc21d819d256e242c48488fd265537561868327072e0faa6e9c6430b4d2fc60748bf09b97168c22e4dc9861a0a74192494f8bd2253a6e3c6d10e321a726e2c5d70b8a02b413382149b87196432f826c9b7f181c30992009b7731e45f68db987fe31aa6d8cd6d001231b222fc04d0d7a117a6d5c093289136a6142828307e5369e390869c897709e425d46258c4a175c1b181909b3f01940584d9da27a1fb26cdc6391259366602595649b2705ac13840bd817a22626c7d1551b9d35fe42a88989af708849724d758d720bdc02282a09adb105c1844d3d85e234f26aac0891a6720c44424be98c4a188c85840098012374a1ebc311061e357c1eb400997d200246aa829d1a660b846b682c71b7135b600482bb1c0a359636b86f887af0f5c15c4d559b4e0b4c6994be997d2374a68ec30f00512fa600482bb061235945f48d3d1aaa34743118617084e10ac3f68d6d1af52fa65f48d550012381416483091aca0f0c00482bb0c4a175c6d38db904fe0a6c1c7839b00ca064415c8d75061e357a6bcc6dd057135d603282b901621b746af811f0695355600483091aca0a1c2158d749a3b359400482bb073a374c68e8da71a7a35526bac2bb1af60af416a8d7f1a7a365a6b6c31f1c220d1a6b2cd650011359e25680b49acb0aec6e98deb05be0b741628e051a6634f46dc4d6383f609ba6b0c037017e19dc1474d5f8d220adc0144d5d8dae0ae26abc06500c20d226aac2d51c09354684b8d4f86220c9a6a6caa507f22b626a4cc05197e35161ff8ca69a8745541474d3d8dae34d603282b89a571c241854d2791ca4ab2691c1c725d934866908db11a560b046cf4d219a420af41638d229a43349c1698d9c9a3b369c6e982bd1b71318e6318d1d1b3a0b546df4d1d85920af46d54c639b3e376c1618db09147050402c808680132fa400480e10612228c19282910c461894a418d211bf12fa618484291b11228e63183091146109c6fc48a398c60c3c184800906ea34744518d9f1baa56cc6e748a3882e0dd4451842917d1228e32d865f1b52373c43f88a3225a0d5c6af813f029a04f40308d349a6f22944408dce97d310b46bd833706620ce46e78d551afe2fa46cd4d1d98c60c2418f8df9067210a46c18d990eb6366a631cc630cbe2f7c69b8c631a3934de18486230c4a520c6318c389a43197c61c8bdf1a3b19741ff8c4698c70fdc187830905220f042168d1d18c6369a68ec65b0cbe0ccc17d81651be1318e1ba80091b9e21fc4518309078210b414880e1065e0c3c31186252906105c63183351a3a0c0c690912d1bc2376c69b81f90fca0eaa69bc6590cbe09b40b8875d1bb134a609f826c9a43355c6b1875f1acd34761ba8dcf10fe228c4428831107600dc1788d291a42355c68e814d06ad348632c865f1a4209b2694c2f10bae171410981ab0362237c3f283a49a4302fc070865b0cb204fc0bb835701de34ac26980590112343e23c857698c70bf4708834c97d3141471248df850a0ac4ab7869b0051220e15982fc90670ff41fd8c028cef52f4076464f8c4a188c32e865f28fe10521ebc01d0d3902f640c91128117016c6b9403b818a0c2a004c83317d2374c004803b06ea00c4144887d224221fc45180bd01150c2632e8659102102f632e8659017a0d5c064c417102102f60a38d5d06763832045c07504ee0c9c19280bd1c1a384417f80c90e22384432d865d0cb21d54364808b09761da46dd84fd1afe05bc2bd40c99c2201d432d85d30cb2171418480c901fe05840b184b91b26343cacf8c628193237c0644309827e054c064c65f0cb6033409e80570e22197432c87550d920abc6dd84fd29d502f605e8e0c807700246e98be910660dd401d8327064a0324706428b8cb6197c18440c98192384470240c99a66196c32f80bd05160324184c0cd06110a2e32d865909fa05b42bd40c98ed2371c6b082ad1b7502f6388865b0cba1b743aa403b80122fa41ba803b064235447088d4f0d4a0a2c43e9121017a0cd46a440bd8d9a0abc02f833b1a8900ee004803b1ba5022e6df95a91ac500ee32d865d1c1238343b2871d0eaa1b44702400997d2374c6a68009064200ec045875b017a34f2045c08b0eb634f2045c16d011502f632d86590eb61d7c045857d095a386a01dc3210076022e3b0875b1c3100ee1ba80310512221441888dd01a20c8401d8479011602f409f816301121d6c02c8d64817b196c32c857a811700c432d865f09a603fc27c808b01121d6c02b80590191022e018865b0cb2197c0a380bd04da076c045875b00ae032609e8d64817b36646c786ab088500ee32d865907ae03fc2be400986ea2fa46e98d4d0cee20cc193803b10fa2214890889511ba20c40048dfd0d6200fc05e80c90c9e120470084fd07ad193e32d865f0886134c1eb864f027e051c0a98d61019a04f402b806b1ae636ea327c0890ec200146e384458e1a0c2a1ebc65b0cb215da064c0750cb6174c32c85c508f212cc27e857b027e05bc0b1808900b2355205ecdfd007e1ac439180c90ec20f5c27e80ff0cb6197c6e38d370e1a225c1858d61017a37c21ebc65b0cb2197c3b085771b8e34dc38688970616358405e830982be37c2064cdfd08f2)))) (q (q (ReplayFast.packedGroup 6 0x1e743cb91c0adaf1e6c8f156d58f361cbc3f6562fa1fa46b4b1756d38ad642b298ec08d00b64c7441556d1860a0c92b67c76b120a24fc2dd94c4ad9b05f42948172ad97012cb3956c9877645fab63cfb920520df479556c58d061a1c3d956c3a2d60ae2b0cc6910d361eccb0c54ab850252aab60c68b0d261bdab5fc6890d221bdab5ed4ad0ded567e032959ead771a2c34986f8ad730c74a5b56b78d161a4c140827f0dee0bf2930c5e724c15ad6376808ea7c3014c9f056b388b2115c88c80470d6e0c0ab58c7a90f920ffc96356af8d0a1a3437c56ad87365aae02782a2a70b1ef44a590fd235a4e1497256a9895a1bfa9afc56b26bd0f8e13d827d07c55a9e0c996a585220eaaab8d57107495a8e3768f7886e306241b856a1a95a44f2b4fc6ff1ef15a762948576ad3717dc8ad933f1ba55a6625090e708b55a5e237913ea13b09fc141832489d30c0ca25909c89c7138c30284e8ad2b32c41ff8cdcad270a4419256918f3e4cc284ec30305f61b5c84e568f96860ef4621568da452484ab45c291065d4cb624f932cad1306241c8836ead0f06241f75051818610b2824d00320a21d8482456858d7e0a8ab41c46f013612da926c1c724995a0615882feacff15b4268567d80c202c2b3dc7a9188d4136801904d0ebe4142b3cc04d224559de35d86bd0b5534562f385f11a294fe623784b8a76f14fc9db4127824e05ea090c12127f159d618983f0ace71b0c1515671821a05cab37c87523ea4a72b36c4730a71590e3d49642acd70c341a35669827200a2b33c62f0a6559962f686390f224d6ab31cca901022b02b30c29b065d597e1ff9372acbb0f04216565b8bda199c49188f323ea4e7ab2cc23f021a14e26edc46b1bb5595e03280b4a6b7154421d935b0cc9595629a853908d615fab29c65d0fb643c41f85331a3c617e499854fb8d0a53eab28c27f0745593e3f6844f8bf2113ab26c79d2c970a641d556498c725432b09c0932c25591e3c387ecac8b439c1074b3187620eec5985643838e498ab20c6eb281956261fc8cb2906720ccac48c1aac7f17f42b491a0a0a73df4338905294f70d441aa8a7aac7b0ff44af85b117c54b6e11092daac7747044035639ac4e3d82b1bc35118615886b108f72a3470ff48d19631a1fa46b4b18563587fa460430991a4ac6758a47c25405927624f48d688ed0fe648ee3039404a3470eec8d1495f8f520ff4210923b118e184c4af563187fa58be9b8861325c945f61fd917d2bad58b67b1962b8ce24032b14c67120c9589e3388ffeac4b43f48d682430c264dc2b11c5f507761efa691c5f51a455886338903aac3f13a43b988f91289587625f84632bd5586e3d48cbea9571a4c14186992955586621a85870bbd585e32e85850c961f3c843561581ea03ec01453138bf606b4989533d8bce4cf2b09c125056205ec03984730aed58461b1960e9da717242ee90909d433b4c2c78ea0ac1f073c0c853fd8b924ff2b06cd5f0571582e0e98072ac130494b03c46f27e14a562e39294ac0b11bc039560387fa0fec5fc532b81565704995558987f25622b00c4b9096657fe35b9122abfb18041078211015e0f22578c5590aaa150457854658b0218f447549b7936e26e4014526f936226b401451fb8dd651922d6c741011e1dc42d691fb1275023e3d4926e811b0234000808e8f771eec2d787c0a337154c375919aabf71ea43a087f72446539299ed33d0f81533e21c94ceabf30f149f555f787560e8c3be8372abeb04cc85d55f3938e272401455f183a6026410755ef815e0f141065503881a540aaf6c12d0ad64db2af5c7a90f921d049dc55e98f5e0dbaaf3c5fd0ad219caaf2c3fb1759578e09687530a6d57868f18dd30f0e10e43e090ef090d577e3a085410edd57762b686730b8e172c299862f04a5576e31e9494abb31a4c14082830d321d541a3558987f63042870d0e12b114a762fa929ca94f1794a53543f8bea50fa296c61b0a594cd62f69334a33717948cd490b8bca242a97dc5eb25f537f61e08dfc9b8b0f1c6e24d5f8502357aadbc6b5111956c616c95b0ab6b0754adb4583870e56d20c1c5830305131621884c490a310c44284dcb8d82372aaaec6d122790a360e8955c82130344084427784ee0a32223c039088d573e0e895ce9ba717dc6e954b7874252da93cc5f924f1575e3e483fb26e157561b291eaa4031d04aa087f4a35706948d548bf87ba22fc45e887912c64802ae9d1c90485549629b853508e65492ae8c6630ab624944a08772ab9f097c903513f8b0a44faae6c54508c61462ae5c6330a5b036429655c980ce125423b50c5897e4312ae3c2270cbe1f543268632ab8b09740e88215236e48aaae1c17d02e604b42bb55b9886610d434886890bf256e2ae0c6910d121be2973c433086e4b9aadfc5f70c86475aadec437086a15b40968532ab7710cc21a86910d1217f42ba95b9896212cc05686f8ab6715c470c559fa08e407c1628fe6aacb07bc2ef54bd821a01d40b954a18dd6266aa48c639292151fe3f28326a6f310cc21b85870c964de48eb4e11880a08b248ace671c2224547d382d31cd94cae21984350c0212da976d50121994806110918587fe1fcc896c5bf048138863ea86329c3718e429f84bf2942313270cc433086a02ac30084b29c23399c73c8fb105823f5a706c63710ce) (q (ReplayFast.packedGroup 6 0x17b448d908f0cce2c1431c879f23c22c02b24c92b11a25cac59c55e38dda0d443b855b988d6578a4dacb312eae5dec40885ed0faa103cbdb96491236423c3358ba90a7656e42a589b5100e2e945d385d9267526d693c87530e921d3c5e589b50d3a1e548f057b7877617b40e3891f1242248c87e918723ea07a403a97b70bda0eec49188f323ea4a7c0c997bd1752067c5cb57bd881e1f5493c864b0bf2478c2d387870f2a10cc3de87a5100e4704bddc28505060faabbdcb312eae2044bbd96491236423c5d4879f2f7347845d2577b877617b40e3891f1242248c87e918723ea4a7c0f4819300ea13fcbdc946b2ef62e94ba78b92aef7071c1dd946b135626bc2f691f503d201d494f840f027e2e4c18690b326be08645d3823f021a016408a834b032e1cdc37683512ef55ee60e38ba92f6f086c31d9754aeaf0eec8bf97570776071cbdb9473173d5ede5cc972525455d5e1dd917f2eae592448d908f17662ed43cf91e0aeaf0eec2f6892323ea4a7c0c984ff2ead5d3e2b8974eaeaf0eec0e38b9f28d632ba92bc79f24ad2d8608691da9663331c59e8b611662071cbdb8ba296c32d8459e81c707765d5ca358ba2aeaf5ee41dd81c71746086c48d92a312a2247c49183f7032643f48fa823f03d2043403a8811198a1f543cf864b0b5642a48f186bd0b92201cbab84f70a0605d2babc4332baa5d5c22d57b9877645fc65457b7a8e6320a5b0c5ed0bea2d82bdac07503260832bd9c3ad0f7d5ec649097afa30e4b2a244c4630a7a1222bd6c34b2f5701ac15c57a9a62600a235dc6bd0d76475a84ac1932595079e0f3909525594636994918ca68358bc9728859121221d49a081e2af4f01240dd4907920e21ec11f57a5861e4972bd1d1cd253d5e86148952eaf3f24242c851998ace46629a4c17902e614ec2b3857100ea32e49a48cb4af3b5854192579b838e51ac65d579996aa21746284d138ab6152c689579791e61ee2ba9c3b32ea55e56a888172af271bac3dd579188aa14228b0c06d22c1242e2a9890aaf1f0184014578d87722e12bc5c41f238e08d2bc4c0e9087624e2bc3c21b127145de8bb91d0af0b050c11a5239a472575aa59d4b326e158461149610af0700a4b0a9781823e05cabbfc0a303620832bbec57322055dee2a08771127624fc47e88f3250216ecb11577986b20f72bbbc0f702e95dd61fc958ea1ff43fc12148bf844222fabb9c8f30f0e4e72bb8c40f2e655dbe3448028aedb131c2b3850caed71a94147576983265222bb3c40f17595d96468841eaec7103ca6f5761821a05eabafd08709a15d763768f82aeb7546c082445188a2439ca8d917100a947268e48240a7f714f49fd53aba7561382bacd1c128215d5e00991c0ae83247cba083ecaeab08d4919823eaea71bc43dd575181fe142aba7c0ff02f95d360c99460ae970d5408995d2ae93159433957478aea440aba2c5ff0ce5114e22995bea76b4ed4491574389920c6439057418c12199ab9fc6eb19515cf64688910acff15ccb3f573b8eca1eea9cec5b1273949de3c7835524ed5ce629285deae6f0d547b148ad86c222b418556f587764a7aa62c5bf298957862f886430bee1f04af05421822612fca108234abc357844349234a82719040748355046a471c211478f8dd617c447987c10b76484a0d0c1a10b625bd2365c193041d0686320821b07621ea41fe94132dea426c8d2878b0f1e072c0e688c71192232c3e391ad230e23cc3fb8233046a1efc36581a12e6d18f62a9863cae6f039499749598bce1e444ac5735a7c212dab99c30d2a61256610d8958ae630ec4644572f87620eec596572d877246e2b95c3f908395ca61fc909aae4f0eccb82572587f231fa2d6c4bf06a216b2627c6ed0dd6313a554caa9097e5c8e1a886ed0b595c8621d971e8c7b18f421d86eb121d5c7e2f3863d0b214f4e3ed840f28224f4c1f8571d83a65a5ab8dd6530c655c662de8240ae2f0ee462252db86a21bb41dc92daae2b1af422b490f8be2243ab89c46b0ad65802a09c3fd0f5258d420e85b12826232ab88c79d0f2e1a72b87c7870e4642a2b81c5f10c7a10ec2c887b7090d5bce1d8822107f25bcc2d89180ade70fe411083b121364604b8188caa8bf11ac2b485fd28be12c436096f30fd9509e2f39426ae1b1ea411083ff0f925ac49b8896312ca22f447987b906f60f72b85c81910715c261d8923cae0f1b943c387b8ae03154c95356fbae022d6295ec327064a1c8c95e530ba2325bec22d490f8b22243c86490ed129a4c2ab82c6ed0f75594e3ed965307e21c7e38f84d0a17b150c85e570391e64e72b80c43b1f19456e2fb915aadff17f4235856909655bf614883cea29710d48a5561f8c7a10ecb0f447d88fa1702b7dc6bd064d5be61da8c80a92b1f541f890b306321cd2485c63d0dd6525448590c90b76253490956f78bee546cb4d56f58f5258d2a2fc56908d617f4a2f963eade71af435984b0a79720dc41647c191e623943e093cb090d4e163758772a2bb0eec2fa87a907fa4e1287fd0ff02b13e367c6915d1f21239e69188e710bd16ce2d988eaade323ac43956ef8ada53f2b76c5f501021bac0f491690f755bae2b69102add31bac67d56e78d661bdab72c4bf28c95b8e1fe8cdcadc30d4462256dfad9232c2444c4bb00b62222b6ec3f919615b6e3c3943eadb3) (ReplayFast.packedGroup 6 0x23cc4729489174e4bec24392310b1e16b2bc0ca29173e2bec2f88d7b21fa247cbb6c55b0cd545a68b49212aeab0eec57d54b3929652cc4aa572b834211e437f86eb1f055c663758bc8a5b31bac96c563183264742a62c5a7267e478a963c5512e05315e11083f918ad493e2ad822107f23164aca523188c6565448f88fd27ad316648f892321fa23cc92782408f2708fc3c9848c97932f2420e4c57a1362f268c094c511952d863d492c69457193407f87332ed928a61fc8b9e936b1ea4b18894b242511f61dd81c70be2195c3d4963107fa0fb44a5885925ca18343df916f08fa21d23c9c07516c116b62f8855b2b2a248c47988e50f7e16ec3d38487091a00cc3c941a1936a28a432395ab101243ac5e485ad19925f446608a2b144e068464145ad936a28a42ff88090c8e43ac2d680a91792086c1e295f9042a064c0e18cc90f520ff412083ed10e6181c9184bc99452191c8758ba28b5b28a432389b50bfe19cc2b6853b21d62024ad585ad0436315c1dc95ab1012191c87585ff0ce614ec2b685ad0436315c32390eb10122f2262bcc5d18b2315c3d483fd0e821fdc4b38969120621e4b8c928097935f2c66445ad97922e248fd8bc3178a0ee42d64a2994522042b08c02922f7047c84381729da706acb084a299da626d4514917b2eaa5f5ca2897c32fba29145209780a8a3103cb959450afaf3b4cbeb57dd99b25f664ac8c8aafaf31141a88f62af9f192c2c2865d0faa44dc01486332c2e03640b957818156192c98997db2f015f0e05597c2aeab2eac769ced3102124ce0c98932a7a717b4bec4ed3936a28a49e98ed2a8a30f147b953d3923624848c3891f21fa18ecba6821b0c0202ac98ec20f03865d5291fc30d06893b4e4da917b14525f5c91f97dd1ee645ec4da8a292fae48fc20793d31da60124027948117253b4e4da917b14520f2420782bb0c0202ac0ed813f1da64a54a08931d05de0d0425b804d02e54f4e3ea93d3037e061cb4353d38c021f5484895f1039e26c4bef523f815648fc1d6978d245e26b44d8977f0bba074c0e7913727a548fe7b980ab078a4cac207923f03624ffca0887370ea62e145d48ba706a21bb4847854b2f9d48fe1e2865d0c021f5420797e1035607c41c8839f07de48fc1f5862b045642a414183192296177c3d89227227a5142bf0c40f0c025844af897df935a49bc89b9382afaf26d490a97d72fbb0ec45cb57d7936a28a432597db01564c4cbeb922f03a626b44d897818052585cbc057d7945226d48bd92150c965f6cbeb83c8afb718040d98450afaf17b4055840f26be26b44d88ba70a9619ac49188f32f7a07c45c99609226e42ca514ca29198d5d6691a91e2945326d4beb80a914522e8c6648c3d07fa0ee4bac57d9918e233ca59d1ad23aa52cabebc9b514522e8c48d891f19920ff4b12810d123624848c39759075a08340c997d5a3b22ab2bacd1b3123528a64da8a292eb22e8c641895919895d66bac95f90dfe30f437683511ed128a6514975983265f52514c9b5242a17ec325917b23c63b4c2d387950f3610cc5d18c83145249f41fb9758afab51845d157c383a658228edc17302fa043429d851aa2f726d4be191db196208840558bab2faa0eb4be9922f041a48540e1819319b2467c31f917aafab0fe41108601230210740e188c91196083c8c388f3032647449ce863f0c821e1c66c91e1199d5ee6464963ba30e4a328edd7c3102226d4055963b04420fe4bea91db2de65ca493e87870f2225245d486392f71476e2f691db0c762e5a8edc3f90442199c48f892121fa461c1218b97021a476abeac5ed242a5f541d6922f0386467c87e891f1236423c5d457d5aeea0fe41108ba90c6e5f32b1dc7cf136a1804bea8375173e286450e927d12b251841fb8caf032649e432591e31da61e54b1d57d5936a02acbea8cab2e9e31aabeac9b518fe180405597d5032651845cf57d58bda18e4333891f21fa1f3cafc93ff041e070cbea824104362e7abeac5ed0c72199c492894107ee201c61c87370aaa578abe9c3b1191556261fe9588af970d44376963caf875f2cbe197d18762320abe7d57b0ee15f2ebe589b4af9b252420e57cbaf865f2cafc81931746518466357cb877230f2be1ccc70bda32a4bba8ba2936b5f0c4da86472f9343ac59e57c38776071c4da864721d65f0c5d197c784364602be2c79f22b55f0e32390eb07fa5f064048cc8af7f1e1c8ad57b783464cba598c7611eed26d64da8b4516620eecb244b31936a2cc45a24e1b85360c92598cb31136a071c2fa83bb1c365b8c66e8bab2c62086c42c90a3243a064c27f8cd8adbf0b1c0454e1b87762cc44da8e1b17563dcc63b9763072213fc78c819d19b1386e4da96df168926d670d89b52f6e59261e58f72a63b393c98e8f529c3759244da8e1b16615deeb87876c9c3720442078e1b2e573df4a4ac4191ec5386eb95892111da52545a18f73079e02b49af8b41164a0c34bd082912e9e1c8c1928b3f01c2386aa4ac40f0f3e49e432585f909fe47848eb90a92baa06bc0db843308721c8ca4a862f04562bec4c88b3f0c76470492e914b0aaa137c09284bf0a722d02b24c9b51662592459c977b2f6f0ec4596577b8bda5dd457d5757821a42d2b24d72b1242461c48f90fd2c922ce411083f90486043487b8afb015a476e31d91daae57))) (q (ReplayFast.packedGroup 6 0x79e3c985ad1012071c32390eb034217dc92781e71a0a1ea498f8ce1193e326464b4c9f8bea0ed40cd9169253d079e92785ad0bee202432390eb251e079c64cc79f2b7e42a435e91de83cf06840e385f5220615b43c9864721d6079c64c96e91a120ed40cd87a9253e339c69141e78cae06840e385f522061e4c29d86eb03ce49cc64f41e78bea071c0f3528fa20615b440485f5038e068432b928f2c3633e465f528f9a124c7c67141e7876a066c94f81e719cf01d467352738f5233e2927c5ad0c8e43ac91bc1a1196948ce0d08b3a8b5b06842d68b3aa31b064c11845ad8b5a204261ac19309fd16b62fa81c70f26086c0d085ad186a46346818d0b033a10ecaed89391212244407090fd105208fca5e81e2a31b06848c651f3834232f261ac1a1197a071c9028921230e519c0d092cb190230d41d6917b8c96064cb484c35a40a248c0e3895103262eda2d6c5ad0f26068461a8cbd038e1e4c10d81a1240a247c49090fd230e08fc0868cb5015a45ecbea4c35834230d465e4ce78c82086c42c885b21fa461c11f9233046130d667381a1196a30d4b7c81c7240a248c47985f512a2064cbde4c35a40a24848c38c3499cf06846738cbd231b48144909187259645ee0ce8cba99cf068465e81a119ce48144909187196a320461ac63b043648d427f46cb8f0e513a2d6c1c70f26086c0d085ad186a18ec365885d2f32314c0ce934a986b1bac2fa917a8d97192c2fa92050ab6463449192b5075a5a4436545ad8f26086c0d085ad038e086c65e9205124623cc8c694671869463691b9204a2f7315468192ef077a02142a985bb251d16b62d68c551a06342c37683bd0c8206748c6514189aa51922d6c5ad2f35339e2fa81c7076a066ca39929f1a06339c42d8641230e482261accb50bf2192c27f91e32db630d26e5c64d0ae202b48f084490f2a12d4379938b289533e62a9918f0e8212fc2318901277218342e04ce5a3c616ac2fc911898af343498f8ce4979318dc0cf87912cb52e563d293cc92bb156c2aa8cf8921b448c93988538d7a448a3e0ccb5254e32ea3c9c1a117411b2e1da83bd186916b648b8c3a8343068437588530f8216b410d972b0be21e4c36586472b5617fc339853b0ada24341fe8bc907623214a178c86921b086c6468cd119ae0ec44ac864108c6578466d47938b5a068437588532e561f04054821b0be211e432e87cf101224343c98bc9148a2904bee96dd0b0a192c2fd931322f625745ca819303665f3ca8c812501c205ec117853b0f1e21a25cac5fb2812169c22a80288d9702a410d890d172a460420e81c30b7e233c8ea891b2fba33742fd86cb15f92e5610d83fd2dc6323431d891b28c2256448f89210326336c87e91870bf64c7257ed1a515f35ee420e4a29809e06fa486c3ad07624facba68c8a90a7068437588532e561f04afc81ab078a5dfc6b680a908f25adc40886470bfe08542e881d3121a1f547c196bf2c21243611d95891451214e0d087c1101216b4b9595f90326485410d85f128c2336431f823310ca21a487e890d2bb6333c404945101525b74121810d136a31da3e0c85307620eec59681a108f25cac42986eb07760eb43e08f832d7e5b0459282912f4252046d587e52c2a37ac0c483aa8f831f044299495047628a620a8f7c90a71f042d6821b2e5606842f8971907fa2d1c23c86eb10a6086c2f881c715f2066c94f948910be20a443a886921da255c11f822f1452484a57cc3fd1919214e1fe83f72b123dcc7c182ef18f25e8418696e70da20d1a3e0c80903421bac2d6821b2e560aec2f8813f15f20ec41dd87c1131e264c31d891b0ab6247c490892321fa461c47988e5292a46f41208243091a121c2df81cd039600cc3dc8087105620b44098853017e45045564af983421bac2d6821b0be22f240d085ad0f261bacb9584792dba59241fb8afd28221ec457c4afd8e9e2be663b8f832dce5e82514c10d01c216ec0b9817900ea47ca302c6050a311e4e375821b0be218ec48d855b2422247c49089230b7e16ec87e918711ca1e4a3e0c3bb168916b60d085ad0f825d9c51486472b5617fc339853b0ada2eb45d2942f174d28a63e08baa92bb02a498985fb0c962024ae1951b2f9e074cb0947c18b5a5cac0d086610f820eb41d8881112ba17c4bb6891f21fa4fac0c980a914522e5c5cf921504422ea41218b93269604345d289b581fe05ca3e0c5ad034217c44da86eb2422156cbb685bb124623cc3e092fb0f222ea24dac5ad2e5606842f892112eda16fc3d4891f21fa467c5d68b9f12bb51445cb47c18be2192c2fd87c08f4f01446e545adaeaa2bec0d085ad136a2eb22d6c1a10b5a2be457e880915f62eac375855b2b2a248ca44855b2b2a248c0c98bb711e64bec90885bb0dd617c447284870b1e1ab4217892512821e9c3d587a507a6103ca0887370ed625745ca830d1eb92ede2ad85f12f012be61d883bb15f12bf62f88bb715fa2be43758c56976f45fc9278809176d493e2f897c315fa1bac92757c38be2071c37592110ab616ecaca891f124643f447988e52912467c97d84870326163c5da97818c964ad22d6c1a12eaa16b4bb3c809175531665d4843b174916b6bc08afb06ea1fbc2f885ad0dd6156caca8b932ece316410c90b28b5b17c41fb86eb2422156c3d285bb2b2a504449187370ea6) (q (ReplayFast.packedGroup 6 0x433a9c1c0750425494e32d925288ab11542d35365889233229a4c73708c24f8a9a0c11327a14cdea8f91e10326538a98ec5ed0dd65db42ad89232ed24ad297dc1332cd148b62ec80729e3b3c7491652ef8ea6334a975c7230ed548b62a693cea41f0ef48dc51fd80ea37f2877c08126c93c762de851e9a030d4c0418e78993b020c2464793898e158ca0547478d3a436c90741e7897e068608993d881fb068407e81e72b56340423c8f1d23fa01d40548793193a315437883b30e8e07fc054969e8e8f56ac62a83b30de22efc3a38d0b14c71e44942922d0f751d1ead58c550de22984531864d0bf647942d387870f2a1e6c21c90ef08c2118c683856726761d1c408479381fa1e4c8fe524f8a8a4ed4acc50ef8be21eec877848aa3fb079c0d080fd2b5632f48fe8f1d034232045d084f3197547f60d08ba1034234042f880fd23fa493c0c9855b252b18ecbd88664a49f4fac1d6855b249e18ec5d0524f8be219945db8922a3fb3c7468080fd03420f24106819323fa2e8291bc791189a460cba94f1d81fa079cad581a1197a03f478e8793815201d40f38d010be211e40d087930dfe1bac31d8667124623942ad8f91255a159c65c4f1d81fa079cad581a1197a03f490a8d010be206843c9821b0c76199c4908923230e23cc47292350be211e4afc820d0dfe0eb437587bf0f7616ec65d855b1e3a121a8fec5f123f945a637595d0a19718eca0a8aac9f1b50942ca4d0181fa079cad581a1197a34040f392370ae203f40d085ed1742086c31d8667123e248487e9187212a02acafe81c32ec208fa680c1e701fa56ac0d08cbd0f26086c07e92370156079c2b881a10bda18ec333891f124243f48c38d0103262ab40708175021a08fc0e185bf22d248ba680c0ab0c02315c2b895b32bf257c41079295038612e4259823f2d7611340869777005133ee2a58cfa90bf0f14bbf41e781fa068432b81e71f1a217c2f890cb1a06340432385ff101219cc2c08d050a7615b43d48cff08c61d04b209388a19703f486585ff10be202432386730a7615b40d0924ea3b71e4431e485f8342476c323885ea41b17440e9920c9f1b068465b8f8d034203f486591030ada440c29d88090bf6493e65f942f197147ce15387370691432e0f391f29f1b068432591db10bf43ac65a41e7834232dc97781e70cc2476c0d09665197513ce865908e83cf068465b80fd0c9619848ed84f30bda06842a886390cca2484491918711e64bac977885f2c362e8410d81e70dca06847c687d52c3603f405493130bf6192c2c285ed2a8a493c3c387bd144a0eb49f582150366175c0e9961090bf17b431c866123b6154433292ef0342248c4798921230e247c47e90fd0f9e2e8410d86eb10be079a977c1a10cc213cc64052eb924623cc49091870bf63204975878723c6064c9658ba0a5d75d4c61d528f8e824f0c9405273a95a1be28edd1db1021493e325909523c5476e0d08cbd01fa06848ed80ab1969476e0d091db196d48ce2f686370f22528cb9351fd8c76505a8edc5ed09e6068431c923323b632d48fe86671242461c9278193155a03840be853b24e547f627981a10aaa493c0c991fd177949ce64093351975493e2f686390aaa199407e81a127d657f41d6892311e624848648c8119761e44b8f94cf0f75476e0d092330c7217b465a924f03261e4c10d8667123e248487e88fd230e2ab4070817d02e615ac086823f0b7a32e425f91daa49f03f432585fb0c7217b43e781a127d6478c1d687871742086c333891f124643f447e88f310be1ef2919c0fd09e60f2410681930c7217b40d09417174147f699a8b9a89e706842798cbc8f8317249ef44f38f2618ec27985f10cce248c47288f308f203f490a81a1197632dc9a5843b0aa2064cafc8c3b0de2123c3e080750b765ecc1064f1d8b1e3c728c7c6e50ed513ce2798810a2d30eb41e291b918753e3665f91bb194d13ce3c984f3246d326689b9383005113ce0d084f31979315e0e781ab041d13ce07e87cf043606842f6863b0cce247c49090fd11fa461c42f84f3034230ec0d08a21144a17b4333891f21fa03f405591b9075a31b491781c303a6073c11f96152ce1217e3d285bf0b76090465b83f7100e1cdc3a993d7197113ce84a95f883cf1efc3dc8387046503f69198c9903ce15cc88188090c9a43ac3c985f5038e086c0d08cb518ae1f5465d863f033a586c9778c3b0dd603f48548787284a348a07eca21144a47f42e186590bea071c07e80750126027c0f1913710b2217c27990fd21da4cdc9a440fda3fa170c2b9865902f605f409280fd226e13ca62bc1a10f2632640f3864d21d620242b99103196a071c10d8c570c7e067465f8d450f5216042fa81c70cae4d02691c19d0b2933e6070822e99cf06749654c9f8e6e489c4034c99834232f40d081e70f2617d40e3821b0c76481448f8921124643f48c388e5047e043411a80e126912d4e39980ff2d1516b600980250371079e0d085ad0c8e43ac0f38b5516a6154c375880916b632645ab856d22065bea64cc7a90be21bac2a984bf08c61d048c789052772240439187c311e6591c3dc41e7834232dc0d087930b5a191c875880903ce32d42fa81c70cae154c3758c990f5233e465c856d1f1a10ec65d4c998aa6343421d8dd91f1a15b46844c978bea0ef437692eb2439) (ReplayFast.packedGroup 6 0x185cba78193075a17b4a0b89f1122a447c25a853b0dda2dc24f8d67b17ce2f94a4b8bdc8c2f099c91783c30156180410787eb0d0e5d3c093971303260eb437286b90d661ad40df861713e2125c0bd817d021a0384a97880b084e53d46158b6f0c762dc6a4797e5291e4cd4a494b6f97222df45b8923316dd2e465c885ed176a5ac45cc4bb58bda4cd4b588bb497232e445ed9233173930ae6158c5f2fe130ae2a585551855317e86585b126a927c6300858b0bbe202caa446178c46185c3f647eb84ce48bc1e183ad0156180410781272e9e52d415187eb08da12dc25986e50dae14ec6e294ad0cba34844f886370c72317a6e2c58b037d27c6b3d948e8fd7099c91783c301565d3c300820f024e52d40df801f0b16061c0c487eb00320ae415180e104ce02acba78601041e049ca5a81930df2245425a816304a62e142f690cb17bd1fae151826701565d3c30081272e264cac4d2832f2cda1be438b84b709a21a742ec85d30fa21e143f58632934b049c13380ab2e9e18043458693002600944f89123134a0f0c4e181bf041d270e05586f92a01269605586f925d9049e055812713e2099cba389a5138527c613f8281078e0bea4e1c27f05021a4c34589f10df224524d2d7d5024e09fc14086930d16099c05589a5078e1be448a89de934b09fc14086930d161804866820d05f6176c0c986f90972245429d89c3252a2692093c26701564c4c3008127265637141e397651c2134ce69982769c23008c2168e1126f1049e13380ab26265d3cbf580fb01ea58548a595f103a648bc1e392790c965f9c86a80ab04ce585409381d3245e03ec07a914b2a22582c6af92d70fda1ca4190880b084e1d541a5548f8bda523abf8cba70a7e2e929aac21b26aa2ab2093c56b024d5fbe31d8aad230e24843345551843617b431d9550a52b17b494a57ed8bda4d62bf5c0ab04ce05cc989864b2fb65442bf4cd212d422452bf3c0ab0c0212cc25b81630df21b5cb05521b84ce02ac90d555f84ca43aa7a7d2ab02b3557c0ac4f4b9e9e3d2a14fd68506560a7abf2c7a919195f8e2f686eb0cc6460e8c187b8aedf09fcbb782a2afc30114befc6b905455f762c58585037d53260e8825f299159162fd81b32c895f5e3be836cafab0744a8457cf83a246dc129817b044648aab55c3a12d555f0e02c802d02820222bdfc6a30976110c46b888aaf7b081405857b9af720cdc19257b9809e5a1419b832aaf67053472757b1a4ba456ab8dc411044e1f6c32e971aaf3716c42de848ca14f089c3ed90a723d107762f985bd03ba1232933c5fb24cd11462fc8450a2270b148895799a05e3f141bb9042af0317b4335577f91fa46b428e57778bea0eec3de576983265efabb3c39d2ce53de67d58fbb05923e827a5cf411e860b7c7a54f4f9e9e0b541688f789e9f3da416c8f609e2b3d3c78a858f1e8d50ae8b5942aaecb074412f90cc834323f487e81a0a55718e42ab8668a5074aac94155dd830e06e2a0ec0af2c7d1fe620b80fc8a3b147c28e85bb270d148609595dd04ca186c30f85330bb6094a122c245048616f42df86110c26148491187f8920f12fc2a181130c8203a410d823f120e21cc43b88ed10965072bb0c1d104c20962baac011001a0dbc34782b8aea701a403685df04060f2aba6c2232b895d061aa927128f15cae0ce90a2ae4f071ca33571f8c76199ab8cc19303be4deab2cc22107f2090ab24c1c30bb65962961c1392c9133ce11087c9258619aa671cce307fe0fe46844ce399c60ff467956fb869e516a95fd2bf1af5554eaa983caac0f026cb035609815a5822b7cc3af22fd20ceac48832abbb0994aee452d8c5e14b2a54c5e329514f362f193cc9a2b17b468a55db8bca576aaf8c6012be156d611195b4a81b17c4a0654078be2501a1ebc28107ad50be2a0942ea7cf153c9f352b58be24ad2acdc63f2b3549162f89244a73f17d49cf48df8312237a6ecc5411bb15ba62648720a7830d4c377815b091a04348c2c4610b764f0429c5079844246b487e87c9230941de1fe8741225941d683c90770eae41d2b73c3fd19b5241e08989070a395b8e21c8723299d5b063a996909e3b044c2a696c10cd20fdc48f880721fa23f439b8f1cadbb5d9449552b1a56212328c9c3fd23254ce62a69338adb71574aca56c18a9a19a499c891ead3f1d4429c51f9a3f219aab48c40f282144b687e91ad0fea1fdc309912cace31cdca12566d86565a14192566988e257d28fbd1f703c5596e21b84330a1d3a7674e814d1e0559462c5858906dd112e2b8844aa4031fdc2dd9200ac970c5c06f5649898e59b267dc55b19f5591e1e0964aac8354440bb533991fa43f40898245048616f499c5613adf22ceaa59c5ed296536fe6df81c70bda1ea4b179740ab7315acadc47358d7e0a4439a5389878a4e223a2c1150e8a4cbab08c6d90f65376e2b58ddaa34f1b948d3490d809a2432992c43b264957863009501042551762c3945caba307e418055c387725c12accc5610cd5500e2ad9402aa3311d42ef4adb8ab6158456d54fd8dd61daaa67c50f0a16131c2be54bd8b121e8aa51c2852ca1514604c90cea84b04b42b39415898e14d29f1c7330fd94f7ea7e8028a7b3142c28685a327894f460e38df8a79f0eec59c53cd8c6e16429e1c58b0b120dca9dad3e527170ac4b055389815e))))) (q (q (q (ReplayFast.packedGroup 6 0x4dfac36d3470bbd61ae0548172b0d3118c2a4851eaf735ee462651b587ee46d28e4c21b2392107c2df88c7119246b48c3928d0fe54e1e9c395ccb0cf067495b58658cc22042c31c63b23a161860869358b0bf01640e481e2b0bb04a497a951b21ce05cac2dc26308590fa688c9433065d0f9e1f383e89a4718fc6914df987764e746fc528783360ebc943822f10d2461c8fa88c903c2054c211528782a2053c211928703c160ce4a6895512ae461c43088d103360ebc117983303c150e607481e7108e50e2c2cc1b708a1615e10d94c2b0ab005c08258538c7e067411850bd8c8203a485e5851a59e19929bdd37b032607840f187b703b9613e3258632b09b21948c391ad12421fcc2d78666b097205c420811ab0930744206937eb08f01d486746158b021852c22c6470ce5610e0518212a46b48d4a8f584187d60fc411495a0b07f1ccc195583d8326495296fd2df123534860e8825d236e3484915415982b219a2c1dc42302b60eb49c140bb821a050c05d825aa843086c0748543284160e60f38864b06f02a410958358e425c42c19c14d084560c621d901a92bf071c1dd895eb05f1c6c268582d8252540a9f9c64d0e664fcaa5fc64d297d60ae27c908ca4e71ae493956ab8d865aaac14c39523a5609e2ef849b0429609611387db08220fc248cd121112a440433d8918a50712fc941851a9e273c4c78784831c89608e3d487f69c6b00cc71a58218c921124283581f882604ec403862d0c6214e42ed825ab03b0f14c0dc0af219960669fa833729e94b4e9698666b02f1e441da9260b02b0c0c180829705623262894c6ed225146ce8d99204b02705040f158118a9e023ac07c19322b560360678104b0171b34384912e87eb0a1414183f4b013137c3ab8486b00f200c1a4580586a62b72c01d63718d9600675281411c955d7ebaf8632893312640338476afff0a041418348a41b073c906577baef61ee29e9d3d3083d5ff687186fea1275ff484990630eae4192bfed06720da1d8c83744c58462495407184c4aff708941294887807e221c2215043a0863caa97ed2fd06f60e147db52fd9f720dfc8145043a5fa410abfcc099014a59d601491372ce94a9631f92a4afef193439990a8afeb0bbc6ae57f3841207d42ef57f18f525f8aba4c6452e915fae2158f62ada30384b6857e9844e5fa2be5c3b92f954d869b0869cafd3103485957e78aca5052bdcd77f123d4d4e2f693532bad5db62f5855b0ee625148ea976caecb074c04c90cc99e733cc83c891ea8ab5154403574f877648f2932c19b075e4992ba3c81f113947161fe912d2389493e2f58463249d5c4e87394c4acf703e40808028a4070954901825aa88710bca2156799efa52547b9512fa25e2462b3bd6770b56478c28185f92779369e2c385890c4e18a46d355fb9e323e241c38f7280771c2401d4d8d8b9653926c5cd8d1b16177a7aecf7d07aa3d72aa8c6b72cf154bebaa82a2a9cb44e415c806f0bbd530620294dea51f129c9475497863e35d2817cf451ec60af47a94fc5a05e3c7c7e283811f6d40be8178f2906fe3cca817c38906fa40baa3fc1451d49505e00b800f01614de63bc878107514dae10584af01714d563ba83609a6700cc6998088a5db423463e84b2a51f1adc37e52218be648828a2c601229600a404c84b29c231024a604dc583a20854ae28d2182ce317e111825283cf23f487e821b03cd14862b6852097bb02ac30086490892547c2b897db096606b48a580f726d52f3610696992205069e0c081a696df11b425b49c387324212093c127179a2dbc21394de934b003400c81bf2be1049e5e68b6f078e4cac1e189a5024e099c055860117ba317c10781cf06de1a1c34789c3223e520262fc267024e26945b783c3078e4cac5ee8bcd031206fc027948097bb03ec8a28bdc979b2dbc30b8bcd078630ae4078c8a97b715049474bcd84ce26945b783c726562f345ee819301565d3c093861717b6203c6674bdd81561804af8820f039e58525edc3ad101e202ca45949719b12f36bea80ab04ce05f42b585750a7605cc08686172e9e202c607969519aa333cafd8cdc976b061c1164b6f934a099c05590cd041a073c0e98b6f265658540b9951103625ee4ad14b99880a10b25b7c12716de099c05590cd03a6073c30b89a52c2a2e46add8a448c2f049c13380ab0c2e030c866820d039e2e4407d80f5037e0a4421682fb080a237c198947f07492e4630b812716df099c0558173018643340e7820d085a030c19e82fb05220a4c0df47eb8e825dfa30bc5ed04ce02acba78127134a4cac30b81d3039e58543f5817d0ad614ec0b9810d03a2070c332891f11fa2dbcaa8810d18163024a72874116e3202c6084b6f821a2e9c5d294e50e8227c64058bac8fd718dc31c863b1799185e13380ab0c02083c30b80fb009e0cbc30080ab04ce48bc30b800d041e01444f880fb02fa14ec027819307860eb409387eb0c762dbc372880b16e12dbe055860104ce083c30b8051096e11b42ec922f009e03ec00883c32656269484b87d129020dac3f2878493e344e415c86d7096d1fae1d683c3170a5fa473386290c5659444058427051a0fbc5b746178c2e099c0558601024e083c0c9922f07862e5c5c292331751185ea84880b0fd61a0c133922f078602ac300820f024e06fc00c82b90c76) (q (ReplayFast.packedGroup 6 0x8c4e0822d1ada54aac54c96d137960260898f10a46325b491854cd88265332918ca45043e193451a85451c1a0384b2d873313f5420612e94cc9427152c626892311ca248447686370bd6118c25f843b301248c2508c3bb14264c74508496d901225b27cdd0810ce23e6aa50c433002a009c6e995bf139f1e7c0dc496d8d2e1a443aa96bf144a28d4c5a89a30e8225b44e7974f294241b24e7c26930f662a44e749a39346276c1fc96c92e96267cc3d8984b16b289434b86910eaa5afc51a98b50e8225b41328f86b16b29bc3758a350a8e5afcc58d8b120c562ce0e89618b16319c47c1496dabae259c4a0890312ca23943a087a90ca65d3cc5884630a8e1bac956907f1c3a25b43368671281962c61fd897f06aa48e2776cf991dda1d040898984b1471f3cc45589f882604a41a558998c96169abbec2652ef95e662198015086e008c322856f02071424283873302054ab62a785f10dd6118c956535b8bc64d6a9dbc91f276d4bf697e9798a7db4fb4a1649a38442087c4d14d2b8226626241ac0ef106a34aac2bc3fb0fe5605e00a802700460074af948ad930a386453747f38f921d043fa47ad923e46b445d821f07f60f741ef87f50fe6030438687ad115949fe1db927eafc300540138023003a49babdcc21b239e4a7abd1c5fb0b4d5e6e17b97e0aef7461cc2b52e18bd64b82460c81711815ddebd1822eaeaf192c8eb50b7838e42da000c83b108a03bc0008118ae5718ec8dc85bf12a15a361799766a7cf1c24ad653d589f20412232c46308ca4f5295dc86529854ab69f392aca1070e6c84183249c53050c714448988c610ec25f84892576146a920c1b5248146be3e49371235e53daaa0c2790d9e208aa85d50b05453e8e72f82c71f454c8e20491f184c6197c094982d29aa54248f8862b044a172c2ee94e50d1a1b7418d834aa3e3098c094982d29aa0d141a682252645479e1418281025210241a248e78c9a494a0adc54b0e825ee2083c2530c5e479a053c265305901ee3758b6080ef01ec4078c6d172607ac0838c6f11ce056c1328ab306aa17f41308b25172627dc4fd974f18d610343ea822700ee31a41f883ef0ce20c6418b836506c6512c8f8937f0bb64d1c05384b8a3e34fd419980a7052e0bfa03bc40d0bea01dc4b0813b03864dfa083cc6d02b6098459282651566041c3d488e7901231e20add89f02b62acc2908c730a8e202463c8741305a31ac1fd961d2d1a31c4ad58b2482b7627c404835518f21ea40838b2523da1474635410787761e2a03dc80f17da239c8f8813f04d62e4c0f58c6d00f631a41e28b9300f631a490a8c750bce0d5410d8647101219c463c89ff287214743d48c7318d63b4c083815b10ee608c4a5893b12d25dec43c86eb04865d5c637415b93ee27ec39b97e70f26043463796250abe211c0ad4107827e4a6c0838c710ab23b2a03dc35504360ec490f88c71192461ca618c71101231e44ff943900f658946398737021a5f9a8f8d1f111ce2acc1348b24a3e32fb46368b93077617d48f88c75101231e44ff915d2ed262228f8c3bb2e5620244ff4eada40247c2473c8e717da203c07e48e791ce2acc32385ff0ce614ec4078c6d1012627c23c8bed18f20d5437598a32c7a31cc1d683b10aca31a40838c712536485463a989b1d59239e407989f18da2fb455988e7164927fe1fe8c7893fb118c2a387412a824e023c5c0810dd6157c909895312aa43b4430979a8d43066c31f981680ef1ea4c1997770f16588c350819b077617d41aa921f0dce258446388c9119607148d6918723ea08bc94681e101c64e043a0873913fe27f403b58af87761ea457e57478f9216e498f891d230e22f447581cb039a47441ef80c703461c3cba358ad867614c2c55c2bf200122fe3e488beb1531bac7cc58a78f520ec457e58a58ce2405ab46c7a907765a34c1158978c5e141a9f2c19b25954b0ec4b92aaa17f03a495590bf045d47be0e8825d23dd056ebf392c326760434099815b005201d40d893e4a873153cc515201a35a23f43a0854f24014a0e2a19438920f044c1aa89070b7a4a0ac51c3fd0489628647884e4abd7074409482528b6757ac2d989628a3b0fec91c42458e8214740898244b13f31bc97b880f0c8e43ac0838c7117262acc63680e906aa3a92c4ec1c7120d4e8e231874102264e8ca1b5839843660e492a589bb11e4d9c106589981d23a3a152d171054942de2f98081216d50ae1dd972a928f251ca15517984364b2c8bc8240b12f42fca615747ae8e0c2a4e1c77d138562560669082b12740a48e98f2aa43b4b8c8e6d1cd24394fa613393e8b1233f7c16a8fd0b11f014422c572b843617a4b95588d840607c42ef588b8046009c116945ca8431904a1058898436428a880c05f220204644228890b10f13e49965157809a455ac42c6b72779620e1e98372b10317ec8eb5149807a4522c3fc06303ee02c2c3ec1071d51488602394329f1f3e5c2418f8e816711e405948e7838e17d41dd86eb0abe02044739220b0f709a407e587981020eec2af86eb0842232c47291f52f375e6c9105877a7ea250ac3ac85f005161ce1d79472b0e306d48ad487787fa44b228ec87b12d621dc48181130e8214722dcc96310e61f242dc919e80f70ff489691f080ef01ec03b4cf9832633e2a6cc05329b161be13a827103a2) (ReplayFast.packedGroup 6 0x28d44bc81130a9e3bac2bd84d30a9e0d540898015004e008c00e8a4524de18ec2a281588d2328d408186970d221d549238a4c8b4b040c34b869110121d542d28d6d047628d4011801d101e299c3a080fd027a25f40898eee8b4b35b451a85a5082e270407e943912dd16966b684170d2e1a443aa8661047628d400a8023003a03f409e85a52f3204144bf89851a56261a4bfd43912f1169620b80fd2d7e3bb43758a6f287225fa081c5a5133a1a5c34887551f1e16944d981031ada28d44cd874114ee19c451a8d6d020626cc2d28f8f0d2e1a443aa899b0e8229dc4e0823b002a009c70e96bf14de151c3758a3330f652844cf81bb14ea067479a4a339ada08ec51a8023003a04f4c048984933708ec4cd8a770ce228cc70e8a6e93371ea41fe943929ba25a443c87a9047620443388b911466086412092e50b7a2f6c70e899b12fe56ac5344f8f9366289270ed5bb115a09aa519c4790a8e1bacb5f907e8b4b26cc5128015004e008c00e926f1ada26cc330823b04e217b451a81031022152c335892512822484476863b081e38744fd830d1f1e5e841488b530e46520451980e10b493e3e348801d13c60ae496895e29c3b1a6c013836f2ec627ea4d9c80f148a1a5c348880b0eaa35b451a85ed13662654133854b0cd6247c87e88fd149a152c9a08978936717b440581db038e3e3c4de89b32e3e247c47e91ad149a27f451649b3ad7e194cac189c113661d043d484631d5a38742e04f8f936217b4b8f8921230e339c51e4f2f9ba60e7cadf4ead920225944fe4e5b8faa089c20b9483165538864e185a69bf306749a74d6d9ada605a6cbc1d1210135b60818227081a42cc4fd4d138bba480a679c3c727d12e4632c84370b0e191c71042458a9e0912121c21b048529ce29f86390b5e16ec33293dd250129c605590ce94db0b7c16c8e5a94d717ac9fd88fd276d2856c379502942310648444a0783264e0a4f9c741270d040e0818a1c939f03fc39994d68c2f172c18d443387fe090a081d7e1146a040c4e785ed043e18ec2a58665123e24848d6918713aa185c4f9920913e618ec21989e9046628f40c9864b101616ac3cf8a1493e7202c4cf49e98c7649a24d4c3bd2e55185e081880b0c2e28d44e7863b0bda152c332891f235a275433089a92d7e15f453786eb20c526a651a89cf0c7617b42a58665123e46b44ea8617140e24848c3821f0cc222b42bd864d0e664774b2d48ad8c0210cc21a84b1096602bcae04617946a040c4e7863b0bda152c332891f235a275413388ad0c0256cc0558617265655a41e3981b30d64f6c0e1810d2fda202c4ed48ad946a040c4e7863b0bda152c332891f235a27544058a6f139e28d431d83d3020617b42a586651246239437592e1115a19842bb864d2d7e099c21986970d221d54bea8f991b2e3da4c45875b0fc63e3a456c10304ce28d44e7863b0bda152c332891f235a275470c96bf135204fc40588ac93ab1f249cd49cf948a203c08149bd8bf20c6e3258433002a009c18d85a693731bac37689e8936f0bd4b5649a98dd63e422a2c0e10a8926361aa842092db0d3c96f41038206289400a8027004600744b689a924de17b400a80270046007410f891b0c76247c49090fd230e08cc0c9898d24924b8c4ca8a0f26564b249c495f30386467a4c6c63b043e246c49091870466064c219898d147926a60818b9112d9268e12e81d1299925c612e81d1245d25b60818a25146a25b44b88979148a5f844d385fd06aa147432c8995101262cc4d149a787764b8c8e3921e92e325b45128a3512e226e44de896f06aa10ccadf879f101226a44e083b107f63ab24b8ca3d020628944b68a35002a17e4219864b0b4e009c8eb879f0372008c4b8899d14ee268c4c289872f32098407481051d5125c61fd970924720d544b8499d901229124c3ca772f3233424b6c1030866261cbf0891b0c7624848c391d1032625b44c6c5f9313125b610f863b123624848c3823512da2b2a4c3c015004e008c00e926f0c6e087c48d8921230e08d44bc896d81c203a42a2c433086e28cca5f89fa8637273c8eb4103944a040c3258433063617ec90a91d70f0e15144b689870dd628b24c3c7bb0762283a4b6c015004e008c00e895523aa246c937454592da291218dca2512da040c32596bf086615145368a71133a26f483185770afa261c2d5879f06363cba4c3c99d07760054013819303725224465842314060d445a989f28a8b28d42f6854b0cd628d42a58921230e15140c9898d30c6261a4c6c64b07764c74c3189b28a8b248c32584330b561e1c3cf854507764ad449191f511e6192c6fc831b1365151632584330b561e7c4cd898d07622eda18dc19b1421040e4b681032ac215dcb5f8a2d08661bac83d8a33087628f2081c96d102228944b6864d0a8a29cc68989a70cbe29ac37583d30866005421b8027004600743f787cf020651744db8219123618ec4908925230e250411a831b2759269e53983d313aa0fe46798a750cba628a2a2ca2d12da289468a8a35246262a431b85450cca247c49289411ada040c8d695d7146a151432683d3086610dc375831b0a1e03fc4d3431b8d2e008c39187330ed60c6c39b989f140d040e3268433002a10dc011857d020535b6512896d146a62a42a28d150cca247c8d695d70c9a0f4c21b8587004e))) (q (ReplayFast.packedGroup 6 0x10bc35c827b1ae2382c1ca870d1bc60c2c3ba8899221624bc22186c90df711e437d507f9aea410e070832a9fcf07e46c34fdf808a0bccbde4fd782ca59f27e8c2f52fbd3e9e2c285cd0b8612dc25c84f927c128a62c2858b14513e8623c91149f3f011c4294f9b88f202e27ccc6b30df53e363688f8c9f2f1adc2594f8f8b1e137463d4033890600ca7c6c5890b0e1acca224f7980b2051c0444f4f80925f7279ac0410b0e162c066978e9e67162cbd34eed9ae2077c6984d6b9a4a077c6b54ea187722f7a688c3ad04252b9e68885590aaa2b9a688cae50ac23442295c65b0b9a14ac3194e818c4e14c22c1d0430b063c7c1c28f329cdf1ad43d1408b8e1a022a736c70d0182022e045911b061538d60c481ba9c3b3a847644e01844e51026c6c5dd1b19284620890a6806700ccbdf474d8aa6284201fc03f0e99228e01688a29bf3178c6fc4d99812e4e2a6bfc26730d535b62f498669a8b18e49ad4d2b80ea38d2691c1633055327e2f48d22973b0be49b54b918d5a452253bd5bd020514b6313852c94eb0114b464a6f8646366238fc0dd0e3d1d1697381028e871d0c3a24a698be243ba533c64b2c9d28ee30d9652946f191ca2f4a35885e4dda519c64b27b128462f393249383153c9a049b38bce3e32485c5e71215267e2a0961c933b17bc94f499b8c865bda4c3c3fd1a8925f63f8922330d125be17e820505fd252631d93ec9177155c7a748b1966e06745ce485785ea5d9a3a6c6b10e9a09da40dc04d08be140ca8994328d571aac75a47fb9f760b3c7d044558c9211523d6c7ad0ff63ebc1648fcc8ff70b0c15e901e8f5b3f9c7ea82d51f491dde3bb87ad214a0b7c16e8e6c8f5b1ddc7348fd105c23f7a3bbc7770f5a0b1c1648e7e8f5b1ddc73782cf20011dde16282cd059639e2385c7770e163de416282cd1f611dde3bb989105a20b647eb47779f423e7c16f8fa68e170af416198aa8ceb197c31985d104a9183eac2860f0eb61d7c7cb460f9ed61d5c7b445c18c02029410745b590320aa22a6c05f28b20a2228aceb50cea56a20d4c47908ed065634392fe80bb485c2ee91e8800318ec10f800103522b2c02e8c0d02230fe44a4891b083e247c49090fd230e5e14b2c405d800206a4565821f0c76017466d87c907f661340888cd30a9a19a448f892b117646b446883df0a2a1c343fa41118c76017466d87c907f6613409d83fb0f9200040d48acb043e18ec32894c3199a42d466285eb0aba5b6ca37891f125616d445d91ad11a2231428a870b0fe9017600081a915962d0c08880c719a5000610f863b240a247c49090fd230e472c8e88235241230340ca805d19b617040008aca8b83481449588d10776487a28fc753303d06a65a1821f0c7628dc51d851f181a0fe44a4841d1236247c49090fd230e467cb2c91d1046a072c0e680bf006a206c42b83b10351147e28f89a319b5147e31d935280032ea44058cbb0826365c5a1863b240a24848c392091912087c11a80e112562344094909f00020eec211835118ea25bc621830f2d250f8620987530276607c3fd945482231534330813f082e28e451b8a3b147a18ec10f866918ea2484495918711a2474411a803501c60f8408681130222050c60684230826147c5a182751c0206541db90d71912207c14d88851b9e3d0228fc54d0c7619a449588d1043e24848c3823507c2050c21183ad0226303420980e1298633348e88193124a250463a85130cc204fc51c8a3d03a202ec30f862f0c62130439187310e56327c3b744c18a1e14342be84a1219d0f8631d821f0a9a19a44909187046a0384a618ccd23a2064c48f90fd027e596460684c1168607441f04515843e1f241fd91d1046a0f741ef841d006a06040718379061635fc0d444c1a40a18ec490918723a224ac427854b09825d041aa924a89832b2c09480011e110f862a686691256213c468892311ca19842898355307617843008cc50afa1bac8b4846325f2121a063c75303a2104c09d981f04b601562ec9344800314ec31d8669043e24848c3823523a2248c479891f21fa38048e58195181a0004669856b198a017402a8cda80bb1f243d640558ea6607c3d283bb2425000629d863b0cd224848c391d1032a380410f8235006a064c29d8669123e43f48e58c0d235a615c66d84130a2604a464480e11256234449088ed0cc228e451e8c75000215dc02a817101424bd2000c53b0cd2247c87e91cb181a46b4c2b8cdb082604a42f788fd1176248c09f8a371476134c2b8897d198a000406395a7017e03bc41c881700ba01647388a111d01031e28a84c31c8203bc03c911c8003118c32895cd0a3e183c30580c709820004077889d116220e4185881707c201741b087770b810156209909f0a2614ec51c8a3d199a15dc25f87cf0776108c1a88c4305224af41978311061e1c8c39784df244e10e44038055066a4d1c014914b00e525fe9518c0c92fb2ea40b8982d195e28e451e8d21168601d42b38cd30ae23314231857319b217ac29d9219123e248c8d688e5091a1bbc621809f25ea0fdc20987f319b525be51c8a3d02f205dc131950f197649fc6214697817e045c8df4691837e00a40e990a081cf18fc07381a30461169614883c505f515161e2983682b31bac7cd41038d22202c5128691101616946b6823b020603f400e8023027a) (q (ReplayFast.packedGroup 6 0x163c40988d5088d0d861ce8d3105ba37a21aec6270b0a18649f09115093e1432183c2830b12161c38b86bf0d390a8636b82a105c2380a150cd310d060aec0038dc10506161c2c5804500ca347415042ab8e2e4a8205ec0071b820cec05e42a985922e32077c05f04f24484409867d2b5102f60038dc101de02f415582a9055f0af46d242a986ea36942a68d5a853302247d08dfa817b02f41ce838f000e3704141871d05320dd419d833505510ab6164970b17190aa66f18e0f1ae2380c6ad82a91b6d02f605e8de8855306041648b8d22224d5214cc5890b0e1b4435c869c81df0cd46db40bd800e370419a80bd000e370438e82830b12161c077869d05320a7435c82a9186103be6db80ef0da20aa436480bd000e370438e82ad067630c46b880351ab60a3c05f81432b52222c39a883722b10ab6003830d1b8103be0038dc10672001c6e0833b0da21b2434180bd050618ac2c485870ba2096c0778291238236ec6fb40ef875a16242c58373074e1e1c15480071b820dd4618829b1b6e30c414185870b1603bc187913285530b1416f8dbc81df1744315825b0b0a0abc4479121117222846fb841906ae2e1462183bf232a2f7a05ec3ad000e370414180e1017a0eac19780ef0d921b741ba82a90e063692154c87d2242444c6db40bd875a001c6e0871d05060eac19a80bd0b12161ca2940bd85fa1c2c6184007817a0eb41ba800707563694381887d112a4f9c3f28e06800f001c1cb80bd075a0aa41828e0f055a37ec2da87b71c050ab62c293e1222a13dc24f828f9c0e1d9470140bd800e02f46f4838f1b4902f600380bd050a18a430c8de907260a3c7c687ec851f0e4c01b80c106ea16242c583072ed60a3c3578e1e855700dc01a8d6885530aa46ff87671c0d0aa66ff8007050a02f47c687691c05001e0038de2817b001c6f182ad05560e5c1c780c1060a16146db8e0b1c1e37a416282a90116380c69880bd2b3a37ea156cda505560dd4003835d055a0dd406085890b16373c183c30710f90d760608de71b66368422282bd1b1d0c1e44a9883060d0aae6b8800701820dd401a8de305560e3c1c98e0b1b4a383c22286af1a850aae0038de306ea0aac1ae80c11c1637a46d2844522aa1c0a1aec3971c1d0aae14083050b12161c2c282a90556380c36b82eb0d7202f46d3869d1bf64f84395910685571e1c1d542a98f6e37a2003cd71000e00dc060827b06ea06041548445113222744408289051e0aec16a82bd0cf2207c02b8db71aba380a154c2a9000e0d745028e0b07aa0f6c1e982ab06c237b41a18d5886c300dc0c08287060a03846db83251bee361c21287f485570aac156c2bd1b6d0aae1ba82ad1b6d0aa6003828706b20eb41d140ef8b12161ca2340079b4a0d741ea82ab113e03bc15583751b6e0b141b083d90cf620749aa800703020aa46bb888b115e4f9a33dc88f1136444c33d95ac87b30d84162827f06ba0f541ec830501c218ac31385870b0a162c2e68e0b1bee0cac5c98c3118ea253c14b8343164a037c288cd9900510d8613f83750b12161c35f8e0b0e221a743649113111622ac45795ad0cfe20bc1b042ab81de03042228899103214446db82c5055514460608445113a1cdc1ae83d50e1a0a7414d88350dae144241ac27f01820c1413d80e10c56189c2c485870b0a162c34e8da70e56214c6b88df71bf600d40c0842f103e015c85380288e1b1c3461882df05ba380c6ba8d308e1b0bac288c75f1c0503be06088351b4a28143868445113222746f4883b01820c1413d80e10b0a0e741738d711c1e00d40c085111bf64f8488384d3065603bc27b81511bfd14463ba842f0d5a207c49786c90a2128161ae83d5113f37dc19f8e0a906b36941ae83d507b60f4c6f48d711bee060441a84251b0d20d66db803501820c1441a8737088a226440c96df1a62361c02282f3040a3f5c1a448359bee09fc18280e10b12161c70587f5053a0cac3888f8d0d3a380c36482c91006030420a83430476356c0a191008feb382c6fb80c104f631b44018415068608ec6ad814300be107408c88c7108246b440b87f5140920be0c08d7086bb03041ba8d7106ba207444d83068e0700dc16882888b6b374405ed07f0872038435c86270b0a186405e850f0b6a1c0c69d84dd20860a8463d804f0b1e347a381c0e10656038430c84390c4e143c2c282a11862013c16e8d6f1f1e37ca2dac0bd1b8241fc01c80c11a6205342da8df309ba20d22dad07f052234c42c285d10b8616d40c9858f03be084c59445b59b821ae41758d3105761ab4217827f0b12161c44f86d10d3a1c0c6db805b2b5a16d444c40bd9b8241fc356842f018209fc2c285d10b863e3441782bb05d60a44697889f0326163c1098b2903be35ac69f86cf017a111244fc2eb057637040608e0b0e1a111444f8db51a3e34941ca95410eea34b26dac0c1011636da697cd2f1bea022c6da482f9bd241fc13f8f8d1b824204698814d007203047058445011622646db882f0dae14447cc84790111420616e8d30a0ff370413f82f720fe3e3484090a509b25aa46ff50a58182449c46a8895088a382a840d07f0d5a10bc84084d905ee3704060827b214a1c3422288991ae237fc1ca84ad1bc63e643ba86c9125d429e19e80dea14b09fc7c68e0aa10341fc17b80391b82030413f8f8d0d5a) (ReplayFast.packedGroup 6 0x41cc65d863b30ca429463a8ed3081e08ec33089cf2ec65fdc56582710732454c9fe8f1ca14b18ecb9897411596273c63a5095adce49f46445081820244da839d07319993c763ed8f1d25de504283fc80b19b541ce2028e5b18e9386e0808e1a8a330fdc28c8232a0a34a742df920ea087152cbbf4fa792425c7a72dc7332fee537c1868bd3a1f20c9a4cec0f72571259e2ed937e920713e4197467584c6597212bcccd04ae2ea45a19205124623cc6578c750e665fdc3c3943f2f42310a312c7ef1021095e5d482571686481449191f51242461c31d8661197632241d7819b28e646cc4ce823303860fdc60685198432480a12bccaf199a202c28c8cdb0faa3334326866116d62d0c72d8407044e095c33a810d097a131c7d38bd30e82152c312977f1206247c4b386650c0e4e6a7d3c10d240a247c47e8cd30c4b1d04ad245198a32202c66d86610c9a2dac3ea8b43175218ec9028fd71242248c51e8c0d147209b48c388f3038e4a8c9ac87a907ee04347dd80c316a6189484a864d0faa1fb41d383ab06c60d9414b8c990e4e024c15898150da20d32312ca39147a1e1cbf187b9198a1b940568571060660540bb8fa7096a52dc312822922ad3f5e31d8c0d25461ea41fb90511f775a3c8dc8c428a3332bc32687d51016336c7dd8227080e0fbcb2895c724a612f4aa98fd704c62b2c5a18ba9240a247c47e8c890ac2334ca3387410b7a14627ebc40708593eee5a18ba9037748144909187037630327d0d59923622632306c6e523f9182e306860a9f330d5493848dd81562372734c2c31cd1182e30593b89f2f5e5c75647f387fe1fca7c7c6550f9219042d9c9d5097e16ca7b5c5ff04c207441074f5d8c8a494a790c283050a44d233dc04b2fbd067e33d819f15fd3b362a895949d8305ec02081789d7b17bc9694e498bf607fcb894805900a391e3bc87b29c7335e41a24e3784ce0f1c9f54e2d8faa0fca40cc4831031387e36b97aa9c2710d421b8531020538061b1912a9bef5a546074df5887641ca6f9c33b02e506ee9f28c88804b004c01281bb294537b610d81c7239a614a6f3c6532dc9373e6e782c9058e38da6e7ce2d05c23b026dece2f1d7a0b3c7664dbb9ff63c841bc8ff29b6b1614c274db3802600940df420184025f74ab24daf803200340df4dada7ea435a6d0c5fb1b41138e2a9843b09c5369e10d863f038208d26d0c64b26420a94bab4d8f923632c26b7c63b1add35d60c7822c8dfb52b437e4d6fa8ea08d26b5c00f2a9d35a60fc8043037135761da819b0bea5dda6acc153028e3a726a1c7550c1d34fe35c86f89a771d3c3d896909a5f391c1618e489a5b1914ba24d258e6e550a3ebc7d70ef2201a63dc01f2ae5223e692888f23fe457c63d488f911e34967b98f6f06ee0dec1bc8f891e8a5aac78c4d1f826242ea68ec3eb269a0fc263dcf731e8a0e0c78c4b958c9a4f8a447cb952bf64424008888e972b013c1b8868705450e1681b8fbd172a0e141c1905b22be3cb25cad0371f7a0ddc8154b8d84ce02741064b2983a65142502c7d51931253e1b28784925f1ccc32694ce91f323e416b82dd1f6123e680082d31f752376300930891b3246c49289410c760ee41a8972d2bc62e54912474daf6a1d32436c0e910da23e49c794c291af1bac2af877091131aa444488d90e4908e611c954d037d235631d92cf211d22e63ac87611ed522d60de8e3507491cb6396850e915f192cb6b48ab878a610a44fc22107f25f3244ed5bf2386456a44dd0c32bb522562088e00911f0e5cb3948898d5200e4221483b9076052c0a98e389077392c0a48ee6906b3d9c729814d1d5d20be87b8c3a903f1a9416d8eb490330b3c40c481d8c9a143240cc02d11111fd635b90e30ded1dd632395e68e57193428447178f42478a386d1712a360cba381c55b2e324c72364cf970dfd1afe7ae8f6e8cff0a0414183468cfb00349d2467b834a066c5ac4679801e4df22dac46d2fe5067e0cf8bbc8b0f1adc35a91d68a9b0ed40f245258c7622d223bc1b3035a4fda223d1472e4a2fe2212d22b041d0f96292847687b7105c1e5972f1ee50c1e10f92a524122d0a157c1d104c2095214cc0a9060509e62b284c7272a4c1205ec25102d209c2003c2af04f20a6405e80071b820c1c1868299055e1f949e183a8860f18a42c485850b16173c61887e500ee0eac1d480c306e60c1c40843d989424d9a1b0c0c32bed0c1e1f2880685330c1c13c80071b8230c418f8298860f0c1c14cc299051d0c1e14c80bd000e37042e685cf060e1b8c17387e50532380c6f487b71c1d0d766bb8e230b1e384a14cc299055f02f470382a18eb6382a14cc0071b82561c26983070dae525c13c80bd0b0a1f946db8d311ae2382c707814d005a5b7c02d888b1122235c4189127053109e60038dc105760a841638279055e0c7c1ec42af855e0a8213cc2a1057a02f41b082a105920b1413c80bd01c235c46f48e071c16380c1c7839d0e0a1b3c1ae8de31c1e37ec3ba86a70b1e10bc47788dd088d0f66ab38d3085430a846db43619b5e1d6c6d642ab850616242c382aa85430a841b086d71b4a0b54701436185420aec15c80651b4a0b4c69842a185760a8469a8d3106c2001c6e082a1060e35c416e82e1006a03847038e0f1bd2380c1c7833306ba378c6ad8dfb04fa060405f8059085e)))) (q (q (ReplayFast.packedGroup 6 0x984ba442798c8a09e2424c5590bca020c377843b2ab221242475299a5320e8a955c56526754a861489480865b1914196850f0a1a15bc88a529d82765052858c227081a42c2938c13b309149a6a4385de91630694458525b8ae65d42929c28104fe0bea925d463168d4926113840d2405491e2f297889a731cc469c45458b9217742a252398f2e5752918d6d9306947c6bd6966aa38b103cb3c51c18b9222ae0d888aaa33319148acc5652609425684b97a09faf104c7eb94f5020636b27ebc4130a3e04ec2ee82589eff3dfc78c8b911f11345e3e7880699b7104c4034cd38a863f5a633cf511ed20b3c7254c6189da13ec3194be7864e19ec1954aaf864e5b2c1954a3d8ea6040c8e0493786aa0d445574725926e1c9251cc54b181527b6095919892d750c409b802890f76034716441f90f628f44f691b3083e45d4606441f837661ec56583551012336cb73943919a6086c8e2841f2ba61cdc464810d12d527b651e91b310f627b45658caf06aa14744f7c80919b527b60dd909522b232bcad58ccd0c8209a42ff821f13da30340e889a30252365c53b949304a60fdc30f8223255227bc1d68a392b8927be20d88c7119646b447995d72426345a4f6d5ab199a09a41a88be713de27b44d1852102525f3c6338c610a7616ca8acc1bb212a303486bc0a904d217fc0e881291ed64f6c1298173078a088caa55095843661ec5658355195e0fe428e974b2ba6107c66d8cd3021a23243a9896ba30e5f9c4b54f1d84360fe4bc54cc5ae0e0c0a51ed1b310f606ec8ac8a3d198a2b2c1aa80e92222336445d810d30923032662c1bb222247bc6064b438fb6103c8598229193128f68ac91b310f606ec11d821b147a2b2c13883550ab233648888f1d0faa17b448d946d1256064c427955900ea08341d683c51f42310c46c96e6947b46cc8ac864110f606ec5a194932222336484a972d147228f47698c43078a31d418689b89687190426991110fb6103c66c85551236236448f8921124a28e451e8c4311fa23b44a080a918ea0c3485997630c3e2f4c39187290e5e489cb4887370ea653f43b58cd3198a1b9425f92810c024af42309734942b104450a496ba986333243dc87b1685257e192831509d121ee86b91f1243246cc86b8c0d1012524c66d96e712be58bca63894b10f6588c4b5875f304547c68d991f121ad48be09d9521215547c640491f0a44b2d4c03b50d7a1ae2d0a8e6d09717a5435e8d991590c820eec66c90d72e822b2a86bd1cd21ae06ec13781bb01fa3032911c21f28254866bf4807690b3216442d91ad230e485e946939a8b671f2432a85b2a3e332bcba78cdaa39b06ec888ccaf222233628d9c1bb197541ce376929d0b7e588a433c4cd0e4106ee5d481bb10ce573c60691b3239a41cc8f88ccca0e747348d981bb10ce086c66686410aaa19a44909187046a4774061840504ce41cc33080e118ea537c093830d2cda0274baa817d02e65a74b355073ab9e303466683c323d22b2c07485572fde064c66692ab124a250449188f30aae10144058c752e6647f466d85ed0f52310c376835320e547f6b5287e52f4147c656591eda5565dec49051e98786477620295a297a72f4c8545135aa8e0c9a83fc1d30429346e0d88b8c90cf32bc0dd907f236633348ee8acb10ce203c89a48679016203c074821f0c82346c433897ea26b44d466c51dda0fe5f540dd507f995e303483f91bb239b203c66c513181564d7a893c00d30a93f5e0748641097e079cc504fbb8ea244c21b0d079257506ee4078ba916860d8486b81ba991359542bd41bb99b206ec136880b1fae336a0ddccd906c246cc66681bb10163c843208a3d29263eec0618c7529820c341b189b896d7064c4a849b9852236acbce4361995e33641b08c8917510d865d48b4319b22dac8d9880b199a481463a9127124647d4479821f0c72524c4dc8acb28da064ca498c750812481448f91ad19b61f249cd8fbb19a60a4409d909f06c126e61318409085a54248f394d5025219d4a7a83ad0386075c30f863103d21efc03a86e502e62434b0a9501137146ce40791b2a39718b43179482a38f1d748074d279a4e3ab28dfc429201125f63a0897ca367134c8acd15919b146c6204842ca2b3095c5d44fa18bda3e828abd079123e56642d885af24c5455618896e8a29353d49fa825892ff18eca3c425784ae25fc8884111843e18ec088497f9016095c4bf912719b644d612f81d10f9218ec8d7891b07ee247c12c91ad02764e6c669497f92fe444412b497f999a095c405897ea26705347b0497f92fe2d0a4dac7a9241d25fe902892323ea17bc4bf9127136a2b2c66d92051246239448f91ad0bde1f242b0938127361cdc66984c70f2604ec8c2925b198926d6a8482630252616c0e183ad018607a48f880751369449e60691bb19b525fe1fb840912fd4476bbc83a69efb10ac7be5111800232ea644cb430a4a322212bc257175141ce3b9970f0f71386e1aa96dd28f1095e12b8cae873307448b9987481ef03dc265822b023e592a12bcccd04ae41cc1cc8661222230348f691ef081a61bc09d8c75020610340e882271da60c34bdd8e1b27ed446e1e2829721dd444660691ef15963c7465d510182025982877c0a305f5435ebf48c74a14f5fa463650a58762108a78ec63b2e625d021cccccd04ae) (q (ReplayFast.packedGroup 6 0x49dc4368b5c8b5b52842fb86430b0a1964380856f24f2547c8f08449260219e433e85ad0f2a1f94283951b005213240c294cc8e035cbc5408809250e52845418ced19424dbc64a974f0d962fe438089c50faa50a44ce8ead17fd3256600917f299e32529b7ca970d962afa676ca8315024fec2b98ced23465d3c9b794cf18294dbe3d4819b0bea1bac909942912a62554465886912ca43b443090a5045e4a342a6807701c21fc42de87330ec24dbc2434ceda7f62a0c5408809282230a4b7c94cf19d9504640486eb2852232c84d8077139e20ca9fdca83082e17dc54092870c8609ac88197490a764fec8d18a9f28222a8a9fdd28716c720245674a83950220249438a8316162cde57e8b369507202454193fb16c62bf458953fba7f62bf491e94cf161d4fee4048b1b27f62da45158076a7f74fec465972916a2533e4e78076950729e42d88a8495034a1cbbe8a8107620eec53e4a8190124a1cbbe80772fd2524a4b3c7a92426252c47991ad1d5a575c541896715014a1ea5085f70c86161432c8417027e4a1c97b856f24f2547c8f0844904d64c0433c85ad0f2a1f94283951b09924d1ca66c69d08da52b42584ca197f61b2c65054bf991e48f465052778abe49daa5bcb49247a2d8a943c13f082e5cbc1e5928704d6440c29d9620a50f5cbc90c8809296e4a1c91e8c7f0f5260ccb9f9622a50f20246468809296e105c1e5972f250e5882a5bd72f291a487c46588f324262cf2a4bca85247a2a02a49cac1247a2b3a577caef247a2b522a1c54330714f5602693d4947718bc51d5487a88e2b0a709ce132a494b0612e92c09b1b1f7cba148058db22012396c64d0e59164e31f85929a3717446c641e78a86079a4a7c3c31a35207e018881e8fbb1f744a74d6d8c7e35b25dec1bb177911562fd8454a8f70134c43452d8c4214b2a3cd25330294dee2f8937a8e87045c3a15475af765fe2262c611098913a692984e888cb10c423253a38a9e4e8aa37c601304d3266bdd8c9894d3157c53449078a82241a906c5d72419371612e8dc49477189c51d546386aa61e22c9c5e90b2516e61ff85b8a8bf0a0cc0c50b78a9242da4a3c65925ee5d244a34e29a8f660040a38e28a8bb0ec41dd8b0a97e32fc4c3e545987762c32a2ad14b09714576b8e9136a147421cbad4afd87fa1ea4b1a8afd083a064c465977322b51b2e2fa821b22ba0ff43c3980f214516c61fe83b1314e426cbe38193119616c48ad88f30d95514e1d88bf6a4ef190c2fb9276a8a32ad4b948a9889171bac2f8848aa88f0ec455a54458b0e5af2a00cad915a6500456b5441ae525bcc4648787230e58c48ad543f87761bb493f88cb285323cca4497690f75504e2fb886ca8231e3c75654019d5a4fee32185f70a8e1e3a9fbc7d50b0a19643cf925709de56fa9b0d34726c1114e3d08452a7db0c34b4985032f414fae094908130b94c2e84e830d261615d4a4083951c5a05dc04a9136a7d3150425f94dd2852137a1c6c3f7071933e62b78cf8a7cf190c2c2865908925f6c2b79301210e45129d9c6711db533e6a8f8cf92601233e10b87f290db03a42ac8641243e2324467918710da4ecc1174f5d80ee0e36a6f90b306b254d410c838c933b15cc3218585098e3d74b778229133a5e4489b50e784ba07448db90a10bf606d4933842507264cca848c5270bbd10960e8825d236e109250ac7d9100d22560e8825d21210c6634e83192715185e3cf96a480bb09d450a805d06766092208d09724ad03de20882270fb60fd49248617249207540eb85cb0c9603dca9995a1112903de325822707c216143cf80f72e35257ea8d90e722e2257a9f2c67120c516be1fb85aea7c70c342c2915b2b7e06cc98593dda83e44dc7ae53d984d25baa9dbccd10ade33229d6d5bf0ada15d42b9889d28664cb434186851a854e966f58b95050a4b5a9cbcacb2586095a44fc63b113e5d0456051f1861a47c29cad22b2f294e3e21a853288ab06cc22a538b87d6536c1f842a58c925ba469c82a4a2f328f4b484fa783264b2c8bc91870b623e9a9c3c1c730e54b969728afc92cf1594263840d0276259c2995383875e066c2d75361844e10341fa93f6a513436c9b051a5835a06cc9fa46698a7e19a4a734af98c3e0864bac45af95f216ba07bd1e501ee49722d7d1a5083a16fc2d79288a6fb0974af54669a7ba19a29bbc533020515de2bb8176a6d732cc2928c8ca1030a0414183448a7b095c66c44898bca14f4244432d8c5e0c34399941f21020cb29afd0af111a28da7ddd7f726b61e743cb8fbaa6b75fdc399879321af1e7413c4db383a209a42ff90d71b6642429aac30d1da60f14968534f82065442960c3c501524f6a86bc5ff03a2435c09483c92e9a094a94cc565272d194e3299400a3b34a641d24e0d84ba4b04094853b1a424764706534da35631fa9a2c1b105360e8a9a0c1252a22585414d9480a54f1544953489b81d2226a99dc13b213d226e44d822ea6570274054816b24560c4cb36511d843e1f241fd911d23a14c962ac9558a64303fc9f953098db6437a952c21f25494bfe070983ea23b064c88e52f98e662cfa977c33105f54b9e1a5834d061e237a95dc1b125754b961fd8ac0a5c31b441a452d383a6024410a52d18152494c4dc52cf957e056c55e52bb85360eaa8e4c3fd23914ae6bf48c78a56b) (ReplayFast.packedGroup 6 0xfb622781212432190c1f692a915310fb62d7844f07da048490c85f715324f641348c0b180e50bc60445af90124864608444f8242485490c94530c8617dc1f6886d18110fb609092192b562a64090921524322fdc09092152432514c1aa90a524ee23248c38cf9180d0e368c38cf883cb60843178da8824304841dd85af2e9e1b2c2278c03089e190c2fb838d2f8a064c09085af2e9e1e7c8eb8439035e06dca5083ed23c2557c0f244e7a5ae10420f2c3bb143232ac560855927924fd4464894d10b626340f2907307ee070c61c960730ed0fb609085af07760e34be281b703261e7ca508713113a1a2c1f6844f024216bcba787a90776139a389c44f024216bcba787a907765df4273cca90f162b02227c825071a1e7c38991e1089e04842d783bb0d96528460489c700ee5f140d781b72a22190432190eb0f3e478485487230bee475c21c81932616038407a816b2296532c372942910d223d42738230904b0e343cf871323c2113c32190a90e4604842d783bb0d9617dc8eb84392f8a064c20b826b22061dd429d8a9906aa302460593c9127a577a389c6430bee0e343cf91d721521af438991de8b5f04841dd8825101216bc8bf8c108b5f04842d78825071a20242fa83bb2f8a064c60d9589311120961c697c5036e1e7c40488ff1012209466885af02422b3c1dd9223196520961c688090f3e4784bbe812107762b3c380d277199116be03b85af071a5f140db879f0c8617dc8eb8825089e202409081af2942334432081931822292410d93d110b6461ca88823101c24c2a2d7c38d2f8a06dc3cf8643215217dc8eb882528662024668844f082e09ac3ba845398222b3c4838cd687db09942d792f482430484380838d2f8a064c3cf83ed00ee114c1d683b91672087c3e495d707f6258c8c388bd04660f7432083591bd62c7a47fc265275a440a39acb3914fe16b61aa851c88a748f459c43ed871a5f1403b873307da15cc07f8a3287db1c0439a838d0f3e259c1fe821b0c8617dc8eb841704d6440c27b92570f861ea41f681c30a7623fc1d684532f8a064ca5085851f0a47243b285ad14f5259e20b826b2e6e29e247fc8ff0e6b0e343cf91e102421c04be281af036e5284bbe873500ee1e7c39992570fa20eb4ab78deb21ed1cd63f7923d296e259c4cb85f10dd60d545f1981127ea0fdc5a685652a4d04861c697c5036e1e7c32190a90bee475c4129433089e1c8c38087a9087206bca508417133a0eb4a2c90f713222cfc1fe864127d22d04af3856904d6376c09097b1215a36ac3a58734933b113c47fc70115fa2c32412c38d0f3e1c4ebfb80768b5b19649d294ad3161113e1c686430bee1e7c8eb97c5036e161432c82270faa42a42d68713286642c4227467da2ee575a2d6c22727ed0e361c685ad0cfa0eec5ae8809071a323233ed72f071a16b45858809166d16b61c6867d0b5a17dc321955f104a0eec90c8809138a5d3c63f4825ae5e0e3432185ad0cfa557c53e941316650e3633e85ad104a202447f899d071a2a94419938290b31ea442c4aa5833617d41d88cd10c825ee43208575287e066c2fa83b10bee306c5f591d124ca02b44328869230e16f447e942911921b9485291a10ed21d7c9408c2e871b23fc0cd8643104a0ec42d685f7071a4e0c1fb8b49234630221c6c8ff033617d4412880907620e348fa929f1821267647f86430cfa209440483b10b5a17dc4ce8aa523465d3c60b886d15352a965798cd0933b105c412826b11fe066c32183b10b5a17dc4ce91a327060fdc5a497371541267647f819b0bea190c4128809076216b42fb838d19a247d4436929f154923fe4ce8825876219f42d686432abe20940cd9219157e1ea45af92e490b312fc3a0854110b207942de9281277258ec47f4b5fa7060fdcba7819b0bea0ec42fb864306aa21b490f8961118e23240e1922f235a461c90b8cee957f486441286430cfa557c55f880915e717dc32183b110da19040cd85f515b2087c8e8926525e2219443491870b7a01d447e942911921b94852963f0ed21d7c9408af2957f16b4541c80919a12096321867d2abe16b432185f707622cfc4368a7e8cfb2afc412867d07762a0c5aec6cb17ed2afe412867d0776486454187ef0f525d3ca5f878b24262adc47985211d5a324a541c8251503202464649c5994621b455f48258cfa0eec2d6819b138a2a043d491a32e9e2a0c60a8c170dd649dc909855328522a6c41288691d5a01d41178c1901c215b49a84a838cfa2a049c183f7234627140cd83bb0b5a17dc3218a83184e2d263208f5c95072a043d4867d03360eec20b86eb2852232c4348965214a4a343f8876107965882540c809138a19f40cd83bb0b5a33443208a8110d20e3490482330436306a540c5f523ea50a494f86eb18510e362d68cd10c82066c1dd85f70c86232c84d838d00ed27164e2826507b5271633e83bb0b5a17dc3218809138a5d3c90c8a8115a621b46744a818cfa0eec404921924ee524a4e2c3bb0bee190c668864110da2ba4375942910d2482403b97e915b119f6596867d133b1c042d88b0c8cfb2cb42d683b10cfa148413291030a761c044ce8b5d16be19040538b49043e16ca4cec265220614ec29085f70c861e3c4b28ead2bae029c5a6470190122d1a33ec8090b5a0ec433e9219292d19f61d885f70c86))) (q (ReplayFast.packedGroup 6 0x1c3c065944f06171e2449a830a92bf17fc339853b156e2b4caf392f7303a2b5c5548ad488cb0e6420d8121014e107c31f85810c8e09842ff86730a7607443d486550dd6257c1d6821127b6064c03a89b323361e243c68ac1043e1f24aeb83fb12c6259445e88eb281a0f8c1ef870f019611924afc41b07321ea4909894b235a575c560439988360484053841f0c8e09842ff86730a760e341aa851d0732257c1d683b927b630e40578ca892bf0e34053864704c217fc339853b0242107c20d83550a3a0e640e8895f12ce5554c0e8ca892cf0e34053864704c217fc339853b0242107c20d83550a3a0e642f387a9011e2f8c3df83f712a65d84425810d0276426467592f719dd257e1aa851d08361cd61c68c7e87330d542f3826103a217fc3658399075a08449ed819300ea466c656974919550e661aa86cb0dd609843d4921317c6254c1fb884b2ec253d4086813b026a5bec0818c931896295c1cc441ba2ea029e053864708365d3c39a955f243232a239ac41b0242107c90c8734920f1ea48ce86ed1052255cb114735ae9e2b04ba78355120d106e05386470836486439a45af8a8e1b2a053c5af0a42048420f895f07765d3c05386eb26523ab4656495f8b5e14841c680a7165a257c1dc8417279e20bc5a0899f244a2cfa4afc7a9247a484c5a688f31d59029e05385af8242107c3d4864712be06741dd974f0e021e1c2d792190dd6484c485932900ee253456a8ead21921ccc5ca8ad71ada18b494c495f8b5e29fa365c6eb0d9516be1aa855f2c59164e2d78593101230444048647255233240908647255256ac4b3841f1012334453b85ff0dd610ec4af92c10dfe417a4b3d367311e3daa4afc4171b65164e4048c110b5e257c40486472abe048420f8b47033a0eec9718593259a332443484832911257e4048cb3014e16be40485ae92230e345fb4907942e16c22d7cacf0b5e30441aa82611ec523fe37f8f830dda1bac62e45af959e16bc6598121083e269c5a348b5916a5a92380c63f0e0119f60c9867c91eb0674c57448b8bce1bac9ba848a918f06748e785e7033a5bd243cc54727091c4e1ac90c9078a4762380c19d0776465c2df92608b630eec0ce863f0bce49d421185bf038a072446488cb24c2461c86491f526521e341178d6d03c2120c51a438d82420e341f6c959083d0e361d8812107da0e3420f81a5250a298c9c689110dd616fc414854d0b62191c404949b255233222d8c5b110122c6a2d8c64716c6106e13297c8871b0ec4090838c87db0ec4090841f243e5cf4942438d8f524e3420f4121882e048490a838d0b620fb4c3d8ab487db16c420d838d07da048490a86430e0221e410f871325522a5c55d82610c82440c3ba853b0b662af2389c41b024248541f6838d0b621c0443c95d712ca23cc3d484170e26231c2908ab9290e484a463c121242a16c420d838d0e260984881853b07da1c0443c821f190a19042d98c8690f317dc3218bf9156e324413092a927b2323ca178c928e0348542fb8643082e56ac55b8a972bae09844b2910325ee14ec55c94870f1d16c620d838d07da048490a83550a3a31fa20dc121242a2a041c6c38d0b620e34b84864302421c04954841b07da2b02380c701071a106c1f681210bee5c2443c8a9b182e30549ec8269113b50bc60c4879871a5c241f681210c86074413096452d36064cc5383f710db365c5604701871a0ec420d87ef07da0484b8495ab0bee2a6c95a940088370e343d483b107da04842fb86432e12106cbed921f10da231c46491ad230e33e460b8a5514a6074413091492bce0fdca6e8cee88370e34b8483b107da04842fb8643243e21b493b88c714a230545278ce903a2098422a9749229233ac1fb9200871b202420b8121083661ec1d883ed0e020e3456c94412de619043c391e115dd0e3638083b10bee190c90f886d11920e346684701882e048420d987b07620fb43808ae915b20fe4b9497c7119616fca9e470187621c0220dc1210c8621e420d92a91532190c95497db242a098440489851306074420b95fd035a46941298225229600a46cc83c92ec9106e43c889d08362024608441b876204842fb864303a2098440491032c8a14ecb4d81ad11ea1484a18898315d22614014878f12d611cc465976107ee106c1a88d99156123d6090826103a2440c2bc91b70c865914b4d81ad0326202466886410a760ec42fb937d0252086447a878f199123d60818869046e0384a559394913b21e409095ab16c521e61d885f70c86487c43692771192461c43c889d19f2302244ec5f70c860ec44369277180e21e6090826110124edc881482587fa53745ed89690b7a21e412047138bee2a5c5fd95ab27b209a4227c44f17f91b2e3a08771127623f48d689fc87db048490a841707da61ec3658713288e2bf2389c3ed0d960ff42d884170242190cc3d821b242a17dc1aa9439190e1c4c64280e90ab243fc08688250ad245b4bad951c904b1b2c1f683550b62048490a9439190e1c4c64280772f9630cc5078a0b0f52086c3ea85f70c86320c9f185f10dd61e1c3ca963d0f720eb44a6895f230e60f4b4d4713a42a283c50587d50b0a11549ee46cb8242105c1f6987b16c6048490a8a810d9617dc32183b110da2a0a365c121242a2a041aa83b1214a49dc464918719f25f02227d42f17fd) (q (ReplayFast.packedGroup 6 0x1dcc3b786e50dd61cdc51b83492ffe2cf451682b3078a0f8c84a4465af421c8c95080e104362cfc2ff841b078a3304375855f0ee624ec49e894521fa461c426942d046205740e18a0688a7048405394392f96107c3d4821b0bce18fc03b84310faa0d541fe8647187e03a42ac90ff021a114c8548723280a1dcc37286eb146e30f2229cc3f0f0e1e7431e935f1879113e6208b411996106c1e285590af25accc188cc28863191c39997f70f0e10c42b284c726b6141c39b843910ee5e7a218d7a118810cb606580a7024201dc3d4821b06aa5f2ca1c83fd0c8e0e345078a0b190e30cc186832d190a03a42ac90ff021a10c439194050ede1dcc39b86eb215e320a218c32717a60cac149887a865b0c343238733065a2f4c71643998c7e190466640cb90122b3c40480a706aa048420f863f0196086c11d84172b1210546598f1d2ba60514829430b87724b72065c80901962b3a13cc38d1569032e404827907760ee46238b4700ee032c1aa8121083e5e8495087230e660384668841b0ab20c2c664427980ee202405383550436032c090841f0c7e08ec13c8b47073233442ac8453089e311c21888490ad23322227c3c52c7110c632380a706aa048420f8279168e17fc339821b0c7e032c1cc8cd10ab203a47698a4d0bce1f5432c8c470dda21244388cc907ee51d451b96ff08d642cc0ca9549121a18acbf98ed687333b4c2ff8a49149a0d542f387d52fee3eec399878719ae5e840898c470dda256c438933d19920fdc21c856f28ea4bca13cc0a71bda465407487872fee3342065c38d1501029e2c980a704f217fc065864708624aa4ad582690ce615b422795d712ca23cc4b188bd230e0e3409f83990242107c31f85e70f5248f41d68c070dd61ee43c3911c889f305444e8c16886310c41dc83ad0196048420f863f0bce164c053838d089e2a5c54d8a95043e1f24aeb83fb12c622f4864807707ba0a441ac91d8889f032c2c980a706aa147460144318b26029c065923d15360d541c68593014e032c2188279089e0f143f78417106610547fe444f8196164c053844f247a2f82227c593014e048420f85e701961fbc4199290886348f45fc43998bfe19cc54b92a92b5615b42278bfa819709e42c980a701960e6453b945300ee4d547504399819609e4090841f0b26029c03b94531d422a64bd092a106aa1c8c39980e108363024603855906171bacb0f40cb84f2164c05386470732032c954826914ee01dc9aa88272485032e03b830b04f20e6476987d50bfe048420f863f0bce164c05380cb180e106c54c8c0913922f7c1aa85590dda4a4404783f7181642cca3a8a370ad211ac31786c9111a14c220dc7d50c8e0f1405782912f424a8492985a506061ca448682b32dfe040ca2583e3ae220d946f540cb9da61f542f397f70e661e1c3a297a1289e255c46883e307ee5eec60386470ade032a185c3990242107c2c980a70f5211e4909894d11e601dc4768ead18160c2c20d97a125421c8c07084e31811106e54c8c0917be0d5442443e3931a4a4454a430bafee1ccc86b4279871a164c0538121083e09e4185863f07c60ee41dd8b09161e087c3e495d707f6258c8c388bd00ee51c41ef82912da10f8e2c980a704f248f4601427980ee164c05394590b26029c090841f04f20e644e783e30faa29dc3d486470cb2301c2fe8575161a1c043c390a9138e10c405692a101f6243420d4431882e0f3c5ef83510dda325c6e6900103865a8220dd601083617643ee441b8e52425ca258b6e87c701dc2c980a728b20f8c090841f0b26029c586819d121630221f1c9cf04f10e662c980a7122109e6090841f0b26029c13c839906aa147458789cb0b610e6653c974f15350c2eb0188f5161509e62c980a7082e09ac090841f0c8e09e4185839914f22a7c550819d0776579c42c8aa2873309e42c980a7082e09ac1f1839917e10f8e2c980a728b10e661aa827907320c2c3ea8593014e105c1358121083e191c32c8c070bfa19cc29d830d161a06744838bdf254258e478b8d81210e420a1ccc593014e105c1358121083e0e340de8b0b152e06741aa8f16861709e42c980a70242107c1858a79154206741dd890a861751643d4878b161909e62c980a7082e09ac97b8c07082e164c053826b25ee1f54090841f0bce1ea41c686eb061601dc5ca82790f0e3e5a13cc121083e164c0538b950e661e1c3ce82790e022c5a185cb0b152e51743c540cb8bce2e543998787289e253486485910872141c28584cb02024512053c6550c8e0e3409080a70bfe0984339841f0b0218fc20d83992abe148453b95ab08ca19f410f87c92bae0fec4b188bd11d60f8c1ef84310e1e032c18583ad07724f6c6e280a913cd0c2eaeb896511e6179c3d487bf289e1ba4373830a8cfb14ec6478a4f19d633a49608dc5097e31241d6972288cb14842f385810a7609842ff87a90caa1bac23287c92bae0fec4b28b61281a0eb41dc846327b6371405489ea88cb09842ff8465075a0ee49ed8dc501522792232d5ab0a421ea490988f31d5a295c6778d211216064c7b5439988360484053841f0c7e09842ff81d1073211941d682110cfa2b02232c38d014e074413086470242107c20d839908ca18fc2f385810caa257c10f87c92bae0fec5b0896312ca1ba437388bd11d623cc1f183df0862) (ReplayFast.packedGroup 6 0x23cc49090c90c7617b450e8a19195e31ac14891d90b5a1e1c196957103261a1c34790bf274a32aa2d6c291078a17b43dc94a90dca064c17e95f7065a0acc1b38d512e2111de48d83f5124623cc49091870c764d4c2f687a903a2029c20b8c7f143a28641d8927d271a513c1fb91110f0e17ec3258476886325b41fa863b26a630e21fac417044e49c4c24840d020604d4bf487d507ea10c47698a0507e20ccc88d81ea8863246c49188f30bda103411387d507ea5fa43d48c6907624e34a27843118e9164e05d80cb0b26029c2d6870f0b725c5c5228a4107c51c3e05384171402280c1f181ea8b734df411182190c3e365c1fb812923de09740e891b7014e29145208cb107c648ac87387c92bae31140b98cd912c603fc2f38ccf16c2379c37286f119aa237466345ad8b264df41118219025247bc12e81d1236e1ea405384172fa631dc5228a41191632c4915938d2bae05cc888896301c203fc2fd9187199e2254320918c8b27029c2c98acd0b5a32c2288c0a718ed130673881411dfd10c63c385b887c74df4111812904ba07448db92c110be171c28840bb819602ec1f140c78ac2236205dc91b1242461c31d81d1014e105c39a84311346031c3e780bb15662b0456491d128e2152c0c980e111b22a9c3879215078a5a949c4911109821e1c6a28ac48e1f246c49091870c76268c56091d10326031c564854b1256234449188f32192029c20b8ab5288e4a1485291110bf6192ca9491e30fca41943c3973a81771f3c06389a3123624944a0892b109e234449188e5124243248c3891f11fa18ec2f681d1014e105c2b0835511b24294389821f23a251c421192c3032603841d680bb098207ac639929b2712193463784630dd621e4b71848689831f3c0638103294613041968b95187d13063e784130f3a5b6468b87e50f62489c38783112d2630fa05dc35508460eb4070856103a231a46438c850c9a1ccc26084bd0c5e02ecad3983b0c025f42389c0a7082e31fc6358c39242a0a441e2911123b21c4c80644318e6a31e421887f910b22b3c9be8219149a292470648599236248486484310ff24a1464691870c7632cc10f947112da4b0c0708c4719a2213614894b08ff3000467a4431923624ac4689215191a10c493e83f71b2e0d54567447795f211dc8f1473583a2105c113927130921034081813525721f6c1fa97e903d61cd420f87f91da628148e08a108ff3246c49090c9250a31a239ac40d044e1f6c1fa8d3b24e2040cc24865f0b0a17ec32591a50b7222bc3198795251228ea2dcd271020661242fd864b234a478a1f1c5930b62032c4d180a7159a032c2dc8413018e268c3e783e28e2715f42bd938913862e52387cb950b234554b8843e38206074405383e318ee290466a870f078a0a441aa854f201a15f430080af271222aca2481ab30ed0f8e90a841f0c7e179c05388c91196461c86488f31962087ca3891d1298603840c98c77199e2e543c395c307c61642387d71724d631122dcc9a3014e2b342dc80a71192232c8c3867d043e1c3c10f94c3014e5f4c06385fb0c96290466a8ccf06aa153c22a878f1fae331ca8f81fb1ff51c3e20f94e1191519f60538cb08b73029cbe9921e8b63029c66e4593814e5fa463b4531a71232a228ed5912f5111963208cce88a70a444b74451923624ac46892df214a30ca227c1fb2ba110c68528c8c8837161c37c43e3988a10e49c4892e865b0f14b5240cb81962c92183c7412085032e06580a70fde032213cc41704de0f6a090d4af0ded032e0538417065a032c13787f91619032e09080cb065a246c49289411242461c31d8b470f9e104c094909f21022ce44ca947104f20384183829116a65a4c1978b3f06220c3c391872f0aaa489ca8788070e6e0cd41c6d49f0ed50c1e48d8921230e18ec8e8819328e2038449588d11246105cb9783cb165a108c183864b176e2cf4056951f0bf211440bb95330b4e4cb43f2903d0eca40fa196c0a7082e09d4065863b14fe5d04a4a8e1a84f3246c49588d121ee108c1a88b1c82432d1c09080a7082e5fa413787f90fb60f6c91c80cb14fe26444ca856111b22c7469d909482435fa458640cb968a029e13c8077071a0f8c053832d2f96048420b80cb30f6107c1fe863f0bce2ce458e85b9117e48f414890c906b20eb48ec438d87c6029c19683fd0f52048420b80cb30f6107c31f85810436195c1c68b2f1312262cba343e380ee0cb405397cb0242105c065987b083e1ea43fc863f04360e345968b1d16a65e849508b3f0e4603840b5845f104a08d45a0886b2dfe23dc2718b3c865b202420b80a7019661ec5a342798242029c20f863f0436231a065c0770196029cbe583e304f204841968acb07fa50ac31f85e7158229fc55385b9117e0a4438943e380ee032c05397cb04f204841968acb07fa50ac10d83e31596179c53f8ac7154e106c1e292a1158a038431e843b0f0e5a9c49c43e38e665e84553427984f20cb6065832d07c6029c090841f00ee0d5428e83fd28565f2ca1c87ef0476105c59c8415195a30e41e28f65052219c480b855f0ab232a46558793216a02bc1a082fa87c70cb406583550a3a1cd2196c32d0196029c090841f0c7e01dc3ea83fd2856179c3d4821b06aa5f2ca1c8431089e0c3422992a12f420384391872908ca156487f9405021a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c4b68a98818f07ac63580bb014e105c13880c903d60c641f1891b1246239447989212192247c87e863b0bda032c210821b018e0f141488a19143a2b0490a87cf222259e48ec83f70482070c2de85bf303a16b465487870aba2e547d097031955031e1f180c903d630e456087cf018d108605d81eb180510768dd8ace861707ac63540c9814e03220f5c31907c602ec06580a706160fdc0f583c52f76108420e923928c2064c26d85452c9a45e226dc41704e2471220ec0a7019602ec18c830b07ee07ac20e89ff084307ac05380cb01760c6418583f717da10761e28ed3082e0c342c9967883d7107420b81ea883b0c2c1f1891b07ee0c6449188f30c76029ca6f97332f760d94859862f01920fd44f183b908390fd669d87d5061a425c1fa441da372570c3d2878722f21cbc854430b81960c6476983e3123624ac468892311ca23cc49090c9123e43f42f680bb014e0c2c20e92150faa1c4c10d82410486070c2de85bf0396073408689f713f610842d886a718f2103c26d84510c02581c4558a048d4f21dc83b873718e65094b6984508b630f8c48d89f513f2086c20f831901960f1449289411246239449090c9230e18ec05d80a7082e09c4559981b06aa039c087845118de45a440b84d325b25f8c35387050e4910864fd83c51da6105c21085b10f7e09c4372875f015251e443b840f18f116c62d88f7488a3114463a47138616189605d8bec883b0c2c1f1891b1256234420e83b918610c2e06583191da602ec0538417061a0c2c1e285932cf216c620788108b275a4c14883c504e205bc96882991c325afa185c0cb0632485418683e3123624ac46885ed0176029c2c9821b0616278c4ef80c91a7648e4bb197712399164e750842108ef0d445ef446594261a5a228cc71258e31ba223c21b1236247c87e8241039a072c49091870c76518411a8e1b006a02fcc25431987c6246c49588d1124623944798921230e247c87e863b0bda02ec065831908ca114463f844714122834088977528e247448cf96590b2651441d683b9006a064c0e185bd0b7e072c0e680bf0152084c53888150bf6320c41680011146122a228c3e3123624ac468892311e602ec06580a7082e0ec493e89592e524294a308833222228640c985fb08a216a2232c31907c6246c49588d1124623cc49090c9230e18ec05d80cb28a610742118833088e4a1420f85fb0c96271c60191d10326478c228c8af0f0e1e543f287bb147a1d7c3b2906e8633114415d83e3123624ac468892311ca24848c3891f21fa18ec2f680cb0632086ca3082350326038401a846507fa464c43b962524fa4f4c20e82410f8a04340a180bf141228341d681c30b7a072c0e68ab514e220540548c83105a20fc0bb8087023614ec246924f0d461d0a232c3e3123624848c3863b0632086c11a80e128c2064c22880bb0196029c2328c8d141e282c23b83ad18d2103c20b9763061a42cc1929679031e08ac1498271265600a4a8893b488ef103c5058a0f0c765d0455a8c692ec642cca40818f04560a4c0149511056248fa232c3e3123651840c9892311e617b406580a7082e0ec493e895907ee107c2fd85a9115e1e1c3ca939d0f7a4d643d2810d210245e4408431987c6246c49588d1124623cc49090c9230e18ec2f680bb0196514c20e83f70632513c5fb8787250a30342fd8af921662fb218cc3e3123624ac46880bb28a610741fb89212192461c31d80cb0faa30445fb89c9138e34ec942841f17da17ec18c8af9216511461f1891b08ee086c20b83c91242461c31d80bb014e1144a308235032603842c983f7083211941a8963718660c34a6b89cf12b254c419287e519ca310a232c41708c9164e48d892b11a249f420e83b9186511de20b81eb07c6246c49588d10176514c20e83f708ee105c1e48921230e18ec06587d51ee65eec18694df21664e2c0c782190d3606549958233046a40f40c980e1104e520488f95e088ef105c1e480bb28a6029c232c2711ee50f8e05384170c4a0f8a225c0a719150c2e1a8830a87c711dc06580a707c616c4232844b159a291452080a90b2631dc2d2829105661c3e2dc80a90b4a0f146f592bb065a237c0d5830f25a116e63f28d4f2e21164e0538a41148a34ec91c909518ed136e91c8d3b0c9a1c9c85496d91b1a5c42225c0cb08ca4854053870f014e5c5c10d840f24725eec20f85e70c7e2b3462296e10dda108c46488cb119a461c4798941046a1efc07087a52d2245e439b87530ee21db466a85470e46136c663844b199d119610d80cb014e5f4c2c985b90e26322c5228a41196225641fc8cd90bf6192cb9496f32302232446587870b7e461c47991e32426064c66391d11b961192389c5b90f9e029c2078d3b191629145208959083e17ec32583192eae478c02881ad2a2231dc91f82b1168516e605385b90e1f311496d8cb08b73105c1e480a72fa634ec6458c450dda256420f85fb0c96106c81e4593814e2b3218cc79b0f2a0c6223bc0bb014e105c09f82712e6d10c620797bb247234ec5228c77212e4254bb1977121525c5c622916522a65a8a1fad23121510f8e0538c0f0177032c05d85930c764d4c1fa843108ee16e45608a1d14320f8a2dcc477242a10c41fa863b26a630e4657886d077246d2218c3f50c764d4c3d4847708620f1490a891b1246) (q (ReplayFast.packedGroup 6 0x464041c9800232da065c0cb03920fd418c8c0e88070c3420294df21662fa49c586870f021e54bfb91e32eae06cc8ae91c28633100c0dd825f19ba522c2f384092faa532409d842d159a0eb41e3938d186e0c64652440384be074432596450bf6197c5209619081245221fac0cb01ed07265a280cb8392203c06580ba87b71bac2f8855f0f5225f475684630d9623940a3848c86b7161432c84790abe1baca2293e484f3428c76d40cb80ee5fa4065841f04c201dcbf4880f04f200aa18cc6ed06a6604213cc80f000232043d4863f000206949428791121226cc65391ad0dd6275418540cb84c2191c4078001005609e4065830b99721dd465a40cb8a26040c3a087a904c20744b2285ff0ce614ec00080cb22920fdc3fb8963230e0c6466f830b25522b4218cc001043e32d497b8f8f196d0c2e13081d10002337c97b95fd19c2064c8d2864101d24e4c129427984c20744b2285ff000232043d486592c32032c8a483f703d6087c3e4937312c6259445e88f302220f720f5c001194d07a63d4874103d2118c30541e98f5219543758ead08c650320e4c80f00b9055e1149152822317c490986eb06f61ee207bc001197903962048e11027654fa065c001144102ee0008c04814f04340ab405d80022cea015ccbf0003029c00081db082e00ac11d826f038e086c05d83bb019618ec48d8921124624ac07e918723ea234411a916f08460534559402b80ba00ac05d800107760394065863b12362484491918718d64b8c8e8841f03262edc27f8c6e81cb00041dd81db014e105c92481c3019651ac1fa841f0c9607aa065c0bb0a2100ae015805d03d202ec634405d81762fb2015c0a7191600040cd80cb0fde105c02e83bb03b6029c1e583db02223cac13a841323a604fc09481c5206e40a47828d69037209f473e802b0092014402c8ed5207202fc21781191082210c40b88c306b6100a065c05d0002029c33e974f19b9017606580a7191602ec0538bf30002066c0ed80a7082e49240e1854d10b64324942841f01ee0172065c0a7191600040cd83bb014e105ca4586a1083e192c60781db2492172c0e181d529c654ca064c6ed1ed102ee065821f000217d41dd81db014e5b240e4863b12361494ac78921124624ac1fb918723ea234497191d1046a107c0c980e10c9603243e79741176e49fc07283f509fe42745ca91e3180e28b45628c3d0b9204a405d851f0aed03961fb864b082e0f2c8a38a0b190607142fc80e52a65072606580012e9e0eec0538cdd0f9e072420f819d0e024b8c90e89a70f0e219443491870b7a16fc5668b9511fa23cca4488c9199e484c2118cc70ed21d7cadc928119a907260e480a70002032cba78cdd2d92303c20987cf148229142fa83bb0f3e495c5ca87230e5e1ca466792272446147c68b8acd19aa1cdc51e8541097e47acb6786e50dd61bb46638c4509fe02b414883910605072620b80a70002076c06596c9181e5d3c66e8413038a290410f83bb0796322c0cd94e1083e192c07295330b9217e428f8d17198e335439b86eb08c6151ca448869120218148e841c583aa088c90140e58f361e543f2903f1ff628f43ad9040819700041dd81db014e105c06482790616032c1378c0301fa227a065c0c904f21f3c185831918fe0fd45ca8cab0aaa236450d8a171236248486491870c7600042fa83bb03b6029c20b84130196107ca35819d1ada4d2c0e181c503923af422092030432614ca3680e521e9032e064841304f20c2c3e7831918fe0fd45ca8cab0aaa236461c8a19143a00041dd81db014e105c32580cb03d64c741aa920319522b0411198592c1261da1fac00107c71e1c3cf8df9083d0c66000938703d2300a185c0010bea076c0538417061a103cbf490b32a625eec137862f061648e41fa8689086a040c4e48a3d0a72071cc30430b8002076c1ed4279819200042fa81db014e105c658840f2fd209e4859826f01fa071c1148acd08620d544b0844a84f31f3c053830d081e5fa4a9883f12f76275c317811124720fd20f5c0010776172c0e18b6b23c507a648d8921230e18ec00083bb03b6029c20b947324fa066c0e185188223029c00081db04f1032e3e7879f24ae2e54391872f0e5232acab585551a4a345a063c291116902ee03a809f012607a497a81c3264d00061f1891b1242461c31d811123a2064ca388035018e04fc18c892311ca432448f90fd0bda032c0f580bb242a00040cc830b2eea0fe48cf9659038616f44fa89f92712114422384d30d2d0c2e31281eb87c6246c49091870c7604448e8819328e2038406381eb0632032c05d83c501520a4492985a505660cb4afb832f0f2e009c84b40bb818e0f8c48d8921230e18ec08891d1032651c401a813f0632247c87e85ed01964854000819901765dd41fc919f2cb24b6c1d681c313ba2784538844708ca30f205dc3e301762f7c23b92de82230c2c0f580cb0222031c18c83c50522287405485a50566494c387411183d630e493d83e2818f07ac18c83e31236248c47288f31242461c48f90fd0c7602ec06580a7082e09c406391d1032610841e295ef041a01d426d8111233e2b142de85bf242a122c88844db88420f8c48d8921230e18ec063947101c2087c18c80bb15324b0c5f6884d181110861f180c70bda1084088977507722a9a210c3e30176) (ReplayFast.packedGroup 6 0x2b8c483c907153925663308809005524e61ff8b9e80f717c403d49378dda30ea49ad4f51b59039639b80e4919f233c9df492f80022e8a493c001172d245e3a08b02922300041a8835515110f7e1fe83de8fd7153c3f5490d80022e92483c3ff15a123d60008a8a91bb00045d648db80022bea46cc14b02a2389a0a7c14f1d2920be48b882e919b00c416d84851aaa207a465c55515b9232611d826e918f0c7c88348b5838e17bc9ac4383870622d2461c0652d8522fe0d784fe917b05bc21a489f913e26ea45ad0631d0a120c82e48b3a5ae1e1484b48af808a0a8a44fc00114c122760ea8c5e886b10d421b93768f7b00441b5470f8e1e3742380c2c5059240f233ec7011ce23b140a7900c85830b0433e8fd28d2f1a5c8078ffb05c639c2344c6891f5a39c416d900e8c17182c3de8e7091370bac25680452cad1bde1378f8489831bdc26048958bba48b243dc16b29d121e622490fa9043034418e88208f7b1ef480646a18d423d8a438c4790afd21b603190d890b72e74c3f94ac90b30114b39484d8c3e625a160c67d05823eb2421d11f0f3e4f82420c61d2761209e278914c8ff31ae446d47f79dda37a21c1c38320be1214741438388fe1204743437786ee3edc1bc8f1e86ef0ddc1c18f2885830b0473844c189823b123e2c181102d1ef60a48efe8e4b081c0f985de8e031c94380476d8c92161a3a6c6b911191d166718c1e8e87197cc364735a68e096a393d10b17211c960a9814d1db5182e3058e8502963902350c6a11dd11c4e3c1837281e701146cf40f18096014c287400381e2000c07946cb827a1b2c892470f800e352a380ce3102a23a1237bc6f71c62050c72046f7828e053474c46cb80d204f2139c1531f01094612882728d4f383c6fd858f1ae11a860a38e4e8d2f1a5c74382dd20791a5e17082df1cf91536032804102da1532344c6891cbe0b847e0468985aa0b4c743467d9f460b4c15e8e6a8af311e42bc467988f2116a312c47909026214830460b82a6051c784460582de3e122d9c1cf2d8516c625685188b5b081413a4593806219dc40f4577893e44622a6d87f016a12acb614545808205b46b345138ac2144a290c0050111146636882f7124d144e2aa855b15c9144635e93bc89b702fc0a080ec8917122c1aa835318a9122e49b8ae088fb0104b3e4451974257945cf44038c2611f21f6c6eb16f10f7e1fd8a9a87bb601462843d587aa34141fc8cf087ab0ff41ff8ce087170884b78435b962a597c5a5430bacbe2fb2182cdd30bee190c5e640f783725774b4340bb800230ea015c02b00ee31da015c0bb185600aa05dc0bb01ee00ac182880f06160d66b218cb08617101418694df06b2066c0e383b51aba1534070885b064a22cc143838a860b00ac4078cdc805702ec07b8001005632f40008c8103b600040cd8959076a32ec32185f70bea590cb0d924d3112329c3c383f72a6a537a088c30f1c720d2a07bc11101ee31da13cc74d2bb503de07b827903760444bec80ba84f303dc08880bb061609e4b4a83ec84f309e464585fb29165a5466e835b076632c46229079117e4c7c48e886506f2070c1ea822f19e6050c566427996da2d3c3e4821b07fe597c4b188bd07be0c141ee8b35230e0fb41ad827906f2190411792ff16c90c2e07b830b0faa10141b0c30d1e420d8434d938a87db109c7be43d5a37e3d8a1b0c7d50c9617ec201435b9ee610a481b430b82222d1207bc0f7022302ec407811100ed09e6b2f896511e6258c8c3821b263e4a2c8e88379273907962c290a28223000464083ed03ca00ac00081110196261c0008279048a0c2a088c05d03ca00ac00080cb0bfe191c32c821b000204441ad8cb728420c2a1add2f70a2104463d4858508f21bac7c185870dee1a3ca5681c3039e0dbc7b78111129643f412083f729bd079602e802b06b607941f6435b8002032a0f2c21b000207944c3824504f20d6c65b8361194d0d6e0008733196a32e42b7845084f317c4375970d194d07962c282690bfe191c32c80010faa07941ad8cb7196a0f5407485590ad209e21adc55f08f217fc323800106b607b44cd8cb701d24eca0f2c7d50c8e1ccc33881e50a22086c00084da83cb1d143ea81e5091514460008cb489b711543a285ff14420d6c0e1920d2746456465c448ba7ce06b4a8f44478dd6501a220c0e1087224e21eac001196e508465c40cb967661ec56140bb8176203c64580bb101e303c06580bb101e066c0ed83b507aa06f4aa98f2a87ab0ed466e84410336076c1ea8427085653d42238acd0c9654242e5831b27d5111e0ed8f191ec606e4024804308635ecc75443d59ee6066cc4981db04c610a481b8acd086256d409d8cb119aa0f543a08fed06764102220c64b03b61f54203822707de1104215848a8883066c22384411ee5122e90394f30b964c64a9940bb8632032c05d80f688ef1e2c2df96ec88cb15042d94451898e608205dc0bb03b60f2c323819b03b6000401583b51bd23cac22881bd0cf21484132955f2efa440c2328ca7197232d44cf8cb688cb148432386590faa089c319967f0e3e1a548428e2c88a30004561961b2c421e2c2a78559196a32e4a348cb68883076c220444b8812616a223c40730b62b32220cf2b031210c67958ffb037235a40248e7d029a3b52210c19d11350fd60c295328633))) (q (ReplayFast.packedGroup 6 0x25fc48f89212192298c9bf909f0b96568446a92850376192ca9a48d5a1662c8a183c80b16722d1c183821f00ba29fc9618b3f11aa18ec48d8921230e47440c9951f167a1ea4bf88387242124ce02e8a7e91ab0c1c27981ba8e57069446a44d58a4a51cc0e19249194d0e3625e872a8637152c5a0430781ba2cb202ec05d060e000418c8525214e329a18cc0dd0631017602e830784c6037420495090b960c1c18d89ca860f554c21641c5991a0c1c64340dd942a5fa406e8001038a329a0e4c3a92dfa0e9a0e2ca1501ba087c50889e9038a1f3c90289230bde000456181c9083e1e7c3258b95196e279ca368c35196907269028921230e37e40ce878724aa2e540e441c5942a284406e821f13d20e3420f879f0f9e2e5492b864b240a24944a085ef0cc200045128a21196e155449981c5079e45ec4fa438d8f9e481449289411242432447691870c7600046fc819d1ada614c3c380e1144a28845ca8cb709b24d2c26a8cb513ea0a44b4580ad257a104c1c641c585220c94209830f038a543c1c6493381c224ccb3b438d86221f3c391872f244e201c33a87370719285600080dd18d9284633080dd102127d600089a9187527a606e805c93c70a5c1d549df85220e941d58189036e1fac97349cb84c61024a8489e929a925462ab955881bb202c06e467585660cd450a461386a65faa0ebc78703260eaa06ec1d70c76481423d89211246461c8fa80dd0c265fa433a90511966087c62383c105225a94ab881930d0e1a3c34d8a608ceb184cbf480dd03ae11ec204867507820a44b528deb2ae2064c343868f0d364e944a890bf195525460c992051242461c48f91ad0c761f2410f89d52702495411887370e7a1ce45178a3119960384262813b2d26107c1a6830f036e237a33ac63b240a248c8fa90512fd230e431d9205124647d4828891f235a1f2410f89d52702277c4f189dd13c2310439b873d0e7204ec262834b069a107c18791390c9614e44f3862f187a616439a461398f203740eb9205124611ec20480010c260f0421686750faa089c3088b2b0c96299c4fa467598d604fc902891f235a248c33080010f9227549c08b2b18e61cdc325813b2a460d2c4f3910518de4784644461383ae18ec50840dd83ae11ec4a88acf0cc2075c33a847b12a25fa4902891f235a2484204863b0ca2184c1e082912d4a37acab881930d0e1a3c34d93a5158e2b042aa87c9043e2754a3b93811592038439b813b065e5a4ca91834d2caa1fa406e857f11be12f4c2c94651595241e2fd89ca87bf0f7c483454d85da15322f2c5e52e010f66b4c83d894f710d4a934a77ae5e584a26dc02d09b5265e00095e492fb09844be42e98376265a079c2e901e511f60af847c94af48546d04a538bae346a288c5030a210a9634682a48d231a440dc484986a62122100c043040119a631c86689457373c6de488989ba2222447c375111d2666000978c92a31024a6a950930b6187c2e581c3075a2544a35819323c606ea33ac409133228ac33a8ace94574c8c52b447b8f0e1e7c52941dda40a248c8fa88e511e62484864891f0bde19442ad86eb2426077423d49998812266433a8ab2933318ec99186128fd704ec08193f48fbf0a6c1d580490649184e4da8aa68c231f7ca1d41d794562c940eb8b4682ab0a441e0815528ee01d40c98dfd05f65a9436b85b883af5fa44bf8921230e247c8d684090c761fac84f908103ae0f0414895f7032629dc10c86110c26087c12d9593270226642e585d10bb617745a687372bea1d0c0218049098129de31d823124aa038497c968a83af5fa431d85610fd642042f6953912fe24944a0892311e629c41d68b1d0dda44a452a87b90e6e265412d8787069a0d2c2e585d10bb617740eb82b9061e1d0c347829b2ae11fae4bf87eb123d28ae204863b14ee29ec542948d0cea616c5158b21075a1bb4a474a7b881229ec53f95390812098c09491e730b60eb453e853b291e1bb458e4a7d886a3b0497a4a77881229dc53dc67514fd29de9918a7e94ab0d4c37687b914aa1dca531c10d0276298a538d53914d346e458e47eb821a04ec3f58b4094c71fac5934a5794ae2ac2530d255274a334252bd205124618ec1de86ed13522174994819314ae2ba2477c19309fe3322262d2051242461c31d86510b0206746fc878d0f1223ac26288ee94af13fc0dd4a2b8a9615545b48a2b16cd29563c3872325a9294e6fc81ba88f716040ce8d6d122611ec0f14a51ac862d12501ca031979293e5c08001184928ee9618cb6946f308c0008b7e946b187c9284a33a30e339a516c3bd24d928464da8c30940f1cdc66d4a0380022eaa4f4c61f0b964faa4abc21f13d1224e449895694031b944d949ff85660bfa4fcc193036a4b2c0e081ba93eb31bc4f3c55f010223cc47291f513cd1c0e38181df13d7482cbf149e7a6f629a24f2d2851901275e34194b8939707e4b8949c784422eba4e2c00106ad20ce4198d48937706acb0749a78dd6151c693499d8bd206740f1499b8a9e462a088d081022200a24cbcc2100022df24c8ca8b131b0004561498b8be249624c4c93916e50c162ff8643036a1c5c1824113822630124c3c6eb216d261610d8c1292fb17fc9ed496f95f60ed45cb496d9c963da416d8f4092d73d94755814d1ca1259e72691331d4d25860a68ed692bf) (q (ReplayFast.packedGroup 6 0x17431d80010256041c09881230cca24848c3813714760714083898c826f18ec91a4131826e0714000841f0e563202091c56109aa547c22a81ad0261041e09581370bda087c0e2805d03a2197c31d800104ba46dc96489710156041c0c983ad02060f240ba841f038219944908923230e23cc18c87bf0dca08dc070954503a209740838103015646dc28e812302e50c6605587a52d2e288428e41c18aaa152c52f8bdd19fd05d609b812b00ba4b240c981d104ba041c0e2800102ea152c99a8c8082eb000465c412b8bda071431d800102562b6c3328921230e05d40c9986282eb01740ba841f02560c64375863b0bda00040e28adb0cca248c47288f303a2192c5db83ad038105d6095863b026e071400085ed15b605d218cc001038a32d20e0c5fb0422084ca038906825704dc2f681c500ba074431d800104ba46dc18c80a90256107c2fd95910c964c4c9ed83ad03821994491878f1969070629d8cfb12ba156c2638a5d14b64f7a095c137038a17b431d80010b1a04ac0bac1c10cc904ae0e2805d000214ec67d895d0ab604ac263853513da297452d85c702e90c6602e81d104ba46dc0e2800107920c6420f8a251442428218cc001038a18ec18c866319690c6600081c1924243244f24137898a017410f921503820c62098c97b0a9613540988adf026e42d218cc05d098a10f40e281d100024e2418c83ad158624dc4bf89251282248c47985610bda071400087bf0f4a586c3e78c3b140e44a218cc05d03a210f49c481c5000224dc00081c50bda131402e81d1087a4e2448d8ac318da158449289411256213c49090c9219e029403a9215083e11e410f83d30cbe1984c3287cf06321e1c1d383ab172a4f0c9f084070a5e3144074946d0b1e41ec770857b301a0f82297c91b1256213c000835312a232da18cc561279a30ec894835306320572098c53b0ac2152c26a88ad15be00a409890b489ab1584465443d887a064c262863b0bda00040e28adb30a1131602e8661038a268c408443d80ba485420f8581098a1f3c29783c5057618ec2f68001038a135456d8665124623cc49090c911da247c1ba821f07a6076c32f86610ca2155c3c394a9279a068c4c68c6d05220e8cafb93c3003e0044111843d118a12f43f38632887b10bc00087cb0f9a10f437386eb0dd22964340944310fa134c074923b0d5615fc0828eb6887b10bc3dd87b90f56287c65a83bf087a24c22abc05d0a5e00040e2832d18d914be31d85ed0002071426a8adb0cca24944a0892311ca23cc26286610dfe313c3e7852f0f0e32d45619245187514be297857f20c514be3268b950fda600c9f744d5838a0174000825d2bf2313c92144c5838a6192212c7b10f5e425c3e78b950ffe16421f2c6ef0106506a18cc7730e0a22220e0c193038109ce142827f0749095689a832e838318ec11981c1272d05d60e8825d236e1b6c2978253044648ac212954b1b5e0f940ba41078256041a0e2c80b0812017412f81c5078e10b20e2c40900ba09541e1827304be53d40e8917304b2018418395cf06d607fc0e2813f0cc204ecaec85610fd6029437f857d1ee23d247c88f1b06fa556a139c40900ba573c12a83c304be53d41b5828d0c6218bc315861f03a245cc12c81c50cbe04ec09a81032bb200a4b2281bb063215842628561020604fc33082730afa15ec30085c1089a12dc5b7819300921764494850f0f0e30c43c28d3884e73d9c1398e84898b1bfc0ca9549295e170402488348633017412f81d1051a096409d95d9020653d48b981350052071412a83190c56197c33084c5027e101c025804f18ce28ac2e0814d02a215f474244c58c6218ac30f89150dfe0654aa490e30c0252bca5692f31b39101e37f860124e50c6602e828d0c56097c0e88259027e197c330834100d604ecbfa96c30c0215842be8f911f2a1d7c7b3425588120952183c0452edd096e12d86fe84ab095402e41c5881201740e283c704a9096e0ca954928dd095612f842c838b102402e81c501ba2a9c12f81d1051a53d412c861f021a04ec09a81032bb261dcb2281bb259e069491941c581ba017412f81d1078649040dd825510be097c20494f50389095612d80dd00ba097c0e883c3248206ec1e195cf04be074420494c9026a53d412a82110c0202d400880452bed096e02e825f03a20f0c92081bb01ba08340d5825583620716a64813b021a1fac4c1815b1301066e3ab902281bb5f5402ec19b038a037402e8a770cc2000426a41c58002017459d419b863201764058307240a248c8fa81c5033623cc02e8407044e1f541f883ef01ba18ec1da946717924e7c4d494890dd63af40e181bb0f0e1b9403a825504b6192ca9a83330676171c2e485f90dc610ac8798c3c838b071402ec30700ba18ec9028921124623cc8fa84c5033614946598ac11bc20ed49cf81bb1d7a1e1cb3191e10bf232acbab84390aae4f22262c0dd060e4dac63f863b01ba0c1c02e8c69240a247c8d6892323ea2ad446a8409043e1f243d487f1141e28245058a0d0e6e1ce439e8741098a321c0dd813b0c96427c1a5834d13ce0c3c1588c83005217e4149951b2a661f9419748d5a0a230ca0e2c307240a247c06e8227081231a41868d1d213e043409d81c4860f23543e78307044e520c59248d5968e0c1c2038227216624cc06e87d507de) (ReplayFast.packedGroup 6 0x1f244ea88c5270212f439b8c0b0f26301cbf881e30f0e0cb45ef4363901606ec09b8c030bc618ec333891f235a04dc1858bf482b7202c0c140438cc204dc005813f04da06ec2f1863b0cce24844919187219247d41b1819d07c6056c6b68439086e10041e096a5018e0a4402187df25de10b2200c1370c76100410f823128da03849f9905117c910de00581bb0bc618ec333892323ea0d8c0ad84371016198409b813f04da59741fb8bef235e2fd221bc63b20a230c2200d05117c10d8e40581370c760d8c1d683c1030629c458d43638376178c005880b0c76199c48f91ad0cc204dc09f826d085a0fdc1b1818383062d1a1b1cb0f26e62c6a1afc18316a10c6e09b8bf7052f31fc8dd8c8c847b0c349c541a1a1fa4ce40d09437098610040e681cb1181078e04193c083bb0d4ca2d41c180ea1bac4f541a38376178c005908f02b62c920c1d1bb1671056e49191f51242461c48f90fd043606740e3935d3026614a005c1bb0016056c0c1813709e62a5a0c1d1ab02b6002c55a415b82b606ec8d581bb211e248c479800b0306178c0d1880b2fca47741d683c72ab61efa0d1c1bb02b6002c847892114662cb20adc1bb0016048e279813717ed002e005812310162b3a091c00b030606ec2f1863b087a423c48f8921124623f48d690c911e6048c1e18ed308ce25e43d484050346028c50281d3022e2b240ad89fd021a581c56241a3801606ec2f18183087a18ec3f7908f1242432409189251282101449188f3154e1ea437687b90f0e077456489790786119c769842d0382078c0d18a05047a48fc559423d802e357c0328d3f0d2d078e32d87d508ce3b4c8ec83ab06ca06c40fe81f903da281400b84732c16357c3d985df0c4e18aca96853883bb1bb43a0854b0ed61c8c55992d5216507062f187a9211e248c4798aa70dda1ee43c3892112f218ec86484671da604340ad8ac9027228140d1d2bb1565048e1e987a912e625dc1af8a7e81470a5c0518cc50261045e09c81228017060c8f481830016045c0dd837507a6202c0ccd08f12462d1c5238a4b03c5045e09b8b708017060c0e091e9037618ec3d4800b075a0f04a7f8a68801706ec2f187a9211e248c4798921219218ec0058117015a066421b95ed0205066620287d51c0210b401281bb06c651e4b8384c4822f1ea40dd83d306ea423c49090c9033235b40ee842f144e045a0ccc7d5080a10b401281bb0bc618ec4ca8b3d06c65fc43c384c4801706ec1e983750f52002c58e89e113ba08f2005c1bb080a10b43d4908f0c76483c28e81bb0bc61bb431d87a9241e423c49289411242432448f91ad000211e40cc831b1682002c3a0939b034614ba0ccd5ed23962caa005c5e30f52423c49188f30dda1ee431d920f1326263c49289411242432448f91ad06362d04005874127360664297c76b0f8e432c44492b68a3b178c3d4892311e61bb43dc87870dfe2cf42ad869702e21354acf80b689ab011402183aa8383060c8f484d50782070409b863b136a2f7a26ac1830376178c31d8667124243240e0847b03760674202842d004a1f542f181370c7627244d48bdf098a0d8e01287d52ada0d8c8ec83ef052e44da1b1c00106c65e9c9508b2a898b10141d3964707560d941b182971932544404982b128f20d341a286d1287904ceb2a8347027204ccb064467850a09fc8ec443d826e2a621adc6ff2eb9078e0f181168307202c0dd835b087a060c9a6435f89e608f60ee811683070d6c0c18cb2822f423c49191f5124243248c3891f21fa086c2f1819d1bf2071c9ae98531ada26a408b41e38dd637e40ee87b52651060e0dd835b087a423c48f90fd0436060c1e181e3158202ac13390cd03864f1cad141e38376423c48f892311ca24848648ac107861ea48d688fd04ce32a44f982792b460fdc6568cab2ce244b20c1c1bb06b610f41ba84c508f2178c847892323ea24848649187123e43f410d863b1436285c59c819d1bf2071c9ae89b530a635b408bc78903c6617c05f81832f85002e3c687890f5246b42f185810ca21d040ad939b022a44b411e81170f8e002c48984671045060e01c882b1152204c1af8182898b06ec1ad87a916720774654443d82ea0d6e0dd835b098a04dc608843d026e135428e813704ce44c45fb81a514724cd226ac1370c76301cbf8879117ed10f621e908f2376248445897ae887b087c2c081370c76194421e84d50f9214bc395908f123e46b446289d5097a57b45ff452f8f5204dc3958b0b03ba2fea1adc35b0a5e46ec2ab8ace8b1b123c80e82dd2089155e8dd826713f238dc90d88fe8a5f04dc608835b037604dc54c85e3026e18ec3d4894f04ce1f241e195a307ee541c29d87a92b1a152c6038601015644c470c8c5702f6274ca88435b86b606ec8dd924a887f10fc3c693cc86b7087c0dd813706b6462458d435b843e06ec09b835b231229e21adc21f0c761f2432881bb0b02423c48f88c5097a248c47288f3124243248c391ad026e255c3e487a913aa4e0458b87372bda50940968b1306b6461496392128a3b1cac54b44d5826e2a5c2928a78898b46ec3958c8c887b04dc3958c00863346ec54c42378aaa541a0e0c137161905d66018137838a017400090a6826306c44f1412b80022792091c4731b31017600081c500ba329a083c1992f6d01762f6821f038a)))) (q (q (ReplayFast.packedGroup 6 0x56c1e083c31639056e0ab810303460a5c1e3828d00ba056c586429782ae040c0d18c45187201745ef91bb1016311a146c80b0055068e57d83c71709040e407828d0206055c1d681a3052e109c18c842f0987144c2fa87a900fe303c1a986ed0f1660443df8cc719aa254ca34884b264a333a217c3ad0f5204d218ccacd00ba0c62213c7a9158204d4658429787860aec1d6953916722d1402e91bb085d068e0ab8103051a202c1e183ad168e0a5c03f8cdd00ba18ec0d18c10851b0eb44058a8b1756534409a410382ae202c081880f051a04dc015428d875a0a3421387a9098604d40154557a37600aa261c3190055109e1d68613052f2bd4a4d9556851b32cc376823d0f521efc2f6802a847b25548ea8d8e82070aec08183cc826b17b437692c52b31040e215880b02ae203c1d68427052e0744a7a828d2992187c09a813b02065764c3b964503762eac2f18a8b175a08f42b096b5174d0a5e5cf82970a622eaa14bcb81052e130a298ca8b0a5f455c5d64513a77e071cb3744c39eca0ffc5b9429786a62a1a11ec353151508d60ca8e6e82af101411a87d502ad08d620290b325aa08a4a6f830d0faa003cbdd8235047a0a5c1e68365071e520407d8307068a04b40819340860f357cab14297a1664b54394880f085608a418687d5001e5eec5ca8235101608f41e181272716119cb8a868f0d3606ec8f8875524565b34aa5832309860c1c14b44c383761bfc261451181f606e4b3b44678faa2e5432598810b5242a4288836380a20fa214bcb83171e2e2cb328b88846b203c14b8235047a0d8c23343938736339214bc235052e0e4ca604297880a5fa411a8363046a0f0c13687d5001e2e5411e81bb21660c34a6f92d521060e3c192845f29d2130c8b3955d2cd508d63ea880b047a1014859830d29be055c1e6800f04524e2c14b8b95101e1a3c34a869b032a10ac8f887550a5e0d142948139193208d423343078016311211ac531064a447c1838a2b096a08d463381510a262b32298c04b29d22452297cd792eaa449cb36451d89ee240a279c5e90b290dbe3c09688838300641b7401f878600aa007c023002e003c00f81c089873c544b682d505a63952233cc4500162e1221ec54b0ac22a4221bc637237110be58c8af72aae2c22200cfbd06fa40aa11ec4050479055e186948302ae0faa1f2d535225654ca11ec0c30c961f541e383c1047a42a45ca83e52b0e0f8a1f2c7d507ca03dc024948087cb192c8549677290108f63ea879504790a5ea9885fb3102478c88f805127760c9414b832687c754c41498ce52bba4eea1b1c405061a5304b99839307220e3c8f185ab064e0c942fc8510852f140cc0642359f223d541648f6683835eecb3a41a38bde071c431950c834317bc0e391f72a1906663cc95d482ab0a44158925d0755048e2ad86eb263a17b438140e38faa520a021d07918fd002e02181bb0bc618ec005866712424324942812301c6086c9618c84824706ec2f1863b0cce248486492850086048c6348133880a396a091c0e30376178c31d866712424324942880b00860a5a071c043024606ea021c0430cc218ec0dd85e3001604fc40586671242070407187d5080a38047908561230e086c073891f07a60dd40008155149631e40cc8a47149a3344a6091cb061a5ccc1e181a128da0d945e98cd70326425c3f291fd0ea24aec099415581c6002c2b081bb0bc618ec33389251282248c47987d50f520554a418a551b4e038407492a1187d055600581bb0bc618ec33380e3043624848c3813f253608d2071c1bb0bc618ec00581550346055432685610cce24944a0892311e6247c47e90fd101631e44fd89c10f5231cc1b18c3106a644a407187370f2631ba1b1c7d5080a38047908363022e28120aac40502a907060dd81c112521e1c09b804307c61f5400581bb0bc604dc6048bed28da0864a4143e38faa2e545f643638786028a0e0c043037606740c9863b026e178c0058667124a250449188f30ac22c341e187d5101630445f687a9290647f452a8bde82ab5fdc3998dd481c745a4b8797f0808706ec2f1863b0cce24848c380e32596202c0e08cb30382064c07181bb0bc618ec0058667123e23f487e80430786270465687a918d6055461c96a505221e1cafb97f1039e14c20aac5610326178c31d8667124a250449188e511e604fc1a991290dda055439b87b919521e4c3c3846b19564aec1d595f501d24f840828e1c82ab178c2ae8154838306ec31d800b01c646ec10d80430786202c0f181c123da33420e0ca4d0ac2064c2f18667124a2504495884f12462394479891f21fa1ccc1b18c472d4a0a443c387972bee0c9c0e78311271213a40e08cc886c7064c1a9912902aa1cdc664879319ae50dc4cd81c3308d078e4058c7882ab0f9492240e386c618ec0dd85e30016199c09b880b02aa24a4601863b124243242f192b70d5a10e42178787230e247c8d68581026e194410f823128da038407193f3185a27443c487c913aa2314a26938082ab04dc601880b06c6010c09b8c110c7604dc0dd800b0326087c0f185610bc60f0c33389212192119c495884f123e46b409f85810cc219443e491af13aa23149c084bd0e6e27246048c0b01d25954086815511760d4c70a41e3901630442b085e30cce24ac427892311ca247c8d685810ca2) (q (ReplayFast.packedGroup 6 0x716096934e834b156c5d1415b82b6531a0d1d2b30a7105564b288e50b1904d61488155043a0c3c4dc41338c52188ca5692d6821f008400981052139039e8b28d3f0755028e2fd911f22e259ccc4040438f5218ec90897f1070e4a52004c80f0086002400f80e71016043c3d48133026a028c0d18bab1482291401581a5077a311414881c50f0e16e43cf82b303760bf40ce863f140107164058bab196200ac148821f021e1f245228a41003e102409a86552ae25a94343868f03264e94667864124aa1194432886f19aa46b409d93810e6e277cb2a81bb097a18520d2ccb1148a29043d4801f09861e2c6228cc7052206942dc82b3079906961488cb1043e291400f95712d4a1a1c3478193274a333c92a886923ea522430681e08347039c00f80430812002405181350266202c08787a9038a422c4d689b1173e247c49187c9235a23cc4ea9381082e2e9c39b8b85027607741a6834b213e0a4c159831103465c444ef95f709aa5e9c26041a3972e2f241da81a3037504d65458137159904ce57d81371689043e66e81c51759039e004804304d9028e071880f2a6d010e004880f04be010c60780431016203c66e87a9148628fc5228a41159a028c10d86570012097c21481331bee32c4122855726e6498c83c891d0f92335490a89630b6e072c0e688651276043408781bb01ce205c31f88eb097a04d466796550856495439b87510e96064c8949711065a311209accd509a642d44288cc70e0e1ce42af94fc8267203c5228a410436007c071830d29be0d84099861f04522f4c0dd8ccf0e461f946698cd5034a322c3ef8365140a4bec09a9096834b179c3c881a52b3504d615b8344814753bc021c00904be202c21480430146002c31d85fb06c22a646088c030ac225fc3e4821f123e248449192c3235a461c47988e5181227549c091d118161cdc0c98793088e301a051c0430012097c5b9404388ce0024214880b0146002c1b0897f124623cc48f88fd21fa17ec90a863b0436007c2f6841d125a27043d480431432287465681351872045c28987870f361e54bf187b919521b94057846b060212dc15985a30d3a433c3a584cd2c91144e50e8a19242a086c1ad85a90526064c0d690cb28da00a40708cab061e60fa09ac3b302690d8690a87d506c110764bf892311ca23cc4909187001617ec325863b0ac22934524841d19664744961819319a2169c2239364883b4854325841c8147119c2b080090852202c407801f0a261f5407197bb061a2eb44d885ed2f02534448f8923124a43f447e88f31282270452a8ba7170a045c89b80a3052661045cb83252fee4c542c14467801210a44058a8b00164854325863b159e25e44ba892d158210763ea80e3061a537c5f4938b30821e04233971d2fb644da20bc5f514590026004825b803e46c2004c25b0012203c60743bf8f5217b4a47860716c1096e12d8009003e202c5cc842d081210b41fb8c110ac217b43d48b730c76541c601425b8012007c21684091531060e1d991b88013203c00f8b99083a202c289821b003e10b41fb8b99082e060ca458cb1148628fc66e931f2c8641e448e85570386072c0e68b4510ca043c1ba8009248206ec073881310fa22dc12d8c45077e0a241488f4284b70aec1a986ed1b02096c7b441838ac217b400592a31292060c2fd81c31f4e0842289cb9f0a5e2eaa20ec80b003e2e644078a8b15821074566442f99ca160a215c53b0aa64db457341d7ae42075c9a543cd8de60bf21c5c657071635ea1e1c3b515f50d7e3b1900e86b74bf48e98582851b026c9fc423d812e41fa10ec3ab03120e920eec1dd0bb611cc4a141dda17614e4317873482b7071c43a91f51339055e2af81dc8207007c5cc40dd8fb644dc1f840c38b8e176c10a405d947a201a00fc01f078e08741e08157075a017406181370519030e14680c30a4a2c348dd880b168d030e11e8b3880bb017400f80c302b6203c5d580dd02060c664058ba5175a366c5b940dd8856007c02e80ff0e660cbc17a80dd0c1d08f6a76817481cb2d3c1af8b0e81bb007c02e832f06560bcc6f9401f901e037462280dd1016017400f97d5047a522c1d683190f92098c3768b450bea1efc4a591ad13aa1fc40728cd4863303744058cdc847b03740ab8cb0803f03744058319003e303c0ab823d14a2337211ec3ad19ee2d3c3d486ed0bea08f43df401f81ba202c00f831881bb0174405831901ba0d6c0ab8c3917be18ec4968c4686b7017418c880b06b6002c06e81570c760eb41e683c3084e2c344da8c10884f18ec8dd8b4710ba23bc4d443c38c7632cc3d491b886b7049c133835a86332eac02e880b06320f0c0ab83ad170a2e7c4d889ad175a2bec3e485f529a21bb43df96b116c225545b983f70252272c8ea826314fa06ec29d8c4c86332eac4058bad06320f34bea805c86332e5c5b983cd02ae2e7c02e81270bda47ecb8642978f7a542a0adc9b11395040e0ab8b9e80bb203c0ab83ad02b6040c06183c1043a068c146852500ba5c9c60141a38c96076c5458b9f0bea2eac98e908b1746247c49185f9235a23cc14b8b7310162eb43e4939b289e10240d18ba6852f202c298410382b6040c0ab83ad170a0a5c6228aa70bea246c02e800b12462f7c32591f513ce4a7c61a8c3c852f076c1e641a38f0e4ceca99415b8206) (ReplayFast.packedGroup 6 0x1f6217ec01521b50a6600a894284f3005486e4273802a425a136c0150d3900a600a802884cf170c2e8821481bb005406e42638d6e01da12fc30d001509161ba858325fa06240dc82450b05096e60e800116f509160f691fe846f33ec67e85471a0d02ee05d8b8483c70ccc0b941e195e207842a5854f15d907865788aeb0ac234620eecf992b310716bb1800a834b00044d04183830606860048a20833700044df4183800226b20bad09d00150556193800a824f5fdc00540778c3a5412021c015050646a2013d15f06e21e0c3f64015802a0026004800a80470774439401d8656002a00ac015004e008c00e8a25000249ba015c1c502e5003e3a892aa80172e4c007800b00562e4c0218001024d010e63b800b972604dc5f68b93001e00046368c690bda5c7c48f91ad026e002c635830b03c5002e0008c6d0c76202c63c87a9030630c40008c6d080a202c63c87d52e4e2c940058a570c9627ec4fb85ed2e3e247c47e90fd078e477455985611382010c6398c6f022e02bcbed913719320c0c30883ef06d2512a007c07718ee2e4c03b8155026e246c4928941124623cc49091870c760004636800b13ee27ec5928bed116a4a8c08683f708f6202c3258c790f5236e43ea90a91c021c8c20b8c310782003c2628193036e2ab40d08a0501c201d4158817728f20d3429d91a682ab01dc5c9800118da31dc90a800a826b0c5c9b04127901a31b2081c495094a177a07bcd0300022f3a072c0011795038e32596d4818f4b6c5274025804a1d8c3ae9026804b066c810401f803e050c0a58ed6803f3c1c0a88e96801f597490a826c8013007c007880f01ca202c0048cdd181e0d645a2400984be002200fc009003e099c21683f701ee48540dd880b024e253c007880f01ca07840639215313634540128cdc818f002409380f7129e099c00f82911c6e02a4b5b8dab053206acb5f9782804b316c37f8cb1198e311466793730876154c0aa400f81ee0094325879f2fee007c99881af036e09cc3ea92570012040c214800f29be07141b28395247e520418388bd0269009612280f7003e009400480e3080a0c34a6f9733045608a41b28bd30fca1f7c0e280c7060e48fa07bc0e5101600aca7780e5803e00240ba80f7034a202c11b800b04b6098c31d81370cc246bc07292a31805098e3d4863b026e002c004801f04c609e49078e15187109e609b866101ca46ec586425b826e304412d82638f3e09cc14886171b5655c410e869b2f4a26e212dccb3084e311a11bc80b034a05d4004801f08962eb45b989391b7e2bea0d2c00904ce096c07b9215037618dc0058009003e202ca688267085a0fdc4a781270bda05d40d281e104c62dd411b8b7a83c303fc32687332cb60782131c6370bda098c48f8921124646b486488e52cbe2ec413c8bb284c7198c2058bc283c3485407f864d0e664274197832b222a0c3c990850f272a0e5c1d0862f2c1d069607b9215001627c207bc17501ee202c18d80f7172d05d60ba800b0c961f544058009003e06943cf925704e65fdc998872f0e5206dc0d780e31732101418691cb29be0714115834506ca0e541a58d5f29021d54273816f271d06960ba800b0c9609143ea8009139e038c202830d04526104854851129020f8ca6c829e82eb05d432587d501ee002400f8b970f3e495c13997f726621cbc0db81af01c62e6420294df038a08ac1b28395247e52046af816f086a139a0bac1bb0c6e27c43d4824501ee007c5cb8405061a537cb998bd315f6483c3f28b850fbe031a07bc0f703c20694131813702ea1494586426384c603dc0f087ef034a04dc33091bb2e4e039207bc1a5001607843ea83750012007c4e780e3080a03da0f0c1a50016192c004801f024e0dd412281e105fa06b40d9819304ce17b41b090cb111e0384b5b81c51afd0d860d28009003e049c09b824504ce10b41fb82630c7617b43d48c03180e156ca83431984560c4c71642638632098c0d2880b06c214945a34361826e2d44b938c1a8633040c3ea81a50016098c1ba8009003e10a44e780e301ef0c3411498410faa192c1ba90a9085e144407b94d92901098e0d2800b0c960dd4004801f04ce10b4405812703c2098c17e836331021f94195832f01460cdc6bf42fd8bf6002400f8b8d2989098e2fd80fb298a06b413141e18012099c32580ff0e661154b2d909d065e028c71b80a903c1098e0c9813701c203d413185ed2195098e4ec89db0d21069600481a504bf098c12d41a593e2069417e83191312097a18cc1a513e20bf43d4836115f606eca6983b5266e0c645ba89391b7d0bf64f887a9034a0bf457d83b524222e8a12fcafb076a36fc1f6825f16f10bf64f887a9034a0dd4004801f05fa02b4929810306c206ec4de85f91b962bec1da83870f0e52445d243878c961f5421483e486c32f2457d42fd8faa17b44f887a9034a0dd400f8b852b021bb43df894b12aa46b48ea82fd0376192c2fc94b3030619ac1fb86070a760f949c087e50e6e1d6482442fd93e21ea40d29581086e2e120d2c00904ce096c122800913e2049c0d282fc83c306b4bca41a5801238dc0c9801f024e5adc0548267034a06ec2fd81ad03664b4c0f041a5834a4cd217ec5ed23f62e7cb868b7284bf156c1df42458012007c8ee41e1af06008c93741dda192461cc2991411ad9))) (q (ReplayFast.packedGroup 6 0x37fc01e86a90076135ca1a8898851f0c8c147410986ba042438746a786ba1a9c2e185cd096e001c6a5829106460a86adb82a08d4f374431586a70e6621440b78d8690a309fc2c585cd0b86214425947338b0a2b2c1ae858500120a44399410989160422428c095070d1cce1a9835518a518ae387835c870318ac313858b012a059c06f802886bb0e04bcd804506ba09fc2c585c30e662164b4187e500521fde187801c8e6728a41c080450b0a1cccb4282f30fee1a9c8d947f7924e0ec46f4473386ba0e04022827f0b1600743998099061e00a2399c0090b9a170c1c0979b0962361c0b893ae870300242e185cd096e1ae42c485850f4628a42e88381219e161435387f703750e062e185cd096e0bd41e4435d9e9e0024a4e85cd0b860d7425b86b90b0a16241c0435da93a16242c2835d052a0e063d186290c321fb21aec5cd0b865e6c258816d1ba25274b658e030e665b2ca4e85852ca21d944888de51aee0d741c08c9a8e671d9471142a19c0e0a846e8448b8c4e186424584d50a1d122e428856f0ae209fc31485850b1617342e886190b86012c191844b10b6026425b885d0916433c42b87ec8917002413885850b16552c14880091ba224442458733026e0d4c5c3485dabe25d941cd89a490b70024428856f0ae209d46c348518c4e186428383230a1106ee0dd8b5900022c1241dc585297920d62aa8561151d208e3f8821d0312204e97e87d89023245c583437187220dc2407c2b70dc520361718a6c8fe30eac2c187d8887b1fc421e854f17a9202e2c5818709dd04e623981390a651fc621e8a928fdf21b405847df924e2e6a34dc69b1915008e10d8023298d14fe29f93068fb3249c3e6c00919011c7e19a81548d0b1c7c38a815486b708741ad45eb8bd64a9a33ac6850ce900561418014853f0a7c1924531801214c23e5c18306351dce140877282630f1409847c7850a1df413642a58d320a92217c4e9085d1ef617c885a8f6b002440847ab8202053a0a2c26d2a3200a200fc01f1d863bf40a28ffe8e8f018402146e78dce1d1c74781511dcd1d1e0a5947e8d2320ec7b38eeb028e394a0a7c293065d05260a48e850d221d1c71f41498292053a3c9c79930e109ae004826a8f231354285478d826e2e1a3b9c0cd00d600a23a5c32b07e51d1e6ac88d88e870eec46d473d87621cd665e813717411cce57081371519148e291982e86f31ccc39a90031fee0de479247358e6a1ce41bc8f270eae3c8a39cd0010eae401239acff90eae3fd2399c7330eb61d9479c903306f2413a399d04d0e660de479b875f1e751cce818875f20691cc61588028816f11e405b472f83f209d2395cfcb09063992394c1f1040645aa386c307100d1c1e1e483cb03fe0bfa382c2d11cf11a460a581451c5d05260a48690829f3a740a9814e8cef19dc75a46e991f21ba416d8faa84af095c68547038cb65ce2374c2e111f11b9e7b38eaf02863baa36dc5550ab22b822a5c001174d03962aa854b01ca1b6a2adc55b1a0e153c570455b8ac2152c56f4237846e00042ad46db8aaa152c67f41dd8bda0772356c1ad00511aae0008b068d3b17bc95f469b826e2e5a34bc03105111a466ac8e9d02823b2a31bc0090c6d156e2ad8bd50a8e2f1a2adc55b0a962f12340c7732af619aa31bc64d0c6e557c40846378d0218dc408468d87de094a31bc4d50c6d1a0688a977d102119d634684c906c1199e09b8a028ccb1b8c136465187360e3c999431985963f4a005c3190015038e071800a8c9f1c34005410f821e002a31bd25b0015112e225800a8c3b4404005425584aa002a28ec51d00151096212800a8393072400543e987d2002a30bd68b00150446088800a885f10bc00544298852002a229c453001518569a2800a865b0cb40054613a542002a208c4110015109e213800a883b10740054611a7da002a306d6930015102e205800a8c0f4aec00545e9a162002a2e0cbe7001516e6557800a8813102400545b7a9ae002a2d2c5a5001516ae95e800a8b2b4fcc0054591acd6002a2c6d4df0015155ebd0800a870f0e1c00545399b92002a298c64f00150f5e1eb800a8a5f42cc005427384e6002a289c72900150c8e191800a85270a4c005429b8536002a18ec31d00150c86190800a82030404005431f863e002a188c31100150c5618a800a861f0c3c00540f981f2002a148c29100150cbe197800a86530ca400545118e62002a274c72f00150a5614a800a853b0a740054325864a002a07ac0f5001503ee07d800a86270c4c00544e7972a002a26ac73300150e2e3e4838a81ff03fc00544c5afd2002a261c3b922f913060e883c51156084411e81ab0fd611eebfd802888cf191c3f641358dae34fa00ac015026904ce00a813288ab005497d444b802a59ea212c0150849111e00a8674886b005449a4111802a0442217c015116510b600a87428857005439a4429802a16e2152c0150549104600a8410884f0054273441d802a4e9220bc01530ed102e00a8d38881300545a14405802a5c421f7c015268d0fb600a945e87cb005490643e3802a32621e6c0152f610f1e00a964087830054b6c43bf802a1d1a1dac01509d10e1e00a961486c700546e34361802a4e821acc0152b2d0cae00a9136864f0054a25431b802a4b5a18bc01524b90c3600a925e861700549134307802a) (q (ReplayFast.packedGroup 6 0x40fa15ec339057a3f8a19cc05f0666055215ec32f2022021c7e196df0a0a0af20a7c53b2c65021e0a7901080bf40440a78f0d2022017c74481471f860b4c0188059065e0ce40ed8087105a21fc15e43398a7602340048f852c6609d215ec81f04ee41aca3d906082ff153481f405fa022017c0a7c76120c9017e197804102aa0344387853b00be01940148009011a0cc484f8f852c6609c202fc14f05760cbc7868fc31fc6017c6b9888b10fe14ec046827720c213e425096330afd053e197815501a240447868fc3011a053c7f1805f057a35cc445887f04ee4f54830414f865e01040aa80d10e1e02347038e0900ca595c9818029095616ca077c4790f4d0236046906f202203bc19787610c0a4192077c8f52022023483780ef1fc60d240a782bb058e0b24744817f20d5077e25386fe82ff1d84b549064829f23d4786805f202202348378e25112220c4422876120ca0c7442e8e8911ea3c3409f8edd02e602fc45180092c5204640ed88c881df04d4456808d811a3f8c077813520d602347f18f85066a00740b7888920c903be046871f1fc502367c2808d02de3b740b88e89005a404416388f51e1a02fc00e832f0b9e017c09f83af1ef2021c23c81db0ff20bd4148814f207e077c798833906ae2284077817f03710ebe4168831106e229c4e284da811b173c47a808d02ee0cbc17b874c811b41942e788f51e1a404409f816b1d120b1c07f86250a2a3f0c18e86b91fe2246441588a1011a3de41ab802f00023cc44db903f075e249c1488b848a2b0b1c02f8031011220ac416912110fe14522e7cf8520d6173c744901102e223fa19cc4190672415a2e7d01111ea3c341548891108a20c4164805f027e01d47c289031dba05dc19780bf2f862064451811908f241840ed823b223215cc2e7490382de23fe3b4906491eb23d47c28161003a4194808833b0ec241ba47ac1691f0921760b88f848def05b4a3e832e8b9f002437b45cd8b9e17321bbd2fd06ed1fee2fd951b07c90b8e17187fa8dd31ba442e47fbaafe1fec7348e5c8ff70b6c3fd48ef89de214a471c1c31a224e72079c041019a03ca46cc7790f4522be17988ae91ab0cec19c82588cef00dc33b452389da148a31bc26f0c6e09d2465c04f1fa12316347868711830c6c27348bda01a471c80948bb8b92503a45bc5ff0429199e419866708a122d60fd81ff12d522ce35a836291630b0c7ec479b8f2a1e6c136435f91621d9c1af48b1a0c61d9480648ada02241ac3af906e91534f8497b9114911f1d8c444c769202121d60d985fb0479199632d90908bdf17bc8fc45cd8b9a162433242e3aafe0b64171485d9cfe56c472e47e78c7253da383c009174107761d881dc8d5b1ab410f89848d5b271c5bb41b383661ab2327c0a929d1156e1b793fe8a57061caa5443d83a210521cfca370aaa096a11cc02d010d080e1d88ba0826b0bac09a41f18012280a0a7c0fb029d0056113840d1c0200541f84145887a00042ad412181ae033419440db8052022e06d90f080930e7c1e488090fca0e7c0a281bd03fe07c410181fb0116055419780492fba14ac09082ff066a3e1c7c1875f1ec50486a7d865d0f0e064c35a94ad2d7a08e409094990d22193a295c39f29f60ccc1e587070d6a08e2045c39f028a06f40fd820303e207fc0c194fb1b5e35ac3f388090fca1f3c32e878703261b0c04582e7009e08e40df8fd70bbe061c319885d2d72218c295813d01fe1342431c349222e0d1242ec01d079605cc714864f959624a450143cb866e0cec68b41458fce1f941cf81830cba16143cd859d0f2a193c1e581ff03e206b442e82e710c60074188830f06160512431c39f03060f2c0d6879b0f2a28f42c288090cba5ae4b0b8347069200a4869975290bb19740c18155065e03441888029061609b415884752ea601ca42dc009079521463c3832c8bcb138c47185e48f1b327c86198528d63001469946af8d5e1ac483e437b9ff60dec7f9473386a20d4c5614711a152009a387c27f05060552353cb570a822d52315c41f175118a63f2832e89af355c058448b882610aa22ac4551c250f7e1ef8d4d12bd0f7618c83a187461f621cdc4752c150e060418e84859f0b3c79e437d91ea2aaa1bbc3a50fb10d76138878d18a90b8e16682e31cb100ce835803320c1044e0898cb886330ddcb6342a19ce20c647fd428fa01639c480780331fa5095e38e871102a904266f18da506fa35c2079c0610051030647a8009158500f6565835504ae2ef201dc03d018200ec2c293e10d8a162426a87a305220a82060c03d011600ec2c293e104fe189c2c585cd0b86030425c800909aa2074225828d013220bc6f440c1807a03041d0803b0b0a4f8427c870e8183161401d86c52979022e2c285892ae900f62c2803b27c218a4273403b86ba00ec1cd8de91ba218a41ae803b074218643f6831f064609fc148804f0916022c01e82c51b6d00f66e080090c4e18640608f8d007a20bc25680ab03f2502cba289990ab63642060c0090b9a170c25b84b1070220bc0fc899915560f745c380e91b2a1edc6a9408b8c520d7401d83a10c321fb418f832304fe1624139804f0b9a170c36b84b709620e047f380f2807b37446a58db71a62382c06082c7011500ee6e8847904fe1a9c0848dc10c563cd4191828f095a35c46fd8d5b1c0e) (ReplayFast.packedGroup 6 0x2f021e8c00907a116c60048a648b1f0024602457f801230922a6c00916210f3e00483ce882b002420a4545801232f20e4c0092d5a00441519767071e583c0e4451f922a0bfc05d451986ca1d2a167cf5705b60b3a28ac1872f4d1416387850302e9136e1b283ea8077161401d911487133e247a283891e31135e055829689571dec3c183a685970b2c16e8fd487070e0c23ec4b5052d10ce110843288eb02bc14b4419a5ee0a5a200d4c702b621cc24090c91ad90fe6c528f6487c30c443cd43df8f3e56fa07ec00901f90ebe3778f828737002459d437d8ce23a1213dc6eb04f50d76148830286731c8c3f642bd80121cd215cc29b065d021e004808680ab04ec02a42af8f0e119a153c3f90d39015628f83e10ea6015214bc92f001232d213ac00904e909f6377855f193909ee2a3906284a30104022832e847300242098d13100d08de00482ed079d081e004854f177507f623a880e83d700246c941c183820ae20d3c30f218d003e238800e8177002405d4181801232da0bfc1cf0356084a0a9c009046d054600094d0829f09fc14180328297275c1cd81b2828b0acc1a2411983fa113c0f6916a81db28f401a408d864a13f40aa405d8f9e139c3cb879d084a0172043c1eb173d017e2008f2c80af48541e4403f87720ef457f403d8dda17b48c19780806b0c2c68b403389aa0552017c9990e6900b6004802d011a2642016c02d20de0234703870f20220024017803500663c340a381431d123e1476e8041007a16c483585ad04ea09c481f81f3040e0b7c1aa835d015e025c2be829921a61c0a01ed01100663c340a18edd02aa03447e181471d120234a74901100663c340a18edd028e3a240208f85005a41bc017803500121c3c0468e0709a613e427d90610b5a09d4138872f207e07cc1038f312f460b4401e803f06aa163c23c835d20e215f404b8703100a0a62019c02d20de0cec017808d005a41bc01a94eb003a13e41a08fe3019a40441a185290afa134c004870f00ae41ac01982c91d1203cc6f8835503aa088ca7a9203015e0d7202bc02f011a00b4837803529d613b427d85290afa00247038e090da2125c2548f8504e2092412690b921bd00d60a7802f805e00b4837901120ca054476e814b1e1a054c7448f85068601040468c7d09a60d4c447855f20d600d412482af274e11f425382f720c200fc7e14035819a37c419d92e902aa129c28c402fa02241940a58f0d1f0a0024046827102760512016c08700be4044016802f1fc60bac01a402f805e3a248088057028e3c347c280ed001214ecb1480bc81db40440178e89054e1cdc02f8057029a3b7418e8346805b00b4808835500ad00b67c280090a7600b4046962906b9015e004802d011a0df404680091586015c81f8f85001200bc74490110a7600b402f873700021064b199057115a0bac7f196df00b6222c4488837106203b476e831d017a0d22076c08d09b608e478681db04a1015e02f873700ae0bd44564057805a0234004837c805f002402f9011005e0bdc01a402f80ae0184017801d0e6e15144564057805e017c808808d23e63f8c44d80358ebe41aa017d011005a017c18e8edd00ae3f8c367803505e603b478695a9028602fc4458837005d03b604680610231015e02f8737011a226c456403580be0c7476e90110e6e00d4445883700ae3c340a180bf005e0bdc456405780be011439b808d00c222b417b8d66806b40443679113207d00be016805f011a2aac00080ed000600e4269947d20c100b60bf8f0d0576017c0469011005a00d481f80571d1201640a382e112ee41ac18e85c10d7226dc7f8838f1e6209ec0628897205a00bc19c405780be00b402582bb0e6e023402b831d09ad015e02f802d011a208401a903f04160aec046805f005a012cc3f90111c0e38247f8805720d60b244618fe280af00d481f81ff1e62082c15d808d00be00b4025987f2ece41c40bf8f0d1c0e382435c87bd112e4a3c37e889920c211e43934035a0220b7c16e82c520d6015c744402da02200b47448035207e0b7c162906b00af34f47f1403580be00b4744804502fe3c348088edd02860aec0468009052e22bcb568375071e3cc4816898d030209f401a814312ee02fc8a1883910aa205c0d3805703b602c214bc05f0e6e1ae445641199fbe3e12016c17f1e1a404476e8143003a017c02c82dd05c20b1c016903f20d63f8c35c86d7066226dc79882bb02fe3c3476e80bf00be09fc39b800904be0c441368119071e0a5a08cd057011a25dc816827d0302205441f811904760f7c3eb91ea82ff05fc15e8e8886731f1444c42bda0220aec17082c720d6387c7f1417f8576017c13f808d00c2011405a817f01e6404419c906b095a017c15d817f202209fc079833920d60c7415e4339811a0aec022967d039e018405a86011c0e382416496c31fc50af602f808d008a59f413f80f3039e018405a86010e6e381c70486b90cf6126c25394ad0356177c976884d00ee583cb74878104d905fe02f808d057601147038e09202200741998fe305920b14835903f0f7a34fa02fcfc300be021c15e83391d12018419782bb1c0e38242a2906b05860b640bf8fe286730b4c80842bd810e017c7e1808d20220cbc7c283391fc61b3c15e8e890082348c63e906109a609dc01f887d08f244849d39113040a))))) (q (q (q (ReplayFast.packedGroup 6 0x7c32c865b03c237ba1fac3f519c9007e0608323003e12048238fff0fc61f943af8ce520965774ae5448181821c2407b8775027609aa1c9c0c10646120214fc485063e0c8c88c93e1008e1b14abc947d04fe562c056809510860a7c6728393062e02ec6ed86ed20c640f41dec3bd07721a9a242d11927c21b1413f8047090a12d40568095054622fc1c344b5890a446402386c52af24f8425a872f0fc2370c2fc81e48e5f446425a93e1090a17e402386c52af21f846c481e4896b121402386c52af251f49f087ed19ca1f3c25a88c90f6912d6397887b18f654ec1489416890b44649f080470d8a55e413f801d090a02b404a8843054633941878316890b011c362957928fa4f84ac58485115e2442242c0c109030e4c148967d105e007a00ac01504d50f5625a8297090212141ea8e76890b11fc2428e74890312d42408296906b601c20a424b8666147a123c2470495120680f8e790902407236dc4f710a5092e124824b053105460a8884c81ef030436d8559000220d407b491786ca09e2428c19310a11dfe0e8942300521fac04c81728edb42ac14b45698ad20a5a3abc2690181149e225919885bf416c7de837f20550b364198f8a85170c443ab4121a5ee19642fb876d2d7903ce387825102ce0be417b84ad274e0cbc0aa812101e60a2c79a825f066e0cec16684351be2149c16f8bb50356625463082010f9e1dfcaa442df839e08449fe85ff12050b3617b832f095a0c3c0b38251274e4f5403094e9059a4ba41308c64859b059c2be813b03d50b2616482cd05be403a2a5c54b0df9040e1858102922321cc87049039a2e1ed247cc46f2c16216a46aceb91d220aa475946018c020a5a28cc26d05fa1462406c349068e04a420a47578a260552384c5590a9e332a382c31102a91ba618180bb0dab1ba440688f90e0a398a366c6d50da214da1cfcb730002163a033c32f01fe0554068887b02da0e7c367832f01fe31f40aa80d110f61c3c03386cc8d9f3e4c7ca875b1ecd0e7e19780ff02da0554068887b01f61c3c1cf8f810d9b055419780d101fe21ec07e439f87de235207ec0fd073d19be2f685e717b1148e3ab802c888f0cc422343d5a036120c80f4327864e1dfc87140ed832a1ed4b5780ec84b70f5412d44b7896e1bcc18d44b78cde454418d4361896e0a5a072c0e501ee1504147c6cf00022f520b1c001073504d61378172809704d428f804b063a0c8c016828f201e3f4c7f486cd0e1244bc77f80cd1a46058c082428f826a147c191802d0eae240c13f80c10eca381474381471f063c2c33880cd0a5253ac291857d09f202ec13a827106020a54104824916de0d820b1c4d3051d04d60b1816f026a244417f49138f9e1fb2488c31d064600b4488900f1fa63fa4c058efe92231d947c147578eae404c3b2906c82a739c40a9900e87270e741c941419ce63b1c0a08f008dcf05e437380c0920f545c0604345868a1d4c20a417382e6241a0f1c1e30666241e71480c085871b3416194f091ff403474282dd207523d648b8767122104d605d88f502d6241c016816f06be244c05d88f502d6241c0b781350e9a00b405d891712323a2c47f901292331d640164917922e4032489c0bb11ea05ac483802d02de0554160833512261d9c48bc75b20cd244e47a80bb02d6241c0aa82c1066a00b40b7900d12231d64809490794de0b048b3868885af241c4888e7105ae3eb2488c2dd05a2397a483ce7d1f720b4c7fd48f581763d8c4838a6f11ea459c81749079ec600b44838e4f02da1d9c7c049079ec602ec380c2d305c20b1c7a28f83026a3d4a16fc7011fc10b3616f82cd1fa50b2681e8ffb05923f6a481ce030eca374247fc2c71fc9054e241900a80cf227407a816d00820e1c1f7809500ce094cb33815291eb3d1416a8f828eaf1d6c3ab900e88f7227423d48c9a20622a2461d5710fa2119a456c1550d0a22b21bdc37b200d22b63f18632914f0f3c148885a86731f0c19c48a381360a5a235c46b052d1f5e1e7882f1ee50abe3dc8723055d1f1607086128bfb17f414b46db8db61f5c2b087c4913f2c04000867a891333442448bd700021e9a44dc84d0b9d10ee2d9862519a221fc0ce843b2f0d173ea1389b3087619ec0ce85ce80af0984ba240098012015a01fc009007d199e00486668c6f002431b402f801200ba1cfc009073d1ab600486ac887b002421e42038012080a399c0090e65218e00488628093002402446a780121a9a089c00902251f7e00487de905f0024417473d80121cf2397c0090e5d225e0048d6284b7002412d4891801228da36dc0090db5039600480e49117002444f40f7801203da444c0091a81031e00480c682570024095487f8012293a419c009106521ce0048a768e8b00243a245ad801216b2228c00908a10f5600483d481970024065419f8012067a42ec009222d02f600480bc90ab002494b484d8012586a422c0091b610c260048308907f002486943c980120f22138c00904e120e600489cc84df00241374821801232fa40bc009144520560048a1e901f00246824805801233fa3fcc00918391f5e0048d028f8b002456e47bd80122eea3d3c0091a111cd60048b568e4f002460f46fd801232e2367c0091a0d1a760048d0c8cf700245aa462580122d6a302c009177d173e0048bb88b83002457f45b38012) (q (ReplayFast.packedGroup 6 0x49cc03480d9062d01be14891190176005c2bb800b0d8a09fc00a862d0f9e1f4418d87e306c61b5ca0587b5119201bc824808b0ece1d64802408b9d0a3f74163962680df0ef41658e84802f4f8400580170f3e1f944888015002e210c18093e10f3e09fc36280532af24464005803b0922022c0378873014501be3f286dd0f360c2438e90d1227e0074067818b00de00a2051c7e50145022e3f2879f01161ffc43980a3a09a1ce43ad8765209d022e18086df1c8d005e13f86c500a655e488c800b002a005c45d808b0fda0c6c36f83010eee02ea045c27f0a260c8c18587b50aea19c40608967105e0a444394017a7c2014c362957919ca09fc88c800b002a005c19187e30612040c248913f030a022c33880a302e5022e00a805327c2446436295790016339400b87e30612040c04587b4820717e413f9151085e0e54a9a40db829203260bb80c081174f8402986c52af2339413f9119092244fc0c2808b014701a406c802881174f8488c8491227e0c8c02986c52af2339413f85f9001600540b983f504de0a441ca824f017610bc68b802b8dba1dda00bc27f0bf21fb431187cf063611b48a8913f0f6a17e42ba867107ea0a4405d87330191002e00a805300764f8488c86c52af2005c0158ce50bf209fc00582131652175c0e78029011600743f087fa81171f84045400b8612005413f80530d8a00ec9f091192af24854051801719ca00ac005885705ce036c081801d0f2a043c38e96110209043e00a827f00a61b1401d93e1223255e490a80a3002e3394015800b10ae0b9c06d8103212619c43da4103803a040c32e871d0ffe04162da879a8207040c1f040db81b603340b08104820711b43d886e281b70c740fa921501460b9c672827f2c0a036c63d92a910c5036e0148387301a034c44480af8fc236d2005c01500a64f8488c86c52af2005c01585f9242a028c672827f2be24c4c107820d22a600a40058065063a03d484687fb2c2e10f40a287ca80cb0074021817280571f94672401b8cba1ec42ef4017a7c2485402986c52af2028c88c803b04fe435400b802b00361fb2015c1ed0c461f4c19380da803700ac00b90d527c2485402986c52af2028c88c803b0036127c032401ba7c209fc01583230036005c0fd81ad242a014c00a80af078e0302057c13f04e203dc34d873d12c23a12015c01727c206b486a921500a61b14abc80a3223217e401d827f002a1964134802b01820c8c0578119063619c41469455029203661ac80d9003d02be00a827f0d8a4464029957927c2485405190d5002e00ac1918269018215dc33e401b802e07ec0f693e121aa485402986c52af2028c88c85f9007609fc00d81330de615dc3f682730a260c8c18490e30f020c2c3da87d904d20dec1d88203018254740c0401b802e07ec9f090d500a61b14abc91190076006c05740db82320c6a057d21501461ed448980658a2609fc18487b502320c2cb8e842f081260a200dd2150146507413480c10e12006a015c7ed0ce212da00dd62127ca19c43db9068802f4f840d690d5242a014c3629579014644642fc827f002a019400b846f047a232c17388f928aa348c01587ed0a260c7c184971d0ab6006c3da94cb283a030438a8db5015e0fac1a18f6301b61d7c7c140db9cae053475840af8efe08b2015c1ad0bf208f490a88f90f9e1f5401587e3003900ae1f68337005620cc45a80c080cb4f8413f80150366019407a908d0d420302032c17301ae035406c801d0fc6007e1848db4802b011c00a801f0d8a4f8488c9579242a02bc051401f802a011c00f933f0fca019205cc5850bae1fec0e780db065102ae12f97d6813720243d9401f802a011c00f921508b23e7c032401f802a060c00f851309d23e7c91085850b5212840fc81ef22060c2408187b4803f0054023801f00cb02ac12a401f802a4d9c3258e490b521c441bb4015ab16011c00f801500ce019422c809b061e055204dc255013621ec197409b815a043a032c067003e562c04d8065017205ac087c0bb07a23d2a05cc01f002a0cba032c09b0176019c00f958b261e01941e8870a8137005400f804704aa192c0338183002a007c02380ad0126116c99f83e9070e1a1c854816b0fb2208ca4283710711019e00a801f008e026c22d933f26ce1a2c05c825502aa185c04980d1079a019a05cc04726ce02e41f480670dee05ac881409b802a007c023810f2246026c3ce81e1874a38d41d5410f802a007c92b879f0faa1f44ab88015003e011c04dc3cf015a095200ac01f2b16011c28984e91f3e4884abc85f9094212540f0884509fe22fc3cf8015072212d408783cf01360bb418b800b03ca44fc21786e329760b3433983938e9e1ed2166c2250b0a144c2d6824d22da1f8cbaf839283cb0c2c0f2841504d6121416641e5908a0c3c3f583490c1a1b6418d81e4896b02b41e740159f3e48840f084a1008e13a4abc801f002a56ba242c26b0ce603da00ac183117e13fc42285850fc6005404a8387062e0e4e0458324802b1f8c2fc88bf108a07941c98373090a03dc00a9102890b40ec309882e872721142fc81e5030613fc2c2878110da1fbc18b808b0c190786910804709d255e47cf801f0fca216c2fc81e0853f4bf4122926883c354d4409401fab16011c362803b27c24464a3e9579090a0a7c1c988af10e6) (ReplayFast.packedGroup 6 0x11e4003844505ba0e341a186e700c21d1c06b8651114e0724250862f315a04f216ec04505ba07dc03180b6888b082c45342ddaf36211435c82d3a95a1bea0e0c86d016d001e6c080071a8d051ebae8d3d1ec60b5c15d814706660b4c0e08444828f3d8c16b82bb02e60c7472782dd1ee607040a342d79ec65d7416b81550576459a16bd75d0dae0aec19982d702e61b9c301834285af0d4cbae86230d6a0d44198833506420aec19986d70dca34d41c7853b08da04643da8d170f9e1fb43d2863505ae0eb4a4785448c470aec6b2975c871f1a440bd41c1871e54bc34386830381111672782dd1ee50b4e19e8654828f195419e8ee90caa0cfc7b186571c9e05cc0a382dd05c20b4c07d817b088a3d7c79f86231eb511160628f731f063e1c7a284450dae51ec35c96ad10ae226437d910b1efd195e69e8f83067e1d7c7c346558d7e0fac04346238dae1ae4b568a53079e1bec27f4603865e17e635986fa8baf11ac1f9844c84fb0d4c377827d08e24d243b845b588b6005414b45b18bfa022c33945ad898e04fa2c6c26f1f0115f607f8790896f17f425b457ba10e1a7a2bcc28b05225aba2bbc30b031515d615e85de8ae71054829437d8106157c1be4571820624a22b7c86d0bbe02d41f4456d88d60fcc29b411f823e049418b456b893e4cb22b3c25d025205ca2b1c25d025203ec0b9455b8eae127c696409d81fe1212048c091013a0744094847a8a7f1b0422e452d8596177a27fc6010942083a12cc1d102ca104c094825889af11ac22d44b988d614da25bc1190ce512d602a812d026912ce1f7802905964fc2258c0c9018204a413744af859a10242d344ad829e0172254c2972bfe113209fc46b0a6502ce09f80b2816b04fc05a44a7827e15e2252c13f10e111c609f8470816304fc05844a3827e15ea09ec13f027909d609f8f9a84e304fc138426b827e09d20bec13f04d503060be80c082f305e4060417b82f603021fac3f501810fce1f980c08143028406040ad815a030204ac0950181128626b80c081ff03fc060449f8ae6030224ec567018109962b680c082d305a4060416f82de03020b0c1610181059e0b380c082e305c4060416d82da030204fc09f018104b609680c0825304a4060425d84ca0302049c0930181057e0af80c0824b0494060411d823a030207ac0f5018103ee07d80c082d705ac0604091812203020b2c25d0181027604e80c0823f047c06040fd82ca030207bc0fd01ed126e2e99308859f01d416740238cae008a24bc6390a7d125634c867481bb5eec06e44938ef622ca248c6a50d5d121626a881c89031d44b3444798d7226da05ac479016911c623c857c88df11e4301445788f2115a22ec47908b9116623c845888db11e437f429789720a5a22dc4b1052d113625982968893158c14b4447893e0a5a217c4a1052d1026224829687ff113414b43f58ae20a5a1f9c56b052d0fb625182968143028414b43e9892a0a5a1f0c493052d0f1e2488296815b02b414b43bd8de60a5a1cac6f5052d0e3624d8296871712bc14b438789520a5a1b8c497052d0d7e2538296868712b414b4327893a0a5a175c4a5052d025604a82968133026414b40a5814a0a5a166c5f9052d0b2e2378296857b11b414b42af830609b2152c90d03010a3646d839a84d31cd40008b0284ab203c0008bd0849f1aac312424191ba2082116c815000226aa0d2c1a51071066e0cd85b083eb205c00089ae818f031c2d941ef8d2a0a920f4c3ff0715079617c96a88333151c0f4418b8502111a0bbc4712d3d053612f83f2829300040c0414580021bf20a1c661020a050c0a287db081e34ec0cc97bb0821050e0a181458cc21ed20a1c66112362484476863b00021f6c20787cd2e4e0e6c2fd858d04be14bc0c7984125aa57a409397570e465b040c080e508724c1c37e4141852e557c0604133a19235b421c91870caa18fc2c0821f0f92614c47580e10719046614b85750181043e3d484630dd617c475693b9120a23cc3e182ae820b000415e839e815302a406041038f0e036632684d51225028e35b888c811715bc14b40178282005c0a3814d1d35005e71981431c85002e00b800b114d01be1af802c802f002c9f091190bf2014c3629579007609fc00b86e50aee124c03788430f2a1e7c37982eb04e609b43e5830901160c7405185df01b218bc39087ff2a91036613f80532232005c037884305d61bcc9f0879504e61b14136879f01160c74abc800b0dca15dc051803b061243441a393e1223217e4249803b0612458c2ef40a380760c2436287cb210e0c7413f826d0f0e014c0e183ef10e6028cc2083f7262e09e410c862f0f761c844a58737100643f48d68241304621fa051c03b0612421c029827f10e60fbc2ee93e1223217e405190d110ce0d243658161119203f47bb40a380a609fc1f7818b0459022e9f0806f2232005c42186c504fe1bcc3ca826d04e60c4400e406f802e15dc00580530d8a55e488c93e104fe0054672806f223e0aec37982eb06360c243f6851306460c7c13980db01160c2c3c080a32bba36d2051c8730a5a028c7428fdd1fde412c7368ed6814718bc716852d101a1202045c05322321b149f083092af2002c2fc803b07ea438a037d3e100a61b14abc8ce5002e15dc88c85f90076005403787ed0646036c148884504fe))) (q (ReplayFast.packedGroup 6 0x488183990f52173c3c392d50ce6170c32c88ad06760112083c03d220613542be80ff11520cba074c0e9022204dc08380fb023a00f4048c25d0e1e0fbc094847b02f6024c04887d6820f00f4074825d026e041a08ec03d04ba047407a8178826f0444074813701ea1fda09bc03d01d2044412e849f0e1e04dc094868d054a18c407481110252190492b81a2826f03ec1288566822300f40748111093e04dc0ac83990347107c01e866d007a0974a8180870232099424f8001101252ac0d182a503621e9c6ec86248363087c00084650df9068e01e82650232127c12e800101223dac4be8193075a242c4028199101d05662fb86430d760f7c08c849f0cf20f642b1413781d204a2088c0e9007a097488186471012015c33987e50b8e172c094889d04a6508c317817b02f214cc07d8323295600a40f08093079d041e094817881d304441528137007a000407481932f8a46ca074c1070ab200f4074843907be04dc20f40e981d2190401e8001098a021c10f925510d623dc85e84e102b21bf209dc809007904de08882a5026e03a42ac863f0b0200f408385fd022200042628087043e614c3c6886510d61e1c32388f71282068c37e813b0ad211ac2da85370a661b9439b92eb05a5068e25f8653067213920acc4bd02761db2083c1590222041c000841f054a10841cd415982b21e1c088803d0bee190c8f195bf036e041601e85f70c86041433c4159822205640838111073200f400088090dd6226c20f41598abe00f42fb86430f3e5f14adf81b70cf2161c0ac418b8faa1e7cbe280e32b7e06dc33c41438812374a09bc10702c50446262803d020e0444091841f01160004043839b043e18fc000803d101213542fa819d0256131c169878709e624248d6882113aa152a095c03d0c8a141c220850c824710241ef411587de427c14c88a30965044601e8809098a0904000803d1012213426a814f020e021c3e483db02220fdc1cd878b0a9620bc2b2813b0f5629ea088c0870f924dc491480870f9200f437585f100f61ee41d6882f0f0e0a444614107800206840834099813200a2083c03d0bfe09842608040820b1aec362815500c60cba010c02100261a7c0ba410384be021a075c60b0cfa04bc34f403d800215143da87cf007a07142078d3b04be0a14297862f025648e413992d507821c84202403d8286423c4909187010e4a9400087cd020a048c3da8143211e247c87e82dd124623cc2f1863f007a0a9402e857102060fdc0c9942d0b7e1ee4bf186ed0c0202ec23a88e2807b1ed409183430286423c49090c905ba000409b86ad0bc618fc01e8291051647640eb860108ea1694181817f072a57dc185818b032606c446f860d28da03d201ec1230f6a050c8478921219210fc2aa891f21fa07d4000881506860b7409b86ad1246239447e865d0c7e02ec37681110716345c1fb942d048646f40e185bf039a072c08685eb007a18043c480eb0dfa11ac0d140eb8aaa050c2f192810e76045439f8107265e03ac865438b8f9e1e943d887af007a09cc3c382d32ae20a7418583110e4104463768555211e24944a0891f11fa1f3c32e87370ea60f043b591290dfa181c3918a1329ce1fb430084a1021a200c3ff861902fe08cc08843438286423c49188f3123e23f487e812300020eb41e280bb086e5c1408287a50b7e16ec081942d03020fdc68b87370ea64f5c37e42dd80020682169c61b27890b4623a82128257050c8478921219204aa162c557010d050e0a1812382460a32119c1d30a5908be262808682870b1400081430bf646ca0dec4d501fe16da0a1c001037a021c0a191b2837b06f420f821f123624848c3863b0c9647446b7819301c2478c2d3800b0c5106f6269853d020a050c043864d123624848c389230c7646ec12080d923a21e1c0c985a70872500c204412383b60b1409b826f00820b149028921230e04dc31d8001037a021c356823302460b1409b92051242461c00081bd0d5a4abc8d941bd858a076c09b826f240a24848c3814305a2067478c822f0f8a06f2168c2c50286107a091c64b0a4a481449191f511ca18ec000819302460b348f1879f0f990b1e0728f80858b00042a242bf8aba0a3a108c2bd052d079602683e2835713dc33c416d88623d8a0a3c3890312521209ec0ad0181035e096817881a305542818324808302ec003cf630e02001c02081551c9e5d7415d874d2d52011636788b91eda1d9c7ce4041aeba0aec23680d10082393c0a3975d06a605b415d955d035604f2020c2bb01a229bc0228e4f00825d743598d831b023d840f28f6701ae0e2c37c86d3295a06ac43681f7016106ae25083ce81af0344bae86b31c9e0aec00381470abe1bec0af92e081a33d8cbae82bb06a60344aae814706a6035c09ec13d058a3d643b08f54827b2cc47bd40d79c9e001c0a3816706910346bae8e4f000e0c9415d846d0942229a003c0071c9e051c7a982c71ec5001e0038147205d018e068869e808b051c0228f5105a23cf2022c2c5057e3d02003c147000e018c0228d7d1b020b146c2406385765d74236838a808b0aecbae831d008a5e6c00386b9108a035c03180610e8e5aa43734063aeba0aec05b806305a5035ebae8007008a0c741a186e70e8e5d74bcd806105761f5a030c1ab039e0842003d75d2f36011415d831d0d72) (q (ReplayFast.packedGroup 6 0x86c20f863d10a2491a030c0d7083e00f4323974500f2032c01180e90002018405d835310920a942b2811312b61bf2030c03d0bfe018432397450046196442f823d01c6053c01040e3852200a418780330c1a055425380d3019e1f8c24086330b1209ca06bc07902c5032e14683c501761bc4065846d1f05032e1e28205004602ec1be803c810b507c29340798046000403c8085084246cc022821b004600f43218079010a279c434925503265f12042c079010a008cc4e8044812715a42ac8f80810b00f42fe802301d2076c0be80850ad2152a042d845007901e601180e903b605f404280790079021601181db01d205f42af8f81008a261c01e854b0aca0a9203cc4190549008e0428023054900b647a802c80cf0cd416440238c8200f40498119019617f4042807900461d5c09d80d70e821e7cbe295bf032610e4033800b01c603840838723065d041e2a084bf09be43144768461127a463c14b40e38a8212fc320939109c2258c47d939b10de4ea206bc0790a8212fc32080cb007a024c08c808500461d5c074887f0336086c3cf97c52b7e064c08f843900ce032407093ab0461032e01e80230eae00041cd80e90002163c20f80790196150425f813b0b0202141cc80010436071c4268c9701760a4406b825f0c2616ac07088fb10de614a06bc08703d20902065c0850549024e01e802301260aec23686ef00f2151c9f2409f81f60ae2049c0bb0522021401e8023019605ac0b88093013e05d41978325061e038c7cf8613010a01e401e80e901ad038e2fb86430d760c5c33c8dd2819702ec1488085007a038c08385f70c861aec08780f501f6032c33c8f2f24a5043e01e8291010a05d4192830f019606dcbe2410780f200f407481070c26151c40488330ae5041e03c8463010a03843918001083e1bac2f2818081c702ec148808500f200f401180e90aae0cbc387816f01ea03ec0658459007a035e404841f1066105415285471be9032e06586791ba63cbca2483168197190c2fb87a10b0e5a041e640c5881e021a042c03d00f202142a380ff093e0dd4000900d1db609ec23682bb05220d5c69b8fbe810b03fc01e849f00f2008c3ab80e9019604ec0de808701920434042817501ae031421c879081af047c0a14085800215341278085042e10ca062c001018a15fc174874102661f244b19380818b233c9ae91910189032e01e80ff093e1354285835f00dd031600086251ada1a72042c0010a9a1fcc1274079807a008c3ab828d007a008c3ab80e9000204ec03c854b04ca021441c812d018a032c0b580f50143190c2fb951b0f3e5f14adf83cd035e002c239813908aa0a2c31682d30ea21044190881b014206541588344819704b413280c90f3e0054adf40c584ca190c07f84d5260902160008085104102863cf87d5024e097c071841100ce14643ee84db067e2252042c03d0f3e56fc13285f700461d5c0009643010e1f5409380e300ce062c2358297034204b412f85330d9a18bc48b842680f3152c09d803d0002099409680790142032407f80fb00fa021406240a1857604b401e8265004605ac06585fd014216b425c846b0ea2035c22d93e110a60cba06bd13d1a7e0cba065c02302d605d403a82bb007a04b4132875701d21bbc06b810f016e006409c8e130c5a18bc38d87370ea2044406581070e460cbc14e86fb27c904460ba8539029a0d9413641078002021c06581070ed6071c49d894520f22184088410f8dde17cc03a80e900020a6c128832504be021c0658107038e043c29b8461091a23844749079105204464ce869c821f0aec3a883350bf21eb206bc645283e131c98880b680f300f4132813b004602ec03c8075013e05ac05680d70c8a131c98285090a22117206bc0e90c26041c41980d6820f000417487f9033a466a06bc15b083d032e00085530ff2333412d840080f300f409682650002032407f80fb00fa01e4062c0cb1d0901f62fe846b095101e601e8265025a032407f813b000201e403e80c50197154c0c040c581760a44096803d04ca03a41ba800101960d5c7d78f030d2e21f441e811b018a3fac12f8833082a405a065c8a51142220441e82891dea046c0628fa904be20cc20a8fc6808b03a41cf4023807a008c132854b007a202406b803d0046046402284bf0a7603a400080dd019621fa06ec741021d035e01e80230232118c02286eb0be2127c29d80e903b6376420f879f2f8a062c40495bf032606dc043843900ce002c996899f090e1ba443f88e9075a20a494f4045807a008c24f81488057103c06e4023820e00f488180010c8e2024ba284b70ce6107c37585e10046035c0bc80c1021a01d424489a7100a1cd40ce94a6804700f432386730bc2171c25b86eb2206107c4049745020e0e64074800101c203ec21d87a90b9e1e1c015807502be269c02290a90fda0b4c3e185330e4e201439a87450045011607080e900021c8c19181e1075a484c4a6918711da138c3fc889f0436614a015c107007a191c25b97450dd60004881841f0732202407486730bc2038421d87a90b9e1e1c07d80f50b8619640bd812d024a00ac28987e306465d7c0c1832b06b235d41d4402b807a191cba286eb0002440c20f83990f52173c3c3870f0fda4b54014804505220a740e480bb08da0c6c0159092808b00f432397450dd6) (ReplayFast.packedGroup 6 0x53ec4eb804b1012159433895771a85012e00080330526042c074801f09aa1f7c025826b078619547b98fd1015d012e01986c30046275c3d187791076012c00080330526060c326831b07ca1f7c0748023004e007c26a83090f6a55dc2388c610bbe1c0c332852b08e6201c1bc874b08960b9c1118834810b25bc7b9404b8066009c01180850002008c013866d08de0aec01984d5003a1f7c37580c3207a082c173804a8187000410140858d86275cabb4023800200cc26a80230bee17ec04287df0786030c2dc80e905ea09ac7b940c38046007c06140cb8de240f2061c5f70bf6135406180e8810b008c2fb80448047135401181052ead008e3268585004e00cc0c186c30196042c07c84f90b4e06cc0e98023010a55dc18494ac8047060c0d984d50c9a008c01982b12ce5021600080850066032c0c1802709aa19340119673021603e427c85a70366025c3f081d301d21e1c29d830100e6052c1d684730f3607bc39b86eb0f1e1eec480893f12a6235c8768355255a1ef2042c5850196060c00f80270c9a042c07c84f90b4e06cc0e980e900da01ac08890e922c2021429883468223193401980cb030613540119673021603e427c85a7036601ac22787950fc204443cd87b30ffe07ba088c4d50db2183a085c4d50039032e26a864d01d2032c2d3810589f20072074c4d501fe0072065c4d50c9a008caee8585003a00043ef83c3004e1e1c06586590fc23182065c00104d63d8c23b83550b81009e00f808b07ea009c16684092eae1e5401986c30c9a12bc26a80230b0a1ed418480cb059a1024bab87e10066193425796ab0b0a13540c18475035a039c3cd81ef09921ffc28782330895039e15e83bd06c1032e184818304d606e4aee8655030a125441f857504d9009e01383870c020fd4045801f09aa030e1358655015f21743074027811600cc26a8027009e011436187e100c2197441d81bf030e318400e40a5830a06fa030c08b0f69009e0458027008b03643da403d8c9a135401980f105465f7c34187550a45009e26a802702020072013c0330fc259cc00082bb01160fd4019801f0a76193426a8183003a1f7c01382e71fa20bcc0254027800236ec1aa8605177a4cd40cf83e505a1007e0138061003e0b34022401f803e00f4030401f80c202bc052801e815f018432684eb1c4243e200fc0610fc2007c87c40ab8c9a1354313803b0a1d009e0308027014b063cad0402780c2009c3ea97d6804f5944030802709aa239c23880ff01560072051c28f268609a2042c52908e101860c18060804f060c0138061918a049c1b640278cb2193426a804500c2009c8848dd3031e13ac0574061808a161403089c31ba5018632c864d09aa13e427583e70039011687c803d815600ca011d1712a360ca2000c03d12b2008c074803d000201842fe80450c8a16c4045817d0246202426a814f083e187431f80850dca2134051847505220f141ca83bd065e107406587870149028e0a784d5007a202404586450bfa196405d96af032a0d4caa480a32526030c11980e7039e112c887802881cf1354a56810b22ca01dc3f640a388d64aac05192e88187375c6ee87591bbd021601e80450046018407486450b6205f403c80bb06a6022c376901f0a9e053c26a880900021bf42358085098e52947698833203101e61e28078814b10e42049427083d026605280988127176c0f9829680f311d41ae4045812602ec0038045007a14ec01180bb06a658aa022c061020a11ac03c80930176001c06181f303f2011401e85fd0cb2044407386d11d0252b2088c023012602ec1a9810f8dda403a082c0930176008c1a987092019030e0118093017601140618093007a01842fe846b052e113435b86f9007a01842fe846b052e0114011809301760d4c36b82a081871c2447f409380f201140118021007a01842fe865908ea0a442d286e902fe1b5c1ca809301860a2c13685890f26041425482cb00520c3c19280d3019e191c083c31b0c650416098877d0c29030e338803c81270e5423a85a50dae17f40bf8659060a217c11e80c302da099c01484a9019e15e42b4826d0fa2191cbaf4079808a018403c802301d200f4000817d0a9a19ec04980070e6a02ec2a192830522064c03a828b07560e8c3be83b4808b01e4000839b078a02ec1d6803d00c217f432c8647242a107c40480450ad211acba285b5040a1b240ca9549111a3a04bf94045804600f438485e70dda0d4c0008809109a1efc4a5854b011e095401181e70089035e2038296819705fc22682cb0895018601e806107be00f4030802301d2032c0da817d220606dc08382910a3a0412065c0d700c200f48ad8dd30f3217dc3218717020e161432c81830195041e01180e381761bc42368353201d032e14883c505160e8c1368883056652b487781cf0cf218441b94061808a086c01e80d700c2032c20f80e3017619c431f803d0dd6008c2af814f09aa17fc32385f10cb2041c3c387e1121e10e43c8850702020f9431384c9080a52b48b58452820f135419682d3032604aa071c03d0dd6008c2af84d50bfe17c410d86590576020c23680e3021a041c2b290e525d23a3470b93990bb617642b7410780460d4cabe814481c70d4c041855f02ae4ac442385bd26ad032e01180cb01760a94424841e819700040c080d70046)))) (q (q (ReplayFast.packedGroup 6 0xc2c2038061052d026613f80530d8a026408ed21508b9046e05d83531da609fc029802909f2046c06bc1d30d8a014c06188450076042416580d680db0a4405d807f04fe014c769803b108a1f54089802903a61b1406180f1003a13dc08e80db021201b406b411d86a6046e04c81df0abe045e377901e822708ac07c831309de0072085c26b000d042605d810586a6020c738407f8faa03c41488105017617a40be8e4f00fe0a32082c29101e209d43ea85e9020a05f420c41059a5202ec1a98f6281e303c407f87d50522211402986c5007609fc08283f509ea13ac24f810908ba18cc113832b021609bc4834111aece5ab48f2410b80a61b1406181d324ce06d41ce8212820b03fc08280c881e30a4405d80f102d2001a084c1710081041614880bb01e205c400340f181e203fc422803b0faa13bc2db40f18c5e0272074ce7d077201da073c29108d9038e30085fd04dd0006000866e81c300046b040d980023162063c001040d02be0008676807f000401f40a780022042052c001018d028e0008592810b000422840818002450a001c001000501de000870680cb22f4831875f20cd01268f587b4807b002425140338bfa17dc22e401f801e09c47c0400f8a920afa004c01f09aa060c00480d909ce01dc3da8033001e230435b806e8067007c26a84e701b21f4c03792930059002600087df003e135401980bb076601bc35a8235111a002401e403380021f7c101800109aa1e1c01187df003e19340c180330a0e131c26480490dca1eec4aa91d5005a1b44949879b101201940ee81f080cb00041038bbd189a1812024c4d500dd00ce01984d5003e01ba019c4d50f56008c00f804905ea0be4019802d0676182a024c0010dca1b0441d84390f0e008c3ef801f0c9a13540c1803d09261b44abb887906120fb41af83e129f61e8c3dd87c70ef225342ef90c9014a36ec1aa8bbd0bce165c0cf83e50cf9008e00087df003e135407f809d0afa0b4c00e832f0046014c06d833b2126215c101803d91ea4122011c0010fbe0cbc42c8a752f3602a41e190e0801300241e8401f803e00f4024806510b25aac057808a803f000402480bb004600f43c387df00ca0c741d997050c9a1354b3980f1098e2164b5586c3003e14ec0c187b501020fd405180848103000405d87df06a60f246dd406589aa0cbc000803d009202ec07180e70fbe0ecc3c3970512a643b4425894101020c243f0801f0c9a060c07c810109da0194319852b030e57743fd859d0896029c3388040814f060c23887b501320b2c00d83c922ca1ba2040c3530a7615942248083010217c407080a704f9039e26a80ff065d038e024801f00021f7c1e4831880cb00043ef97dd021101260008309007a1f8403287df003e193426a832f0f5603e427680e30092042431980e70002202403284d5065e03e407f87ab0fbe007c0c1885b29f209c4102824704924ccc259811708e1039e01e806509aa012428e87b50aca374c4eb94fb0eaa039c35a852281cf00f403284d50f6a022c2b280490a3a374ca7d89d70eaa55dc29140498c9a007c01e806509aa0cbc3d580f909da038c18487e103065f74319852b2bba16743fd81ff03f601243da812105fe1ca4723894681c7000418487e10fbe060c18c97dd0c6614ac0c395dd036621d46b494488103193426a847101de515a032c001007a1e1c3ef806507ea1bac04082030f750206000802300ca0c7401e849f0f6a14ec3c387df07ea127404080850d86060c051c0a302e602ae188830b0795028e000895523aa17c40b2866b0c0a2244b798102810b000437585f10c9a13541e187bb1296254c4aa88fd21da25048ea80a308c6121c21c88410a1e430425e862f0f6a1cdc9b4810d047204d2040c065007a29d4054817100020212032c001007a020453a979b09aa008c18e864d00ca143c263862f0c42506414986c30fbe007c07183c30156022c375903c81c7060c04b80292c1e06b44eb87a309321de410040ab800204443ef408189aa008c18e864d00ca143c264862f28320a4c01e86c3030602ac040808b0c02039c15787b50ef20f2c0b9848b04e102063758023063a00f429d808100021f7c3c380010be2080c08287ba8157009c040c67102d90196000829300460c74055803d0d861f7c3c3853b09aa10e407180e908ba16642f8810b0aca1bac089806507861eec4a990ed091e121c040846304d1019626a867100c9044e00087df2f3629d4101903c82171e1c085411184d60f0c7b9410b800217c41019793020b25548ea866b03e103a6045832708120f1c217802700ca09c432f81d111b2177a032d409041e073c03240e389d6008c18e80ab007a1934077913b01160c9c1e38185030e42e43da40c38c0217ec22e404b8352177a01ec045007a127c071808a807b000427387c301b2007c022849f011615943ef803d06aa030c80a8ff306fe3eb2013c26b02d9008e000801f0066009c02580d9004603a43ef87b50187139c3e180d90aca1bac01e83550762403c17a837a807b00042d983db0f79008e000864d09aa00cc02582d301e2139c3e980d90046009c29d82a32fbe447c39680ff0fbe02ec06185650079030e00086f1201e0d3c30292371779012e26a804b0b7102be00080bb0dde19c442a846d007e0f4481e404b80661b0c011802709aa) (q (ReplayFast.packedGroup 6 0x404186bd00da012408c856901161964223842f000227fcaa2828b0a3e0c6c32380b481070f3c374406b8b0a22b2010c04900da046401087e50129008602480b9000201b4193842f088e022c01080bb018e20241e38083041e2154be2864703060ea40658099000201b42178447004202e403540cb839e013422f83e521521c4a041c0830cb2623486a83c930e25b14a5a40838176196417188b7041a1f04a7286830105031e3768e02817319c40244021809201b408c856901161964223842f000227fc145851f0042025435e826d0c8e0c6c2c480b5814a19c404c40a5809a1a7c067975e810701440f690d5296a0c1412287d880f30dd414f858280cf167c2d087f0809301b4223842f000201e4125800100f20c44024806d088e10bc03382ff0106026c35e809481370a0c2bb408380f201b421784470002019c17f833104be012404a86670642005a03cc04900da111c217800100f2020c251865b0ea2019caa28155064a027435e804d0b0a55e404d406780ce02ea04ec15508be0c92041c00100f2012403683c7064a0134041869f2176128a041c0010105026e18d857a8107348c192407989ee13e41944067800201b421784470d110126033806d085e111c0418001009201ae05d8f57059e34ba033c0490176020c00082d68093020c03683f5088e10bc19380012a8a0bfc18180490d82435403391230b3e01ac3cf87e110b613fca0480b880d71f94024c06d085e000422382ff01060124033c04d01310126000806d085e111c17f9545010601ac0b980f50e62000404d8049075201b42178447108a0bfcaa28083064e162c1b3818d22d60a2c13686bd00cd01ae69180988093026c036842f088e000417f80510092348c0358325065e010c0d786da809301b421780830002111c181809b072201e417f954507e60fd40b980f50d0a014442287b500921f3c0528db51e660272052c1870a2a00a415a8410813b18cc3f48066813701b42178001088e0c0c17f8083078e1f6404c809b0711019e033815481371f64a42804d2fba453c1b78309311902660f18324810700040b7832f00da1af4192851302ea111c21787b50616147c19a8331120501b6000806d0132026c28e816f065e020c02886bd08ae05c468787e50f6a16a425a409b8002147403684a481331bac04c809b265a3e0a04dc09900da01fc0224099808e013403680010a3a05cc252812d1a1d0256000851d00e1024e000832e81071af40d5406d8002147400a808300e20cbc0aa80fb0ad605bc03640838002147435e867908ae0134028862922b501fe360853f0cf21e7c0044071865e0554026806280db147c033c3350c1d019619a851e80c30cac13c405780ca22f43b4876120d9009e01384b080a7088c0ea8191213e1034beb4041825a036a01fc60b01fd00ee32f862104e203fc286400b86aa01da000c0010012002a000c0010015006e13780068003000400d8291079d006e00d800100c2021c14880410116014c01d80bb007e1bb426a8809013a029416987870f76252c8d690792bae163a029c00100ee0a4405d8353051a0edc7fd4041852211b4000829101761bbc01f903c8077127c12e88c88037000400d804104de04a40338001052202ec01d803f0de2014c1e7903c80a7172c2e48291108a015a01dc6c500a6019c22e8001008218dc14880bb022200ec3d8803f0df6032a01dc001008209bc00d80ff0076132c0d3403b80a600ec0008291108a019c0e086c508ba0444020826f017609fc1f7842d00da091c03880570eed01b60298001008209bc13f83ef26c618da033c00105220f3c00d8001008209bc31b829102520fd420480bb01fe014c01d827f01925674175809507d2091c03684cb01be231c033909280db09fc21688010855015e01d97fc80830a44020402fad560e5c999401b8522000408580ba8003014c03f806d0942102400d80750d8a030c148884500760a1c02b81d10ade1e9405d835300021bb401782e511261efa02bc29100fe01b405d84a1003609c4003401b80fe1b1402980c30522156c05d801b08ba02d42af86ef0222074c23693e52481006e14880bb0ab601fc32686c500a6030c0308845007609fc217841907d20d7c02b8093040a1c940fc801b010612ac205826d0e32424a00dc353010e006c36c8085082a135405292ab20ea130c0634083908a09fc04183a70f02102c13684c90c66143407c8d7481071de404d407f8c9a0a4403f855b01760d4c04180990522043c05d409988da014c422803b04fe022c20381d307ca073c01484cb0909020e148807f0176156c32686c500a6030c01d827f01060c8c27c809901aa1b1413f819506c600b206bc7fd082903563188211052e424c183846b093502662af838081070a4403f80bb0ab61b1402980c301321174041811101d102662ad808b0cf901fe03f862d00da1b1402980c3052209fc022839d2d5605fc106821303a60744225827107ea121203fc6c500a6030c148827f00fe03fc27c809902fe035c225407f80da1934362805301860a4401d809900fe074c10996ab09cd0266bb384e680ff211413f817f0052132c31980d5044a01fc1388e2880ff0fd4064406d8d8a014c08e406180fe09fc0298ed3007621143ea81130052074c14886c5018603c408d806d062a026408482330596) (ReplayFast.packedGroup 6 0x84000828b0032318c48a870b003e0f3c06181f70066060c2e640338bbe15bc1f495c90cf204b4a0a401f80420f241e781ff26f209b40ba97ff0a0a31f200cc013001e424c00682bb00321764bd58d351036036a00cc00100260034007801700420a2c140826d0b120aec00c803329c900662c490930042240c198809d064a1e54abc96770b36539200bc2bb108a0f246d14011857617442c58589005209b415b8073066e03b2007c00d0576004c010846d1aca0034000835f05810036009802100020a2c01d867f006a1ed40098021007619fc00b85910176019c000828b068e0d34025800f0032196400f800d00220134028832f09aa115c1f683e1077a09b41559845008616949bc85df049a0762021c7d906d63f1200fd12308ba0ef4460401980020064891845d077a10a400440198002007a007c0bb00020a2c01d867f00ce003c00c8011007f01fc013c3bd0f3500660338017017600041458013004200ec1a3867f069a1644025800f0b320c3c00c8659007e00a400fc04d0c5100661a6867f068e00643f5804308aa0184092801f081100662d1804d0cfa12c488d87d92212021402f400f802e02ec000801300760d1c33f834d0b22019c02582fb061e0064031915b26360fb42fd800f009a009a007c7eb00861154137800f0249018e02887eb00861154092806322060184204800f801e3e02031c1fb02f901863f58043024a09c434f816c8033000400b803b068e19fc2c8830f0032456c3da401980320c5c0c487d9010a0b7a025c04706be0be43a3807f043a0d6c3ec403f8b0a01a48b094ad0616391a01dc03b002e004c00080bb007e018c02580d101fe0cdc305404b807e018c026801300960d2409480cd0d3d012e209830f00961a7c04887b4807f00fc00a8585008e197c009802100020a2c0688505253a0c3c1f7806705f20184a5695c904da10b43bc878106ed019e0098056807f011c00980212b3a448c26a90928077005c0098021000200ec04e8337017600fc023959d08ba448c8498475015a140c0be86e6807f000404e83370026147c031803f2aa1018e0098001065e012c192403b802e004c00080bb0076018c0688337007e036a031c0010076004c031804b0059018e1928349009a033434f8161025a440c163404b86420cdc06d403b802a000401d832504be0c3c0ba832f00260084145805700962ed420a85850cba1f3c277404b85f2018432480470b0a478c20a865d061621b401483dd031a52b43e3403b80260084000828b0076034428184f104be0cdc849853505f2012c030c5990b361fc2025c4090a0a011c2c2841501fe1974185886d089602cc0e794ad009500ee0238013004219e463e80ad00c60d2200bc0130002012401d833101a200540008013009200ec00b80bb067a004c000804906620a2c15982b10026008400080d10cf212e404e8585064a0a0403080cf01ea034c03386590c865d7c1df80d680cf09c41c7406180420a0413680d10cf212e404e832502aa00a426880671036174c035806d06d20182036c41500da187c3f2967680db0c1c6da406b8312061c2d1827923d61052033c281013a034417780670f360c2403587f104522ed2024c04d008e0c9419980da8077005c024828100260084000828b01760acc158826d0b1201b404a80a5061e097c190802921260bbc0418185030e02d441385010b8a19642ea85d30076362a05ad123070a0c5c3ec40a580420a0413680d1069603343b9869f02c219543e38367028e1f6204ac00105160a04159826d0b120ac4009832f064a0c3c12f833301b60bb40418bb511be02541c287d8812b211418688ee81071fc43e3805f0741014e05680c8802f012414080130042000414580bb05660ac41368017067a0cc404e832501a2013433c84b900a603d4041877b0129020e19e8331064a013401080d10cf212e404e8281056609b42c4865f014a020c033409585020acc136878306ee020e17680ea80a70134000828b050209b42c4865f0052134411180530106168408340838cf20b34abc91e280a7168c3cc8052802f004c010800105160a04159826d018e020c3be8095009a011c00b409585620a04000802901724ccc07780b48107031c159801300420004145828104da01b42f48083012a011c17688df0fe10256000801300420a2c14082b304da01b404180c70562025405a80b9009a005e1928333002e032205cc281086a091c05c40c7825e0c3c1a540b9850210ac09483330d3e0c9205ac281000203441ff830f0666045204ac5e900260084000809505de1fc402888df0cf20c3c06840958bd2004c010800105160a04159826d0b12197c849809506d6004411184ef0cf1025600083030026424c01083c50722135433c8457009a456c04c826b0961020e158865f0502008416f87850fb217242ee85d926f20e94bfa805105da424c20b8297101619e2036c0010f061dec16f87d9074a0bbc80490590ebe4152024c28100260084000828b07ee01b405d82b30092021417e85e880db01b415980ba80db0fdc140801300420004145826d009202ec158883304be0fac17e836903ca0c92024c30b0e19008635e86b72125004e009806d0092025408c40138042161436d801300da01242c48447085e000413986711b2a1bb44ff80ba804300840368447085e))) (q (q (ReplayFast.packedGroup 6 0x943954059801a1d7c18f800300b100a6006875f063e000c014805980163f3a014c00d0ebe0c8418f86e5002600a402c83351cce017471d8e611c56396401cc039055a020202ec6e51a5601747488ef110323bca02ecf79105620b489088370102235202cc75f1f96399477b8ebb00720b847bc93cb010100a618f81690a3e0d047a6400d863e3eb4190800d00063b2c0148e2f02e23a92014c00d0642000c76580131d92120c16d8d3300b23a540b48ea4801b1b94014805d07aa002c006405d80521a9418f86e50026017202fc1690176078c17f405d8d1239c40a9900b0d6202ba014c6a5005202fc07080af06ea0aec37882d909420f447fd402980063bfc0b3900c80071da40018029002a402a014c88f06420c7c3b4875d0a7600a40058ed11f6a39ec0518005119900963728064800700a402e87630ed21a8c23f80031d9e0c747d9853b004a1b9421c847d015a02ec19a88b080bb0c843b486a308fe3b14001c02909b200e4221910d0005012629080ae806b15a402440218bfa15a4034400986aa0024014962c80130d540f88561001202ec01a86ed004100d64cc8009ae6e09ac0f885610012178430085fb041219ac49090c9006a0ec43ec80518522014201ad73704d6180437581f10ac20d54010cfa107ee017a004c05d2e6e09ac13881f10ac20d542f69781124224ac49290c9109e250400483ad07621f6401a86e50d021dc4391806300ea4c3401040638e6e0744455829111a6011c3da8051089a1764209890280a300640eb862a806b5cdc135827103a200241d887d911560a441d681f10ac25e0449188e500ba018c037829711a61bac028803520f501be2b097811256213c49188e50bda0d5403a847502ba1bacbb6848f09ba0062031c4610dd201d44c58474801307c42b09781124a250402e973704d60d547d083f700be1b94375847508fa000400687370ede1c8c004405faf0224944a0892311e617b43b887bf0e6e1e94481405d80c6017c235973704e2004c135860108ea0d84372835503e215840e89781124a25043b887371a3e17b4340872300ba07743ec405d852222ac02e832e80db1cdc3a98877048101ae166879b2ead01a6235804c80130024038406780125542031c0090949018600480a080bf0024251405d80121a7a028c00908b1013600485b480970024254401580120052024c00900f9011e00495fe808b002407b40438012039201ac00901b100b6004864e8053156400c401d8bda01d425080a91d9a154405d892307721bc4472920b291d006600482a4802f128401a40118e8601da005c3210676036a004c4d500160024037400f8bfa116a004c14f0012003c36880110af21012008c4d50c9a053c00587ed04c62302007c00b09aa00b2005c00b001e02ea005c01100160062008c0770012007427e82c50032005c01483c5002215940458809008e265ca314011802e0042014c01d09fa00241488705029e004c44184050d8e1072008c01d09fa00241488705029e00640088883078a09ac1c9860e802f007427e800905221c140a780290022005c1de40298dca002400e84fd058a0a44382808d108a053c08080f90a7600642b2808b10124a4c02282f901e60bc41a683f728c6011c2ff8043012e00a42c5821d295a1012023c24f0b5e09a2022c5f1132e518c1fc83310b4a093c1348743011d00ae015808680870f4c21e403d8fb6021a011c3f1010d005e00c8471003a003c05d84fd0e1e13b40048291011a0a2c008868302ee02ac3da401180121014022400f8046011c15d846d0046011c004884500320074021810b057613f4387810109f603e43008371008a5abc01e8017001e215c04680110fc20f942ef400f8046011c00e84fd0e1e0aec021804522ca1b5c01e83710032042c300800902fe112c0e98073042a02f4007404780121bb400c835306ea0074021810b09fa1c3c08080f90026134c680901d204a18041b086a90596221c0148fb118ae05fc328827080870064082808a80470064021808b0aca008c0034043803a13f438780430f6a0024209805c808707ac003403d8f3a0022011c67108e1007601e80230026053c26a80090b2a1ed41e0801d065e183c0b982912d51007600484d5029e10941e5801c807b008c00c82710f6a015401e8019004609c43da84130959008e338802302da0062011c4d50116008cb548671075e02ea011c6170011008617b832e8033010c00c849f0046053c26a864d01fe004c51a850f28321654264879d0f2e10143da87b1147a027c19781fd00520a44010402b84be00ac20795148087006407f83f500461354073832e807708141374035803609bc09e80ba80671d4c2a5401989aa0062017c60109421132010c0bb072e00bc4dd801a803f17f4226401981fe024c28540178da61be2007d6bb01d900360098001001a003c00b80470092245200bc013001e424c00682bb0042000400c868f003e1b8436f8033002e00d436a881b079e5fcc04c4035800200340078019003e005c15b82bb0026008401a82eb018602da01ac013001e008400682bb00321a3c000801f00661b7c15b86e10d26177c01d8325006a00a407a80b10e4a0b5a01dc00107ae00d60e78185031a08dc1ee40338002162c2c283d70139007e0098001122a424c26a80148033004c007800d0576) (ReplayFast.packedGroup 6 0x3c48187a503e20054a4792110dca02b4004400f801e07c439b803f0065003e00087370006004400c800f03e20054a4780450a95003e0f88001000e003405d80ad0dca55143b280030022000401e892111da247c47e801500321cdc0fa822d0a96005c0138047009a1d243a7801b0b7a11a405f843900d642242f781970c55001e00381f0801317242ec8012800f0004008803d1256234400340038a76000c0214001851a000400280090c8e1d5c404974504ca152c00287570c8e12dc2ff800e80330fcc00140098f6a0e7c00282588003000400e828d03e2010c3da8005002a006401e8925128224ac4688921219223b448f88fd21fa009439b854b002e002428d810d004600b43ec92150c56007c01a80ba803f00541e282910b4a0d742bc804b00760e5404d40098b7a145c00f8009047d009600a802f0176152c00b8027008216f4086801f0056040c149803a803b000414687b503e20054002800307e6198c49588d11242432448f801d025a008c01a802d01761f6490a83c500a1008e08180c50695002610c8022800300042ff828c8003000440480050012099414687570a96003e0cc82408013009440480050c8e000c3398757049e09a400b80dc8003202400286470bfa014c08c84b70eae093c05382690f5200dc0048039001e005c0248031017623c4304822108c202b4081844d000200ea029c5690005007603680768033006400e8076809f0a9c03b404d892e0062025c1d70031012600c882500ed011e3348018808b29cc00c4041a9ce006201fca6b003100ee2d58018807321dc03b4037af9601da01ad2db00ed00c65ed8018805f578c03b402dae5201da013d3d7003100868d18076803f467c03b401b89ca006200bc4bf0031005631c801880230eec03b400f8a820062005c3fb00ed00261fe8076800f108c03b400380ee0024003800304ba1ed402a800380060e7a003c0190072001c096813f0c3605040054007825a04fc26684cf0c4e186c2b6846b0006196c0d2800f096e1d5c01085fd000e02b4029801f01f60004033803f00c21f6442d8078801f04b4005c56d0ea61ed2003c6cd2aba45941694003800a000c00580fb009e001c32385fd004212dc0b58161006a1b3420d40078016013c23580bb0006001411d801b0c0200bc003804d0d6e0584025400b8032003c2a9800b000a3e043ab8809048201dc1fe801100820a32007c0770016000c002846b0bfa02b414b88090bae03ec32386e50002011cc22875702c215b409f873704ae18b400787e52cee064c00a895512d2005c12781512c45005e03b83fd3045005603b886127a20a32007c70f004e119a005c003001611ac11d800f009a00dc07180450b19003e00280ad01f61ed43e7846b0476196c1ca83bd001e16347c08601005e00c40b095790b0a15b40c187ff0ff6177a007c019000a03ec3e7846b0476196c2aa8045111609bc0b0802f006215b4abc85850ff61ffc3fa400b8032001400180fb0aa608ec2c6800b078a1f648ed8f810c56005444b864b00fe5e8a005c0190aa63e0400c8005000603d411d85530b1a00b40b0800b001e0a5400080490705003e37482fb001e1ad4024400f85a61c7c29a400b805a0c8c27480490dd1000e002823b001e000c096800a802b006444b83c50b5218ac8ed87d880170cbc0bc80c904de00ec0fc87e50fe1000e007832f09d200140018021002e15b4029888c8007003c002804f0576005c00c8553065e13a41928003019200540248fcd1dc63c443f284910015012636695768083100c03d4017800a04b2007c0010032001411d8017003201dc02480050082374c3ab800f009e0a443ec91db0376468c4f7404f817611b4027400f88d6007c02b800e8083001411d826f008211ac0174041847609bc0028041009e02ec0548382809f006403b855306a2045a020c23b04de001435c804101fa02a436686fa808300140204049800a08ec024804f04de07e4020404f80b201240028757008200643758553009e0bdc9f2404f809e5aac05b95bf2ad9016602480050476038c2eb84d700af03f405686b9009722342b640498032001411d801781823e042a980170bfa611201ec7e7003100e62a98f80804700f408180c5004500de300847500270a5c00983608063180402540298f9201ea007c46b0ad2003a012c553003100361a88076800b002403b4003804a1a9400682d5000a002c3af832100063b7c76d80131db209dc43e912105520cd475f400b817e02ba002c00d0ebe002c014816702e23bbc005802902ce003401282d50d4a0c8474c8037015e001419a82c31df100a60058013001a009416a875f064200a401c80310092120c40f887d22420cd425d8efa8093002c0148e4080630c84006875f004a0b540058013005200e435283350062389c71e8037015e001416140318d4a207c018888510620124044805b1d2500e63728e451e1e3c4c74f86b1014500a6006802505aa0c8418f86e500bd002e01486e50016015a014c00300b23c22012c025002a00343af8321063e000c0148fcf1d6e3f2419a8fa500ba00e477a405d800600a4012805981fa3e02014c025001a1d7c18f81711e9a00940b88015063e3d1c19a802502e20034190831f00523cf401c8ea280530c7c012817102ce3b92012c00d0ebe0c7c01480590026)) (q (ReplayFast.packedGroup 1 0xc4048241000e0014001800100220504117800b0051001e32380038f6a0014001800703e2000420980c5009e0e7a003c001000e003405d80030022) (ReplayFast.packedGroup 0 0x3048200141cf80210001000e4048002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42192 : (runProg 6 (evenMask 217) (s42192,get4 s42192 0) p42192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h78 h87 h88 h91 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s42192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3244 128),(R Z7647 u88 88),(R u1 Z3 1)⟩,⟨Z606,(R Z4350 u22 22),Z606,Z606⟩,⟨(R (R Z1594 u23 23) u27 27),Z5246,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u107 Z2277 107),(R (R Z6580 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z159,Z3491,Z7835,Z159⟩,⟨(R u113 (R u65 Z872 65) 113),Z4740,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R (R Z5588 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u49 Z2505 49),(R (R Z6848 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3683,Z292,Z292⟩,⟨(R Z1040 u88 88),(R Z4913 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1987,Z5762,Z1987,Z1987⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7110 u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4022,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,(R Z5072 u78 78),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6246 u16 16) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,(R Z7674 u88 88),(R u65 Z29 65)⟩,⟨(R u45 Z634 45),(R (R Z4474 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5271,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),Z6684,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z180,Z3545,Z180,Z180⟩,⟨Z932,Z4776,Z932,Z932⟩,⟨Z1876,Z5624,Z1876,Z1876⟩,⟨(R u49 Z2524 49),(R Z6905 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z330,Z3759,Z330,Z330⟩,⟨Z1131,Z4951,Z1131,Z1131⟩,⟨Z2022,Z5964,Z2022,Z2022⟩,⟨Z2731,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z476,(R Z4122 u78 78),Z476,Z476⟩,⟨Z1353,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1353,Z1353⟩,⟨Z2199,Z6306,Z2199,Z2199⟩,⟨Z2992,Z7401,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R (R Z7738 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),(R (R Z4494 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R (R Z5356 u27 27) u91 91),Z1749,Z1749⟩,⟨(R u45 Z2338 45),(R (R Z6739 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3609,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z992,(R (R Z4838 u27 27) u91 91),Z992,Z992⟩,⟨(R u45 Z1904 45),(R (R Z5672 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2556 113),Z6954,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3829,Z354,Z354⟩,⟨(R u87 Z1193 87),(R (R Z4995 u27 27) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2052 56),Z6020,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2795 56),(R (R Z7295 u16 16) u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4188 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1450,(R Z5156 u78 78),Z1450,Z1450⟩,⟨(R u43 Z2225 43),(R (R Z6414 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7456 u30 30) u94 94),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R (R Z7778 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z810,Z4570,Z810,Z810⟩,⟨Z1784,Z5397,Z1784,Z1784⟩,⟨Z2435,Z6786,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨Z1008,Z4863,Z1008,Z1008⟩,⟨Z1965,Z5709,Z1965,Z1965⟩,⟨(R u113 Z2617 113),Z7017,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z381,Z3881,Z381,Z381⟩,⟨(R Z1278 u27 27),Z5024,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2069 56),Z6148,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2850 56),(R (R Z7333 u16 16) u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4267 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1491 u30 30),Z5197,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2242,(R Z6484 u88 88),Z2242,Z2242⟩,⟨(R u128 (R u126 Z3185 126) 128),(R (R Z7534 u30 30) u94 94),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u126 Z3293 126) 128),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u1 Z12 1)⟩,⟨Z610,(R (R Z4421 u27 27) u91 91),Z610,Z610⟩,⟨(R u87 Z1606 87),(R (R Z5250 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2301 45),(R (R Z6588 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z164,Z3498,Z164,Z164⟩,⟨(R Z904 u22 22),(R Z4752 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1859,(R (R Z5592 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2509 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3707,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4921,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1991,Z5773,Z1991,Z1991⟩,⟨(R u49 Z2688 49),(R (R Z7139 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4069,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z5079 u78 78),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2949 60),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R (R Z7688 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R u109 Z663 109),(R (R Z4478 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u128 Z1661 128),Z5284,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2323 109),(R Z6715 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z184,Z3553,Z184,Z184⟩,⟨(R (R Z957 u23 23) u27 27),Z4788,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1880,(R (R Z5654 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u49 Z2528 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3763,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1144 u88 88),(R Z4960 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,Z5980,Z2032,Z2032⟩,⟨(R u126 Z2769 126),(R (R Z7239 u30 30) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z483,(R Z4140 u78 78),Z483,Z483⟩,⟨(R Z1358 u94 94),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7417,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3394,Z7755,(R u65 Z66 65)⟩,⟨Z752,(R (R Z4510 u27 27) u91 91),Z752,Z752⟩,⟨Z1768,Z5364,Z1768,Z1768⟩,⟨(R u109 Z2360 109),(R Z6765 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3615,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z996,(R (R Z4842 u27 27) u91 91),Z996,Z996⟩,⟨(R u109 Z1924 109),(R (R Z5679 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,(R Z6975 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨(R (R u87 Z1197 87) u88 88),Z5003,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2056,Z6048,Z2056,Z2056⟩,⟨(R u87 Z2828 87),(R Z7301 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4208 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5164 u78 78),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2229 107),Z6432,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3121 45),Z7468,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,(R (R Z7785 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z821,Z4592,Z821,Z821⟩,⟨(R u43 Z1802 43),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6796,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3660,Z262,Z262⟩,⟨Z1018,Z4875,Z1018,Z1018⟩,⟨Z1969,Z5717,Z1969,Z1969⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z388,Z3885,Z388,Z388⟩,⟨Z1299,Z5041,Z1299,Z1299⟩,⟨Z2080,Z6174,Z2080,Z2080⟩,⟨(R u56 Z2859 56),(R (R Z7338 u16 16) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4280,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1510,Z5203,Z1510,Z1510⟩,⟨(R u43 Z2246 43),(R (R Z6534 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R u126 Z3198 126) 128),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u65 Z21 65)⟩,⟨Z614,Z4436,Z614,Z614⟩,⟨Z1614,(R (R Z5257 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u45 Z2310 45),(R (R Z6596 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z172,Z3505,Z172,Z172⟩,⟨Z920,(R Z4761 u78 78),Z920,Z920⟩,⟨Z1864,Z5600,Z1864,Z1864⟩,⟨(R u113 Z2513 113),Z6886,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z307,Z3715,Z307,Z307⟩,⟨(R u87 Z1072 87),Z4927,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,Z5791,Z1995,Z1995⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R (R Z4074 u27 27) u91 91),Z455,Z455⟩,⟨Z1336,(R Z5087 u78 78),Z1336,Z1336⟩,⟨Z2176,(R Z6270 u16 16),Z2176,Z2176⟩,⟨(R u60 Z2962 60),(R Z7383 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z7723,(R u1 Z38 1)⟩,⟨(R Z693 u16 16),(R (R Z4483 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2327 109),(R (R Z6722 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z188,Z3560,Z188,Z188⟩,⟨(R u87 Z968 87),Z4798,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1884,(R (R Z5658 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u49 Z2532 49),(R Z6929 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3771,Z341,Z341⟩,⟨(R u87 Z1185 87),Z4982,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,(R (R Z5994 u30 30) u94 94),Z2043,Z2043⟩,⟨Z2779,(R (R Z7261 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z499,(R (R (R Z4144 u27 27) u78 78) u91 91),Z499,Z499⟩,⟨(R u60 Z1426 60),(R Z5139 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2214 43),(R Z6356 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R Z7429 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3403,Z7763,(R u65 Z70 65)⟩,⟨Z758,Z4520,Z758,Z758⟩,⟨Z1772,Z5374,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1000,Z4849,Z1000,Z1000⟩,⟨Z1939,(R (R Z5686 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R Z6979 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,⟨(R u56 Z1219 56),Z5011,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2060,Z6092,Z2060,Z2060⟩,⟨(R u87 Z2832 87),(R (R Z7308 u16 16) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4221,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1465 u124 124),(R Z5171 u78 78),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2234 107),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7502 u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R (R Z7792 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R Z827 u78 78),Z4656,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2481 128),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z271 u22 22),Z3671,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1025,Z4884,Z1025,Z1025⟩,⟨Z1976,Z5731,Z1976,Z1976⟩,⟨(R u60 Z2648 60),Z7068,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z397,Z4000,Z397,Z397⟩,⟨Z1305,(R Z5060 u78 78),Z1305,Z1305⟩,⟨Z2088,(R (R Z6198 u30 30) u94 94),Z2088,Z2088⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7347 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z594,Z4294,Z594,Z594⟩,⟨(R Z1516 u94 94),(R Z5214 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6552,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3232 u64 64),(R (R Z7601 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R Z7662 u88 88),(R u65 Z25 65)⟩,⟨Z618,(R (R Z4470 u27 27) u91 91),Z618,Z618⟩,⟨Z1630,Z5261,Z1630,Z1630⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3521,Z176,Z176⟩,⟨Z924,(R (R Z4772 u27 27) u91 91),Z924,Z924⟩,⟨Z1870,Z5610,Z1870,Z1870⟩,⟨(R u113 Z2517 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3735,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1083 87),Z4932,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2017,Z5818,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z466,Z4080,Z466,Z466⟩,⟨Z1343,(R Z5116 u78 78),Z1343,Z1343⟩,⟨Z2195,(R Z6280 u16 16),Z2195,Z2195⟩,⟨Z2982,(R Z7389 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R (R Z7734 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4490 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1731,(R (R Z5352 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u45 Z2331 45),(R Z6732 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z192,Z3585,Z192,Z192⟩,⟨(R Z986 u91 91),Z4829,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1888,(R (R Z5665 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u113 Z2552 113),Z6941,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3823,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1189 87),(R (R Z4991 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,Z6012,Z2048,Z2048⟩,⟨(R u56 Z2789 56),Z7284,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4168 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1431 60),(R Z5149 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2221 43),(R (R Z6368 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7444 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R (R Z7773 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z775,Z4553,Z775,Z775⟩,⟨Z1779,Z5383,Z1779,Z1779⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6779,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1004,Z4858,Z1004,Z1004⟩,⟨Z1956,(R (R Z5693 u27 27) u91 91),Z1956,Z1956⟩,⟨(R u113 Z2612 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3866,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨(R u56 Z2065 56),Z6130,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2843 56),(R Z7317 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z559 u91 91),Z4250,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1483,(R Z5178 u78 78),Z1483,Z1483⟩,⟨(R u107 Z2238 107),(R Z6472 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3145 109),(R Z7508 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z150,Z3465,Z7805,Z150⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2493 49),(R Z6824 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z283,Z3677,Z283,Z283⟩,⟨Z1035,(R Z4908 u78 78),Z1035,Z1035⟩,⟨Z1982,Z5753,Z1982,Z1982⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7086 u30 30) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4004 u27 27) u91 91),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1310,(R Z5064 u78 78),Z1310,Z1310⟩,⟨(R Z2098 u120 120),Z6220,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u113 Z2921 113),(R Z7357 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z602,(R (R (R Z4323 u22 22) u27 27) u91 91),Z602,Z602⟩,⟨Z1575,Z5236,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R (R Z6572 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3237,(R Z7640 u88 88),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3246 128),(R Z7648 u88 88),(R u1 Z4 1)⟩,⟨Z607,(R Z4352 u22 22),Z607,Z607⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5247 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R Z2294 u124 124),(R (R Z6582 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z160,Z3493,Z160,Z160⟩,⟨(R u113 (R u65 Z875 65) 113),Z4744,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z5589 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3684,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1041 u88 88),(R Z4914 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1988,Z5763,Z1988,Z1988⟩,⟨Z2681,(R Z7112 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z429,Z4046,Z429,Z429⟩,⟨Z1321,(R Z5075 u78 78),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6248 u16 16) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2937 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,(R Z7675 u88 88),(R u65 Z30 65)⟩,⟨(R u109 Z657 109),(R (R Z4475 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5272,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2320 109),Z6694,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z181,Z3546,Z181,Z181⟩,⟨Z933,Z4777,Z933,Z933⟩,⟨Z1877,Z5631,Z1877,Z1877⟩,⟨(R u49 Z2525 49),(R Z6917 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3760,Z331,Z331⟩,⟨Z1140,(R Z4953 u22 22),Z1140,Z1140⟩,⟨Z2025,Z5972,Z2025,Z2025⟩,⟨Z2734,(R Z7233 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z477,(R Z4124 u78 78),Z477,Z477⟩,⟨(R Z1354 u94 94),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2201,Z6312,Z2201,Z2201⟩,⟨(R Z2996 u124 124),(R (R Z7402 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3386,(R (R Z7739 u30 30) u94 94),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),(R (R Z4495 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R (R Z5357 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u109 Z2356 109),Z6740,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3610,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z993,(R (R Z4839 u27 27) u91 91),Z993,Z993⟩,⟨(R u45 Z1905 45),(R (R Z5673 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2557 113),(R Z6972 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨(R u87 Z1194 87),(R (R Z4996 u27 27) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2053,Z6024,Z2053,Z2053⟩,⟨Z2801,(R Z7297 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1451,(R Z5157 u78 78),Z1451,Z1451⟩,⟨(R u107 Z2226 107),(R (R Z6416 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,(R (R Z7457 u30 30) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R (R Z7782 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z811,Z4572,Z811,Z811⟩,⟨(R u43 Z1789 43),Z5398,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2456 u64 64),Z6788,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z249,Z3653,Z249,Z249⟩,⟨Z1009,Z4867,Z1009,Z1009⟩,⟨Z1966,Z5710,Z1966,Z1966⟩,⟨Z2626,Z7022,Z2626,Z2626⟩⟩,⟨⟨Z383,Z3882,Z383,Z383⟩,⟨Z1286,Z5028,Z1286,Z1286⟩,⟨Z2076,Z6152,Z2076,Z2076⟩,⟨(R u56 Z2852 56),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4268 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1492,Z5199,Z1492,Z1492⟩,⟨(R u43 Z2243 43),(R (R Z6498 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u126 Z3186 126) 128),(R (R Z7535 u30 30) u94 94),(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u126 Z3294 126) 128),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u1 Z18 1)⟩,⟨Z611,(R (R Z4422 u27 27) u91 91),Z611,Z611⟩,⟨Z1608,(R (R Z5251 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 Z2306 45),(R (R Z6590 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z165,Z3500,Z165,Z165⟩,⟨(R Z905 u22 22),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1861,(R (R Z5593 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2510 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3708,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4924,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1992,Z5774,Z1992,Z1992⟩,⟨(R u49 Z2693 49),(R (R Z7140 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z443 65),Z4071,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1328 u30 30),(R Z5080 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6262 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2950 60),(R Z7371 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R (R Z7697 u30 30) u94 94),Z35⟩,⟨(R u109 Z664 109),(R (R Z4479 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1670 128),Z5285,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 Z2324 109),Z6716,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z185,Z3555,Z185,Z185⟩,⟨(R (R Z958 u23 23) u27 27),Z4789,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1881,(R (R Z5655 u27 27) u91 91),Z1881,Z1881⟩,⟨(R u49 Z2529 49),(R Z6924 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z3764,Z335,Z335⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z4961 u22 22),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2035,(R Z5984 u88 88),Z2035,Z2035⟩,⟨Z2770,(R (R Z7248 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z488,(R (R (R Z4141 u27 27) u78 78) u91 91),Z488,Z488⟩,⟨(R Z1359 u94 94),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2206,Z6332,Z2206,Z2206⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7424 u88 88),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,Z7756,(R u65 Z67 65)⟩,⟨Z753,(R (R Z4511 u27 27) u91 91),Z753,Z753⟩,⟨Z1769,Z5366,Z1769,Z1769⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6767 u16 16) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z997,(R (R Z4843 u27 27) u91 91),Z997,Z997⟩,⟨(R u109 Z1925 109),(R (R Z5680 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),(R Z6976 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z363,Z3858,Z363,Z363⟩,⟨(R (R u87 Z1198 87) u88 88),Z5004,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u56 Z2057 56),(R (R Z6066 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u87 Z2829 87),(R Z7302 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4209,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5165 u78 78),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2230 107),Z6444,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3124 45),Z7471,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,(R (R Z7787 u30 30) u94 94),(R u65 Z126 65)⟩,⟨(R Z824 u78 78),Z4600,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1815 107),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6797 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3665,Z265,Z265⟩,⟨Z1019,Z4876,Z1019,Z1019⟩,⟨Z1970,Z5718,Z1970,Z1970⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7062 u16 16),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z390,Z3886,Z390,Z390⟩,⟨(R Z1301 u91 91),Z5042,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2082,Z6178,Z2082,Z2082⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7339 u16 16) u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4286,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1513 u94 94),Z5207,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z6536 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3201 126),(R Z7572 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R (R (R Z7657 u30 30) u88 88) u94 94),(R u65 Z22 65)⟩,⟨Z615,Z4452,Z615,Z615⟩,⟨(R u87 Z1618 87),Z5258,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2311 45),Z6638,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z173,Z3515,Z173,Z173⟩,⟨Z921,(R Z4763 u78 78),Z921,Z921⟩,⟨Z1866,Z5601,Z1866,Z1866⟩,⟨(R u113 Z2514 113),Z6887,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z309,Z3716,Z309,Z309⟩,⟨Z1076,Z4928,Z1076,Z1076⟩,⟨Z1996,Z5796,Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z7164,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,(R (R Z4075 u27 27) u91 91),Z459,Z459⟩,⟨Z1337,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1337,Z1337⟩,⟨Z2177,(R Z6272 u16 16),Z2177,Z2177⟩,⟨(R Z2971 u62 62),(R Z7384 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z7724,(R u1 Z39 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4484 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5340 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2328 109),Z6723,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z189,Z3564,Z189,Z189⟩,⟨(R u87 Z969 87),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1885,(R (R Z5662 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z6932,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3773,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1186 87),Z4983,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,(R (R Z5996 u30 30) u94 94),Z2044,Z2044⟩,⟨(R u126 Z2780 126),(R (R Z7263 u30 30) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z500,(R Z4156 u78 78),Z500,Z500⟩,⟨(R u60 Z1428 60),(R Z5140 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2216 43),Z6358,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7430 u88 88),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R (R Z7770 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z772,Z4522,Z772,Z772⟩,⟨Z1774,Z5376,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1001,Z4850,Z1001,Z1001⟩,⟨Z1943,(R (R Z5687 u27 27) u91 91),Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R Z6980 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨(R u56 Z1220 56),Z5012,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2061 56),Z6094,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u87 Z2833 87),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4226,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R Z5172 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2235 107),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z7797,Z139⟩,⟨Z828,Z4676,Z828,Z828⟩,⟨(R u107 Z1828 107),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2483,(R Z6821 u88 88),Z2483,Z2483⟩⟩,⟨⟨(R Z273 u22 22),Z3672,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1029,Z4888,Z1029,Z1029⟩,⟨Z1979,Z5737,Z1979,Z1979⟩,⟨Z2664,Z7075,Z2664,Z2664⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4001 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1306 u91 91),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2090,(R (R Z6200 u30 30) u94 94),Z2090,Z2090⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z596,Z4296,Z596,Z596⟩,⟨(R Z1517 u94 94),(R Z5217 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2251 43),Z6554,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3234 u64 64),(R (R (R Z7634 u30 30) u88 88) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R Z7667 u88 88),(R u65 Z26 65)⟩,⟨(R u45 Z622 45),(R (R Z4471 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5267,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z177,Z3522,Z177,Z177⟩,⟨Z926,Z4773,Z926,Z926⟩,⟨Z1873,Z5611,Z1873,Z1873⟩,⟨(R u113 Z2518 113),Z6893,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3741,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1093,Z4936,Z1093,Z1093⟩,⟨Z2018,Z5856,Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z7182 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,⟨Z1347,(R Z5117 u78 78),Z1347,Z1347⟩,⟨Z2196,(R Z6284 u16 16),Z2196,Z2196⟩,⟨(R u126 Z2989 126),(R Z7390 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,(R (R Z7735 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z724,(R (R Z4491 u27 27) u91 91),Z724,Z724⟩,⟨Z1742,(R (R Z5353 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u45 Z2333 45),Z6733,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z193,Z3589,Z193,Z193⟩,⟨Z989,Z4830,Z989,Z989⟩,⟨Z1889,(R (R Z5666 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2553 113),Z6943,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3826,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),(R (R Z4992 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z6014,Z2049,Z2049⟩,⟨(R u56 Z2790 56),Z7287,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4170 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1432 60),(R Z5150 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2222 43),Z6380,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7448,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R (R Z7774 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z776,Z4554,Z776,Z776⟩,⟨Z1780,Z5385,Z1780,Z1780⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6781 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1005,Z4859,Z1005,Z1005⟩,⟨Z1959,(R (R Z5697 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u113 Z2613 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3868,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1260,Z5020,Z1260,Z1260⟩,⟨(R u56 Z2066 56),(R (R Z6134 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2844 56),(R Z7322 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1484,(R Z5182 u78 78),Z1484,Z1484⟩,⟨(R u107 Z2239 107),(R Z6476 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3147 109),(R (R Z7522 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z152,Z3467,Z7818,Z152⟩,⟨(R u49 (R u1 Z849 1) 49),Z4735,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,(R Z5482 u22 22),Z1841,Z1841⟩,⟨(R u49 Z2495 49),(R Z6826 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z285,Z3679,Z285,Z285⟩,⟨(R Z1036 u88 88),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1984,Z5754,Z1984,Z1984⟩,⟨(R Z2677 u120 120),Z7088,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z404 u88 88),Z4010,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1311,(R Z5065 u78 78),Z1311,Z1311⟩,⟨(R Z2099 u120 120),(R Z6236 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2924 113),(R Z7359 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z603,(R (R (R Z4324 u22 22) u27 27) u91 91),Z603,Z603⟩,⟨Z1576,Z5238,Z1576,Z1576⟩,⟨(R u107 Z2272 107),(R (R Z6574 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3238 128),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3255,(R Z7649 u88 88),(R u1 Z8 1)⟩,⟨Z608,(R Z4367 u22 22),Z608,Z608⟩,⟨(R u87 Z1600 87),(R (R Z5248 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2299 45),(R (R Z6584 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z161,Z3495,Z161,Z161⟩,⟨(R u113 (R u65 Z876 65) 113),Z4750,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R (R Z5590 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2507 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3686,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1042,(R Z4915 u78 78),Z1042,Z1042⟩,⟨Z1989,Z5767,Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R (R Z7128 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6254 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,(R Z7678 u88 88),(R u65 Z31 65)⟩,⟨(R u109 Z659 109),(R (R Z4476 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1657,Z5276,Z1657,Z1657⟩,⟨(R u109 Z2321 109),Z6696,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z182,Z3547,Z182,Z182⟩,⟨Z934,Z4783,Z934,Z934⟩,⟨Z1878,Z5633,Z1878,Z1878⟩,⟨(R u49 Z2526 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3761,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z4954 u22 22) u27 27) u91 91),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2028,Z5974,Z2028,Z2028⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7234 u88 88),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z478,(R Z4126 u78 78),Z478,Z478⟩,⟨(R Z1355 u94 94),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2202,(R (R Z6314 u30 30) u94 94),Z2202,Z2202⟩,⟨Z2999,Z7405,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,Z7749,(R u65 Z64 65)⟩,⟨(R Z749 u16 16),(R (R Z4496 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R (R Z5358 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u109 Z2357 109),Z6745,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z994,(R (R Z4840 u27 27) u91 91),Z994,Z994⟩,⟨Z1913,(R (R Z5674 u27 27) u91 91),Z1913,Z1913⟩,⟨(R u113 Z2558 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3831,Z357,Z357⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4997 u27 27) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2054,Z6032,Z2054,Z2054⟩,⟨Z2804,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z516 43),Z4202,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1453,(R Z5158 u78 78),Z1453,Z1453⟩,⟨(R u107 Z2227 107),Z6424,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3117 45),(R (R Z7459 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R (R Z7783 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z812,Z4586,Z812,Z812⟩,⟨(R u43 Z1792 43),Z5402,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2457 u16 16),Z6790,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z256,Z3654,Z256,Z256⟩,⟨Z1015,Z4868,Z1015,Z1015⟩,⟨Z1967,Z5711,Z1967,Z1967⟩,⟨Z2628,(R Z7053 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z384,Z3883,Z384,Z384⟩,⟨Z1287,Z5031,Z1287,Z1287⟩,⟨Z2077,Z6156,Z2077,Z2077⟩,⟨(R u56 Z2853 56),(R (R Z7335 u16 16) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4270,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,Z5200,Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6518,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u126 Z3195 126) 128),(R (R Z7536 u30 30) u94 94),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3300 128),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u65 Z19 65)⟩,⟨Z612,(R (R Z4423 u27 27) u91 91),Z612,Z612⟩,⟨(R u87 Z1612 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2307 45),(R (R Z6592 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z166,Z3501,Z166,Z166⟩,⟨(R Z906 u22 22),(R Z4758 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1862,(R (R Z5597 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2511 113),Z6869,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨(R u87 Z1070 87),(R (R Z4925 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,Z5778,Z1993,Z1993⟩,⟨(R u49 Z2694 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u30 30),(R Z5081 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2155,(R Z6264 u16 16),Z2155,Z2155⟩,⟨(R u60 Z2960 60),(R Z7377 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z7701 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R Z665 u78 78),(R (R Z4480 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5291,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 Z2325 109),Z6717,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z186,Z3557,Z186,Z186⟩,⟨(R Z959 u23 23),Z4792,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1882,(R (R Z5656 u27 27) u91 91),Z1882,Z1882⟩,⟨(R u49 Z2530 49),(R Z6925 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3765,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1146 u94 94),(R (R Z4979 u27 27) u91 91),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2038,Z5986,Z2038,Z2038⟩,⟨(R u126 Z2777 126),(R (R Z7257 u30 30) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z489,(R (R (R Z4142 u27 27) u78 78) u91 91),Z489,Z489⟩,⟨Z1413,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1413,Z1413⟩,⟨(R u43 Z2212 43),Z6334,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,Z7759,(R u65 Z68 65)⟩,⟨Z755,(R (R Z4512 u27 27) u91 91),Z755,Z755⟩,⟨Z1770,Z5367,Z1770,Z1770⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6769 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z998,(R (R Z4844 u27 27) u91 91),Z998,Z998⟩,⟨(R u109 Z1930 109),(R (R Z5681 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),(R Z6977 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,Z3859,Z365,Z365⟩,⟨(R (R u87 Z1199 87) u88 88),Z5005,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2058,(R (R Z6068 u30 30) u94 94),Z2058,Z2058⟩,⟨Z2830,(R Z7304 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z530 43),Z4214,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5166 u78 78),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u107 Z2232 107),(R Z6454 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3125 45),Z7474,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R (R Z7788 u30 30) u94 94),(R u65 Z127 65)⟩,⟨(R Z825 u78 78),Z4604,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1818 107),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u128 Z2478 128),Z6801,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R Z268 u22 22),Z3668,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1973,Z5724,Z1973,Z1973⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7063 u16 16),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z392,Z3976,Z392,Z392⟩,⟨(R Z1302 u91 91),Z5050,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2084,Z6184,Z2084,Z2084⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7340 u16 16) u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z592,Z4290,Z592,Z592⟩,⟨(R Z1514 u94 94),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6538,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7588 u30 30) u94 94),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R (R (R Z7658 u30 30) u88 88) u94 94),(R u65 Z23 65)⟩,⟨Z616,Z4468,Z616,Z616⟩,⟨(R Z1621 u91 91),Z5259,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2312 45),Z6640,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z174,Z3517,Z174,Z174⟩,⟨Z922,Z4768,Z922,Z922⟩,⟨Z1867,Z5607,Z1867,Z1867⟩,⟨(R u113 Z2515 113),(R Z6889 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨Z1077,Z4929,Z1077,Z1077⟩,⟨Z2012,Z5802,Z2012,Z2012⟩,⟨(R u113 Z2713 113),(R Z7173 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z460,(R (R Z4076 u27 27) u91 91),Z460,Z460⟩,⟨Z1341,(R (R Z5096 u22 22) u78 78),Z1341,Z1341⟩,⟨Z2178,(R Z6274 u16 16),Z2178,Z2178⟩,⟨(R u126 Z2978 126),(R Z7385 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,Z7727,(R u1 Z40 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4488 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5342,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2329,Z6724,Z2329,Z2329⟩⟩,⟨⟨Z190,Z3569,Z190,Z190⟩,⟨Z972,(R (R Z4826 u27 27) u91 91),Z972,Z972⟩,⟨Z1886,(R (R Z5663 u27 27) u91 91),Z1886,Z1886⟩,⟨(R u113 Z2550 113),Z6939,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3774,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1187 87),Z4986,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z6000,Z2046,Z2046⟩,⟨(R Z2783 u120 120),Z7278,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z501,(R Z4162 u78 78),Z501,Z501⟩,⟨(R u60 Z1429 60),(R Z5142 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2217 43),Z6362,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u60 Z3056 60),(R Z7431 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z87,Z3415,(R (R Z7771 u30 30) u94 94),Z87⟩,⟨Z773,Z4524,Z773,Z773⟩,⟨Z1775,Z5377,Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1002,Z4851,Z1002,Z1002⟩,⟨Z1950,(R (R Z5688 u27 27) u91 91),Z1950,Z1950⟩,⟨(R u113 Z2604 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3863,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1221 56),Z5013,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2063 56),(R Z6108 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R Z2834 u120 120),(R Z7314 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4232,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R Z5173 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2236 107),(R Z6464 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7506 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z7803,Z141⟩,⟨(R Z829 u78 78),Z4692,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1830 107),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2490 49),(R Z6822 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3674,Z276,Z276⟩,⟨Z1030,Z4897,Z1030,Z1030⟩,⟨Z1980,Z5742,Z1980,Z1980⟩,⟨Z2670,Z7076,Z2670,Z2670⟩⟩,⟨⟨Z401,(R (R Z4002 u27 27) u91 91),Z401,Z401⟩,⟨Z1307,(R Z5062 u78 78),Z1307,Z1307⟩,⟨Z2093,Z6216,Z2093,Z2093⟩,⟨(R u49 Z2902 49),(R Z7354 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z597,(R (R (R Z4321 u22 22) u27 27) u91 91),Z597,Z597⟩,⟨Z1518,(R Z5221 u22 22),Z1518,Z1518⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6558,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3235 u64 64),(R Z7638 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,(R Z7668 u88 88),(R u65 Z27 65)⟩,⟨(R u45 Z627 45),(R (R Z4472 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5269,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2316 109),Z6677,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z178,Z3524,Z178,Z178⟩,⟨Z927,Z4774,Z927,Z927⟩,⟨Z1874,Z5612,Z1874,Z1874⟩,⟨(R u113 Z2521 113),Z6895,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨Z1127,(R (R Z4940 u27 27) u91 91),Z1127,Z1127⟩,⟨Z2020,Z5960,Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R Z7183 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,⟨Z1348,(R Z5126 u78 78),Z1348,Z1348⟩,⟨Z2197,Z6296,Z2197,Z2197⟩,⟨(R u126 Z2990 126),(R Z7392 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R (R Z7736 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z741,(R (R Z4492 u27 27) u91 91),Z741,Z741⟩,⟨Z1745,(R (R Z5354 u27 27) u91 91),Z1745,Z1745⟩,⟨(R u45 Z2334 45),Z6734,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z990,Z4831,Z990,Z990⟩,⟨Z1890,(R (R Z5667 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u113 Z2554 113),(R Z6947 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z348,Z3827,Z348,Z348⟩,⟨(R u87 Z1191 87),(R (R Z4993 u27 27) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,Z6016,Z2050,Z2050⟩,⟨(R u56 Z2792 56),(R Z7293 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4172 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1433 60),(R Z5151 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2223 43),Z6382,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7453 u30 30) u94 94),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,(R (R Z7776 u30 30) u94 94),(R u1 Z99 1)⟩,⟨Z808,Z4556,Z808,Z808⟩,⟨Z1781,Z5389,Z1781,Z1781⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6783,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1006,Z4860,Z1006,Z1006⟩,⟨Z1962,(R (R Z5701 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u113 Z2614 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1275 u27 27),Z5021,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2067,(R (R Z6136 u30 30) u94 94),Z2067,Z2067⟩,⟨(R u56 Z2846 56),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z573,(R (R Z4265 u27 27) u91 91),Z573,Z573⟩,⟨(R Z1489 u30 30),Z5195,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6478 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),Z7525,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z156,Z3488,Z7825,Z156⟩,⟨(R u49 (R u1 Z850 1) 49),Z4738,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z5494 u22 22),Z1847,Z1847⟩,⟨(R u49 Z2497 49),(R (R Z6839 u30 30) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,⟨(R Z1037 u88 88),(R Z4910 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1985,Z5756,Z1985,Z1985⟩,⟨(R Z2678 u124 124),(R Z7108 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z405 u88 88),Z4012,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1315,(R Z5067 u78 78),Z1315,Z1315⟩,⟨(R Z2100 u120 120),(R Z6238 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z604,(R Z4341 u22 22),Z604,Z604⟩,⟨Z1582,Z5239,Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R (R Z6576 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3241 128),(R Z7644 u88 88),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3263,(R Z7650 u88 88),(R u1 Z9 1)⟩,⟨Z609,(R Z4368 u22 22),Z609,Z609⟩,⟨Z1601,(R (R Z5249 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R (R Z6586 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z162,Z3496,Z162,Z162⟩,⟨Z883,(R Z4751 u78 78),Z883,Z883⟩,⟨Z1858,(R (R Z5591 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2508 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3688,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4920 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1990,Z5769,Z1990,Z1990⟩,⟨(R u49 Z2687 49),Z7131,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4052 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,(R Z5078 u78 78),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R Z7682 u88 88),(R u65 Z32 65)⟩,⟨(R u109 Z660 109),(R (R Z4477 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 Z1658 128),Z5277,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2322 109),Z6713,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z183,Z3550,Z183,Z183⟩,⟨Z936,(R (R Z4787 u27 27) u91 91),Z936,Z936⟩,⟨Z1879,(R (R Z5653 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u49 Z2527 49),(R Z6922 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z333,Z3762,Z333,Z333⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4959 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2029,Z5976,Z2029,Z2029⟩,⟨(R u126 Z2768 126),(R Z7235 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z480,(R (R Z4132 u22 22) u78 78),Z480,Z480⟩,⟨(R Z1356 u94 94),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2203,(R (R Z6316 u30 30) u94 94),Z2203,Z2203⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7406,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3392,Z7754,(R u65 Z65 65)⟩,⟨Z751,(R (R Z4509 u27 27) u91 91),Z751,Z751⟩,⟨Z1756,(R (R Z5362 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6764 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z207 1),Z3614,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z995,(R (R Z4841 u27 27) u91 91),Z995,Z995⟩,⟨(R u109 Z1918 109),(R (R Z5675 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2574,(R Z6974 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z359,Z3847,Z359,Z359⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5001 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u56 Z2055 56),(R Z6038 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2827,(R Z7300 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4206 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1456,(R Z5160 u78 78),Z1456,Z1456⟩,⟨(R u107 Z2228 107),Z6428,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3119 45),Z7462,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R (R Z7784 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z820,Z4588,Z820,Z820⟩,⟨(R u43 Z1801 43),Z5407,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6794 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z258,Z3656,Z258,Z258⟩,⟨Z1017,Z4871,Z1017,Z1017⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7056 u16 16) u88 88),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨Z1290,Z5035,Z1290,Z1290⟩,⟨Z2079,Z6160,Z2079,Z2079⟩,⟨(R u56 Z2856 56),(R (R Z7337 u16 16) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z589,Z4278,Z589,Z589⟩,⟨Z1509,Z5202,Z1509,Z1509⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6522,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u128 (R u126 Z3196 126) 128),Z7552,(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u126 Z3306 126) 128),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u65 Z20 65)⟩,⟨Z613,(R (R Z4424 u27 27) u91 91),Z613,Z613⟩,⟨(R u87 Z1613 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),(R (R Z6594 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z167,Z3503,Z167,Z167⟩,⟨(R Z908 u22 22),(R Z4760 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1863,Z5599,Z1863,Z1863⟩,⟨(R u113 Z2512 113),(R Z6885 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z302,Z3712,Z302,Z302⟩,⟨(R u87 Z1071 87),Z4926,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,Z5789,Z1994,Z1994⟩,⟨(R u49 Z2700 49),Z7155,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4073 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1335,(R Z5083 u78 78),Z1335,Z1335⟩,⟨Z2175,(R Z6268 u16 16),Z2175,Z2175⟩,⟨(R u60 Z2961 60),(R Z7379 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R (R Z7703 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4481 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5297,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2326 109),(R Z6719 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z187,Z3559,Z187,Z187⟩,⟨(R Z960 u27 27),Z4794,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1883,(R (R Z5657 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u49 Z2531 49),(R Z6926 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3769,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4980,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2041,Z5990,Z2041,Z2041⟩,⟨(R u126 Z2778 126),(R (R Z7260 u30 30) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z495,(R (R (R Z4143 u27 27) u78 78) u91 91),Z495,Z495⟩,⟨Z1425,(R Z5138 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2213 43),Z6338,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7428 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,Z7760,(R u65 Z69 65)⟩,⟨Z756,Z4518,Z756,Z756⟩,⟨Z1771,Z5373,Z1771,Z1771⟩,⟨Z2382,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z999,(R (R Z4848 u27 27) u91 91),Z999,Z999⟩,⟨(R u109 Z1931 109),(R (R Z5682 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),(R Z6978 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1218,Z5007,Z1218,Z1218⟩,⟨(R u56 Z2059 56),Z6084,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u87 Z2831 87),(R Z7305 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4220,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5167 u78 78),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2233 107),(R Z6456 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7476,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R (R Z7791 u30 30) u94 94),(R u65 Z128 65)⟩,⟨(R Z826 u78 78),Z4620,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u128 Z2480 128),(R Z6819 u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R Z270 u22 22),Z3670,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1024,Z4882,Z1024,Z1024⟩,⟨Z1975,Z5725,Z1975,Z1975⟩,⟨(R u56 Z2647 56),(R Z7065 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z394,(R Z3980 u78 78),Z394,Z394⟩,⟨(R Z1304 u91 91),(R Z5057 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2086,Z6194,Z2086,Z2086⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z593,Z4292,Z593,Z593⟩,⟨(R Z1515 u94 94),(R Z5211 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2249 43),Z6548,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3211,Z7591,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R Z7661 u88 88),(R u65 Z24 65)⟩,⟨Z617,(R (R Z4469 u27 27) u91 91),Z617,Z617⟩,⟨Z1625,Z5260,Z1625,Z1625⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z175,Z3519,Z175,Z175⟩,⟨Z923,Z4771,Z923,Z923⟩,⟨Z1869,Z5609,Z1869,Z1869⟩,⟨(R u113 Z2516 113),Z6891,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z318,Z3733,Z318,Z318⟩,⟨(R u87 Z1082 87),Z4930,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2015,Z5806,Z2015,Z2015⟩,⟨(R u113 Z2714 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z463,Z4078,Z463,Z463⟩,⟨Z1342,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1342,Z1342⟩,⟨Z2179,(R Z6276 u16 16),Z2179,Z2179⟩,⟨(R u126 Z2979 126),(R Z7388 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R (R Z7733 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z696 u30 30),(R (R Z4489 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5347,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2330 45),Z6726,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z191,Z3581,Z191,Z191⟩,⟨(R u87 Z981 87),Z4827,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1887,(R (R Z5664 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z6940,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3813,Z344,Z344⟩,⟨(R u87 Z1188 87),Z4990,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,Z6008,Z2047,Z2047⟩,⟨Z2787,Z7283,Z2787,Z2787⟩⟩,⟨⟨Z505,(R Z4166 u78 78),Z505,Z505⟩,⟨Z1430,(R Z5143 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2218 43),(R (R Z6366 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 Z3067 60),(R (R Z7435 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R (R Z7772 u30 30) u94 94),Z88⟩,⟨Z774,Z4526,Z774,Z774⟩,⟨Z1778,Z5382,Z1778,Z1778⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6776 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1003,Z4852,Z1003,Z1003⟩,⟨Z1955,(R (R Z5692 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u113 Z2605 113),Z6995,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z376,Z3864,Z376,Z376⟩,⟨(R (R Z1222 u22 22) u23 23),Z5014,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2064,(R Z6124 u88 88),Z2064,Z2064⟩,⟨(R u56 Z2841 56),(R Z7315 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1481,(R Z5177 u78 78),Z1481,Z1481⟩,⟨(R u107 Z2237 107),(R Z6470 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3143 109),(R Z7507 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z146,Z3464,Z7804,Z146⟩,⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2491 49),(R Z6823 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z277,Z3675,Z277,Z277⟩,⟨Z1031,(R Z4904 u78 78),Z1031,Z1031⟩,⟨Z1981,Z5746,Z1981,Z1981⟩,⟨(R (R Z2675 u120 120) u124 124),Z7079,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4003 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1309,(R Z5063 u78 78),Z1309,Z1309⟩,⟨(R Z2096 u120 120),Z6218,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u49 Z2908 49),(R Z7356 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z599,(R (R (R Z4322 u22 22) u27 27) u91 91),Z599,Z599⟩,⟨Z1572,(R (R Z5235 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u107 Z2269 107),(R (R Z6570 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3236 u64 64),(R Z7639 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7673 u88 88),(R u65 Z28 65)⟩,⟨(R u45 Z628 45),(R (R Z4473 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5270,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2317 109),Z6682,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z179,Z3525,Z179,Z179⟩,⟨Z930,Z4775,Z930,Z930⟩,⟨Z1875,Z5616,Z1875,Z1875⟩,⟨Z2522,Z6898,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z329 87),Z3758,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1128,Z4944,Z1128,Z1128⟩,⟨Z2021,Z5962,Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z4120,Z475,Z475⟩,⟨Z1349,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1349,Z1349⟩,⟨Z2198,(R Z6304 u88 88),Z2198,Z2198⟩,⟨(R u126 Z2991 126),(R Z7399 u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3384,(R (R Z7737 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),(R (R Z4493 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,(R (R Z5355 u27 27) u91 91),Z1748,Z1748⟩,⟨(R u45 Z2336 45),(R Z6736 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z991,Z4837,Z991,Z991⟩,⟨(R u45 Z1892 45),(R (R Z5671 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z353,Z3828,Z353,Z353⟩,⟨(R u87 Z1192 87),(R (R Z4994 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2051,Z6018,Z2051,Z2051⟩,⟨(R u56 Z2793 56),(R Z7294 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4186 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1434 u27 27),(R Z5152 u78 78),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2224 43),Z6384,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7455 u30 30) u94 94),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R (R Z7777 u30 30) u94 94),(R u1 Z100 1)⟩,⟨Z809,Z4562,Z809,Z809⟩,⟨Z1782,Z5391,Z1782,Z1782⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6784 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨Z1007,Z4861,Z1007,Z1007⟩,⟨Z1964,Z5708,Z1964,Z1964⟩,⟨(R u113 Z2616 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨(R Z1276 u27 27),Z5022,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u56 Z2068 56),Z6140,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2847 56),(R Z7327 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z579,(R (R Z4266 u27 27) u91 91),Z579,Z579⟩,⟨(R Z1490 u30 30),(R (R Z5196 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6482 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3151 109),Z7526,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z7834,Z158⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4739 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R (R Z5587 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u49 Z2499 49),Z6843,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z289,Z3682,Z289,Z289⟩,⟨(R Z1038 u88 88),(R Z4911 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1986,Z5761,Z1986,Z1986⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7109 u30 30) u88 88) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,⟨Z1316,(R Z5068 u78 78),Z1316,Z1316⟩,⟨(R Z2101 u120 120),(R Z6240 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u113 Z2930 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z605,(R Z4343 u22 22),Z605,Z605⟩,⟨Z1588,Z5240,Z1588,Z1588⟩,⟨(R u107 Z2275 107),(R (R Z6578 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3242 128),(R Z7646 u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42192 ok42192)
