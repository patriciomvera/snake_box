import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s27396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 8855446048566051340318) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 9298086864632337252424) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074417)) (node (node (lf 5033517067) (lf 14228676692) (lf 5033517067) (lf 5033517067)) (node (lf 11511308765289750265880) (lf 9150422824656682041388) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288969) (lf 116012436029500) (lf 6510288969) (lf 6510288969)) (lf 16712114409)) (node (node (lf 101715094462601) (lf 7084261376612771282968) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526449) (lf 1135043453861691438) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 96768432095252) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 31338833174537) (lf 6715371534432717832222) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 9150503894947532996662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 114361021104188) (lf 7449976939) (lf 7449976939)) (lf 3178821))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 11289920815357227327522) (lf 112161460944936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353737) (lf 9298276018015710412876) (lf 132506252353737) (lf 132506252353737)) (lf 16577880243)) (node (node (lf 2080497671) (lf 1008906383028650038) (lf 2080497671) (lf 2080497671)) (node (lf 94905178124558541550600218) (lf 14227767342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 792727002032717832) (lf 761931) (lf 761931)) (lf 2056435)) (node (node (lf 12819095703) (lf 900803493190025240) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 123157785346106) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1071953479344177188) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 97318121808009) (lf 9297933719155262193694) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1071971072335528016) (lf 1941613) (lf 1941613)) (lf 3408207))) (node (node (node (lf 2617319431) (lf 878301993499017246) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855654) (lf 9150503887250951602216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 116010289004552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205973)) (node (node (lf 18254266376) (lf 1080971125838446656) (lf 18254266376) (lf 18254266376)) (node (lf 1564735) (lf 954865381221548078) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 7231979435594699227144) (lf 8389402717) (lf 8389402717)) (lf 2056439)) (node (node (lf 1400995) (lf 136349643374616) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 136352864600136) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 7674674288259443916838) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 90068884532267570048622626) (lf 123155906297886) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1062963875027697860) (lf 9150539925943575281722) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104127590605) (lf 936856480001851452) (lf 139104127590605) (lf 139104127590605)) (lf 3408225))) (node (node (node (lf 1677795333) (lf 548910) (lf 1677795333) (lf 1677795333)) (node (lf 9076653869361651925142) (lf 109962706092076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 950367284923760682) (lf 1777875) (lf 1777875)) (lf 2023667)) (node (node (lf 10268893319) (lf 1080980471888609364) (lf 10268893319) (lf 10268893319)) (node (lf 105015911309471) (lf 927853678659469358) (lf 105015911309471) (lf 105015911309471)) (node (lf 876645) (lf 96766553194510) (lf 876645) (lf 876645)) (lf 1974465)) (node (node (lf 56628540203047) (lf 8855355973274968883224) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527527676485861384) (lf 131956428636256) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 1062942977796046890) (lf 132506789404873) (lf 132506789404873)) (lf 3359031)) (node (node (lf 1351139264859291684) (lf 9150449838557864919070) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 936862535504150670) (lf 8265069192104676802624) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 8707800055974254477374) (lf 16175194319) (lf 16175194319)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 9298275992726942973982) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223433) (lf 9150593976835685220424) (lf 6510223433) (lf 6510223433)) (lf 16175177961)) (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297241) (lf 8855355984270085161004) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 1062965523287736382) (lf 5973286937) (lf 5973286937)) (lf 16712016057)) (node (node (lf 119309428007049) (lf 9297870665461944008728) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 112162400469046) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 129749620326420) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 57727112224777) (lf 7600815249972386922526) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 9150512902146787754038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 134152230699068) (lf 7181262891) (lf 7181262891)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 133603213598867) (lf 136350717116456) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080987069898670280) (lf 8855446074954330406990) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 68727597867123)) (node (node (lf 43433863667727) (lf 900822190994817082) (lf 43433863667727) (lf 43433863667727)) (node (lf 104466155454634) (lf 16912449582) (lf 104466155454634) (lf 104466155454634)) (node (lf 680011) (lf 96766150541320) (lf 680011) (lf 680011)) (lf 16846250171)) (node (node (lf 1581215) (lf 1080947480969199640) (lf 1581215) (lf 1581215)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 7674701308757696561188) (lf 15369543845) (lf 15369543845)) (lf 3408159)) (node (node (lf 128104447385737) (lf 864777994169073694) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094493458500) (lf 9150485882748046737466) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129722662989) (lf 1071986465498316908) (lf 62129722662989) (lf 62129722662989)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 1116999920575774750) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957927) (lf 8855446054063609479208) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154915848402) (lf 14161412116) (lf 134154915848402) (lf 134154915848402)) (lf 1135043461982863572)) (node (node (lf 115460667523219) (lf 918844288233209928) (lf 115460667523219) (lf 115460667523219)) (node (lf 35738356211759) (lf 918839882200645678) (lf 35738356211759) (lf 35738356211759)) (node (lf 794719) (lf 9003056017858387312648) (lf 794719) (lf 794719)) (lf 2023615)) (node (node (lf 88255274378863047984037892) (lf 7379535382582227583000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 123158993305676) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 828759099868381226) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 129205167038635) (lf 6863008537417445982238) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 9298167921729048674362) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 1044949469739221052) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 138551552344110) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515577) (lf 123156845821996) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 1071972721200316458) (lf 1728711) (lf 1728711)) (lf 16577781943)) (node (node (lf 10671546503) (lf 1080987068958376032) (lf 10671546503) (lf 10671546503)) (node (lf 864796144299327646) (lf 1135019264605519918) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892581) (lf 1098975075632054286) (lf 1892581) (lf 1892581)) (lf 16980517089)) (node (node (lf 88859811120682653817520134) (lf 8855364980474223640600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 138554572243056) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 8781587021274110623786) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 11611234469) (lf 9150485867354883948574) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8707800059272789360708) (lf 1974385) (lf 1974385)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 864783491727212584) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573325) (lf 9298276015816687157320) (lf 123709085573325) (lf 123709085573325)) (lf 16175177905)) (node (node (lf 1679499) (lf 16644595832) (lf 1679499) (lf 1679499)) (node (lf 9150449853405433495704) (lf 8855392013067104190508) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 16711885013) (lf 1099008065611399276) (lf 16711885013) (lf 16711885013)) (lf 8389615731)) (node (node (lf 3959676955) (lf 9297915701458217795608) (lf 3959676955) (lf 3959676955)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 792727003911766052) (lf 7852564549) (lf 7852564549)) (lf 3457297)) (node (node (lf 92919941079177) (lf 94568603549726) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181295691) (lf 9150593966940080570422) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 1071961176730878014) (lf 15906726091) (lf 15906726091)) (lf 3342663))) (node (node (node (lf 1122437) (lf 1080971123154092056) (lf 1122437) (lf 1122437)) (node (lf 1089973376418857106) (lf 8264979106917989695528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 9298276019115222040654) (lf 1745107) (lf 1745107)) (lf 68727597867093)) (node (node (lf 927828394254614662) (lf 1008913531397734458) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1126004372998078634) (lf 954863182198259758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007643) (lf 1062946278210371592) (lf 1007643) (lf 1007643)) (lf 14020088513050675347516)) (node (node (lf 1843393) (lf 102264782405656) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 123158187999296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 801737501835673638) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 128105521160329) (lf 1134993975837835294) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432139) (lf 8855355991966666555450) (lf 14027432139) (lf 14027432139)) (node (lf 68726792233005) (lf 936849882932019256) (lf 68726792233005) (lf 68726792233005)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 107213926809644) (lf 10134610055) (lf 10134610055)) (node (lf 105015777091735) (lf 837764092583591980) (lf 105015777091735) (lf 105015777091735)) (node (lf 974937) (lf 950373881590972452) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 1243039678052057092) (lf 1117002671837872200) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638576148511) (lf 1080969471201902638) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 6272640660667535507470) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072825)) (node (node (lf 125905692565637) (lf 7527136356769936703512) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 123159127523406) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 936845490925469738) (lf 66528037642313) (lf 66528037642313)) (lf 3391789)) (node (node (lf 1053936882281627786) (lf 7084387480700872769566) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858300559) (lf 9150485886046581620800) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1062977062656868412) (lf 1957999) (lf 1957999)) (lf 3260771))) (node (node (node (lf 110511187370117) (lf 12483584058) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339772715033) (lf 6863008545114027376684) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 116011631509572) (lf 1630359) (lf 1630359)) (lf 13872496543863466164280)) (node (node (lf 31337759285257) (lf 1135030264486920288) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047702584) (lf 1135020364117164078) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 7674701296663068655630) (lf 1876131) (lf 1876131)) (lf 3162371)) (node (node (lf 1035927981128999074) (lf 8855446045267516456984) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455598217) (lf 7822284278442500816950) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 855785096081817656) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 15906250925) (lf 8265060166213724373022) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412361) (lf 9150593972437638709312) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 9003074085033454960744) (lf 62129722695761) (lf 62129722695761)) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 878288798956634136) (lf 1597575) (lf 1597575)) (node (lf 131954281685160) (lf 1134999473395974184) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353743) (lf 8855446073854818779212) (lf 132506252353743) (lf 132506252353743)) (lf 7852679219)) (node (node (lf 112161729888388) (lf 918834390481076278) (lf 112161729888388) (lf 112161729888388)) (node (lf 34638710399019) (lf 12885426222) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 738665109706276872) (lf 15101272217) (lf 15101272217)) (lf 2072827)) (node (node (lf 10551960982613777399830) (lf 9150359763266782461976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 109963645616186) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 855780697230000164) (lf 16443580645) (lf 16443580645)) (lf 3195157)) (node (node (lf 128104984289447) (lf 7527046288075924013086) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772278987) (lf 7379562422871689527354) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1062957276011003972) (lf 16040943787) (lf 16040943787)) (lf 3342667))) (node (node (node (lf 1613957) (lf 107212987285534) (lf 1613957) (lf 1613957)) (node (lf 31339772796967) (lf 8265042157312772997160) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (lf 13724936103172250566740)) (node (node (lf 5435940873) (lf 918841539252813888) (lf 5435940873) (lf 5435940873)) (node (lf 68723839311917) (lf 864793387331960878) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 882780298319200264) (lf 2056395) (lf 2056395)) (lf 16980599029)) (node (node (lf 352291) (lf 113259898847256) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 112163608428616) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1044931881714122790) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 8560118009301034123400) (lf 109961766567966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323589) (lf 9150512904345811009594) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091627) (lf 8707800052675719594040) (lf 139104396091627) (lf 139104396091627)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 837764093187670060) (lf 13356032135) (lf 13356032135)) (node (lf 105015642841239) (lf 1080958476085477420) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 950357389318963242) (lf 974919) (lf 974919)) (lf 16712130803)) (node (node (lf 3691192343) (lf 1080976073842098252) (lf 3691192343) (lf 3691192343)) (node (lf 106115691405495) (lf 1008916274136809518) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 792727002435371022) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2040049)) (node (node (lf 1026913085091496068) (lf 7527172385566955733016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 1098975077511102506) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162419)) (node (node (lf 33538124898341) (lf 7527136360068471586846) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717255) (lf 8855355995265201438784) (lf 131405532717255) (lf 131405532717255)) (node (lf 110620845065368920025317422) (lf 1099008059235991612) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309929))) (node (node (node (lf 900812293645844612) (lf 13422362659) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 66524816023593) (lf 9150404810258172526636) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 130856045117550) (lf 6510288981) (lf 6510288981)) (lf 136905775554793)) (node (node (lf 10330573028832560988168) (lf 6346391613663047041048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691389105) (lf 1080987063388209198) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 8781587005880947834894) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 1384489) (lf 9298239960631389061144) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 9298023804341949300790) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 1071957878195994680) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473729)) (node (node (lf 25841409253391) (lf 7822347315643144585246) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 8265060189303468556360) (lf 7583965263) (lf 7583965263)) (lf 1657386792527921232) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 61027123585039) (lf 9150593953745941037086) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510223437) (lf 8265096218100487585864) (lf 6510223437) (lf 6510223437)) (lf 16175194321)) (node (node (lf 1171595) (lf 15033720928) (lf 1171595) (lf 1171595)) (node (lf 106115288719513) (lf 9297996777246626889772) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 127557509644348) (lf 8120967257) (lf 8120967257)) (lf 16712114393)) (node (node (lf 12416393353) (lf 7379409281792660979736) (lf 12416393353) (lf 12416393353)) (node (lf 12953526449) (lf 102266795671606) (lf 12953526449) (lf 12953526449)) (node (lf 8929278100447367282850) (lf 11811651604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 57727112241161) (lf 6862945487022662680606) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 9298077847537477845046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 127555160834108) (lf 7315742795) (lf 7315742795)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 878301993096364056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920815357025861650) (lf 116559507521576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322191048) (lf 8855392031758801862734) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846315699)) (node (node (lf 3154370575) (lf 1008906378532118582) (lf 3154370575) (lf 3154370575)) (node (lf 105015911276715) (lf 15033172014) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007709) (lf 765686707470549000) (lf 1007709) (lf 1007709)) (lf 2056427)) (node (node (lf 12819095695) (lf 918817891967942680) (lf 12819095695) (lf 12819095695)) (node (lf 125907840344261) (lf 131953878499386) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 828752495416639524) (lf 15906676901) (lf 15906676901)) (lf 3490073)) (node (node (lf 128104984289445) (lf 10603577374) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710789) (lf 9298023806540972556346) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 1098992670099800144) (lf 68727060930667) (lf 68727060930667)) (lf 3440975))) (node (node (node (lf 4764803079) (lf 954870333990141982) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 8265069178910537269288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 950352989393338382) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461525)) (node (node (lf 1204243) (lf 1116998271643877440) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 1008908577555300398) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 7674701293364533772296) (lf 6241820749) (lf 6241820749)) (lf 2056431)) (node (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 138551887888456) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 936839987327369254) (lf 16577781927) (lf 16577781927)) (lf 3227943)) (node (node (lf 90068884478223274941366282) (lf 131951999451166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9298113878533520130106) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1044942872669356092) (lf 139104127590573) (lf 139104127590573)) (lf 3440993))) (node (node (node (lf 2751668233) (lf 107214597963822) (lf 2751668233) (lf 2751668233)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 950373881993625642) (lf 1777863) (lf 1777863)) (lf 16577880247)) (node (node (lf 12282175639) (lf 1117009268907638868) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 1008918473160097838) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 855780695753605134) (lf 876647) (lf 876647)) (lf 1843393)) (node (node (lf 88858040197222780681601030) (lf 9150503878454858579992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 136354475212896) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 7674728333653995716650) (lf 136904835915977) (lf 136904835915977)) (lf 3424567)) (node (node (lf 97318390292645) (lf 9298023791147809767454) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656526) (lf 8855365002464456196160) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040943823) (lf 8781587032269226901566) (lf 16040943823) (lf 16040943823)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 94569274638376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965257) (lf 9298167929425630068808) (lf 7583965257) (lf 7583965257)) (lf 132507057856721)) (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (node (lf 136901614182553) (lf 9150503889449974857772) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901657) (lf 1062965523690389572) (lf 8120901657) (lf 8120901657)) (lf 16711884985)) (node (node (lf 972878684850667656) (lf 92369177608216) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 113261912113206) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1062963868517138452) (lf 7047258149) (lf 7047258149)) (lf 3375377)) (node (node (lf 57728185999369) (lf 8264898036627138740254) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 9298086854736732602422) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 936853187909517374) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 918841536568459288) (lf 2483200005) (lf 2483200005)) (node (lf 837769598262853778) (lf 138549740404776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898653896) (lf 9298167932724164952142) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 66528306159701)) (node (node (lf 113810124955787) (lf 900827140340645946) (lf 113810124955787) (lf 113810124955787)) (node (lf 137451705688242) (lf 837769590141796398) (lf 137451705688242) (lf 137451705688242)) (node (lf 679963) (lf 882802293115224072) (lf 679963) (lf 679963)) (lf 2072701)) (node (node (lf 1843359) (lf 1116976278525034520) (lf 1843359) (lf 1843359)) (node (lf 125908377247941) (lf 112163071557696) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8707800041680603316260) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 101716705222793) (lf 918821190502826014) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249124497688531386436) (lf 9298059835337991585850) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68727060930637) (lf 1099008063262589036) (lf 68727060930637) (lf 68727060930637)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 1134996726899245086) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957911) (lf 9150593959243499175976) (lf 101717107957911) (lf 101717107957911)) (node (lf 134154714497220) (lf 129756532932628) (lf 134154714497220) (lf 134154714497220)) (lf 1117027414004498644)) (node (node (lf 46730922074131) (lf 954873085252239432) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356211743) (lf 927847081589604398) (lf 35738356211743) (lf 35738356211743)) (node (lf 778319) (lf 6125057700878335901710) (lf 778319) (lf 778319)) (lf 1958079)) (node (node (lf 10773348921001831055364) (lf 7527109335172172431384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777927) (lf 131955086458956) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 96768432242730) (lf 66528037642343) (lf 66528037642343)) (lf 3195179)) (node (node (lf 129204227498123) (lf 7084369466302363254814) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929465358) (lf 9298276008120105762874) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 1062963868517138492) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737953558569) (lf 131952938975276) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023635) (lf 1098994318964588586) (lf 2023635) (lf 2023635)) (lf 2039929)) (node (node (lf 12282224791) (lf 1117015863829921888) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1008919572671741998) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 7674674275065304383502) (lf 1925349) (lf 1925349)) (lf 16980517057)) (node (node (lf 100616656707719) (lf 9150512885654113337368) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 138555109113976) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 97868346523698) (lf 136904835899561) (lf 136904835899561)) (lf 3244349)) (node (node (lf 15906218155) (lf 9298059819944828796958) (lf 15906218155) (lf 15906218155)) (node (lf 53331750412365) (lf 9150539929242110165056) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 8707908152260916215888) (lf 62129856946281) (lf 62129856946281)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 105564995944616) (lf 954855485616799784) (lf 105564995944616) (lf 105564995944616)) (node (lf 132505178595533) (lf 8265069198701746569292) (lf 132505178595533) (lf 132505178595533)) (lf 16175145137)) (node (node (lf 1417349) (lf 16912769148) (lf 1417349) (lf 1417349)) (node (lf 1116998273120665752) (lf 9298113870836938735660) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 14564368537) (lf 7674485120582419595272) (lf 14564368537) (lf 14564368537)) (lf 8389615723)) (node (node (lf 3959644179) (lf 94568200896536) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 765702100633337892) (lf 7852564517) (lf 7852564517)) (lf 3490065)) (node (node (lf 128104447402149) (lf 6715389548831227346974) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 9298167919530025418806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 1098982774495150142) (lf 15906726059) (lf 15906726059)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 1116999920173121560) (lf 11074084997) (lf 11074084997)) (node (lf 8929061901273685835922) (lf 7822284270745919422504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (lf 66528306045013)) (node (node (lf 113259295359110) (lf 1080971125435793466) (lf 113259295359110) (lf 113259295359110)) (node (lf 35738222026797) (lf 1008906378532012078) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 828737102253850632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675216444)) (node (node (lf 123158188507288) (lf 105563317338136) (lf 123158188507288) (lf 123158188507288)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 96768163807270) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 8560118009301034123428) (lf 100066161770526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886871749) (lf 9150503897146556252218) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630956) (lf 1062950674377441336) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 878301994438541356) (lf 11208351879) (lf 11208351879)) (node (lf 135802505339063) (lf 900814488306303020) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 950352991003951142) (lf 729111) (lf 729111)) (lf 8121147507)) (node (node (lf 1243039678253408260) (lf 1135017068199903304) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638576082975) (lf 1116998268757737518) (lf 34638576082975) (lf 34638576082975)) (node (lf 12986944728738600517712) (lf 792724803412082702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072817)) (node (node (lf 774711505958748292) (lf 7600923333064909127704) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874309) (lf 131955220676686) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 1044931881982558250) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 8633913990596238000266) (lf 8264979101420431556638) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967751) (lf 9298059838636526469184) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856929871) (lf 1071984262045827132) (lf 62129856929871) (lf 62129856929871)) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 13087752250) (lf 110512261243017) (lf 110512261243017)) (node (lf 66524279136297) (lf 7527091331768779194412) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 116012436815952) (lf 2023575) (lf 2023575)) (lf 13872496543863466033208)) (node (node (lf 10330428896601853558792) (lf 1117024662070427760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028284) (lf 1008922871206674478) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 7674728318260832927758) (lf 1925351) (lf 1925351)) (lf 3227907)) (node (node (lf 1035920284480454790) (lf 9150593950447406153752) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119310502109321) (lf 8265006136212335362102) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 936849889374634040) (lf 136904835670185) (lf 136904835670185)) (lf 3375425)) (node (node (lf 15906218149) (lf 8855355976573503766558) (lf 15906218149) (lf 15906218149)) (node (lf 5436465225) (lf 9298167925027583557696) (lf 5436465225) (lf 5436465225)) (lf 13577312605488510992464) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 878296495538143256) (lf 1204363) (lf 1204363)) (node (lf 1080969475564863656) (lf 100066832859176) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085556937) (lf 9150593979034708475980) (lf 123709085556937) (lf 123709085556937)) (lf 16577896691)) (node (node (lf 1171471) (lf 918841538581725238) (lf 1171471) (lf 1171471)) (node (lf 67624193466427) (lf 13422362670) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885001) (lf 8707601867903835865096) (lf 16711885001) (lf 16711885001)) (lf 16980599027)) (node (node (lf 10551960982613777399822) (lf 10200924184) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 112162668904506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 936845490522816548) (lf 15638241477) (lf 15638241477)) (lf 3277077)) (node (node (lf 101716168335497) (lf 7822194193255813709854) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 7822284280641524072506) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1098986073030033476) (lf 16846250155) (lf 16846250155)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (node (lf 34638441930791) (lf 8855337967672552390696) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320661)) (node (node (lf 18253725704) (lf 927847087293972544) (lf 18253725704) (lf 18253725704)) (node (lf 1423172670715281452) (lf 900822184887795758) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16778936522) (lf 936823494652952584) (lf 16778936522) (lf 16778936522)) (lf 16980599021)) (node (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 6912860231) (lf 113263120072776) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 1062946280223637542) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 8560118009301034107016) (lf 112160789856286) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432133) (lf 9298086856935755857978) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639757) (lf 9002947957855609290808) (lf 139104127639757) (lf 139104127639757)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 1116999921515298860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 100067101294636) (lf 135801968418983) (lf 135801968418983)) (node (lf 581655) (lf 950360687853895722) (lf 581655) (lf 581655)) (lf 2040055)) (node (node (lf 3691241495) (lf 1117004870861127756) (lf 3691241495) (lf 3691241495)) (node (lf 106115691405471) (lf 1080973869248479278) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843417) (lf 8707628892800135020558) (lf 1843417) (lf 1843417)) (lf 2040033)) (node (node (lf 1026915284114751620) (lf 9150485864056349065240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 131955623329876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 828755793951522858) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195187)) (node (node (lf 59926403964965) (lf 7600923336363444011038) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 9150503900445091135552) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 7674728344649111994430) (lf 16175194347) (lf 16175194347)) (lf 3342697))) (node (node (node (lf 900812294652502150) (lf 13423370312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 66524816023577) (lf 9297978762848117375020) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 134154580000884) (lf 5973385289) (lf 5973385289)) (lf 16712130793)) (node (node (lf 10330573028832560971784) (lf 711652307095502872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575601) (lf 1117015860944044078) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 9002947934765865107470) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 31338833174565) (lf 9298275989428408090648) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 9150485880549023481910) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 1098979475960266808) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506497)) (node (node (lf 61026049810471) (lf 9298086841542593069086) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 8855355999663247949896) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107241) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 11142328850567594852390) (lf 9298167906335885885470) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965261) (lf 9298113886230101524552) (lf 7583965261) (lf 7583965261)) (lf 16175194289)) (node (node (lf 1400971) (lf 15033983072) (lf 1400971) (lf 1400971)) (node (lf 101717107875993) (lf 8265042159511796252716) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288921) (lf 129756532932668) (lf 6510288921) (lf 6510288921)) (lf 16712114361)) (node (node (lf 14563877001) (lf 7526983234382605828120) (lf 14563877001) (lf 14563877001)) (node (lf 1581241) (lf 105565330604086) (lf 1581241) (lf 1581241)) (node (lf 7315726437) (lf 114361021104148) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 31338833158153) (lf 7084306415907579953182) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262138234951729288) (lf 8265069186607118663734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 129754184122428) (lf 7315742763) (lf 7315742763)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 878304192119652376) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 123156577386536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080978823360118984) (lf 9150539936938691559502) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9224480056519836713138)) (node (node (lf 5301854223) (lf 1008913531129298998) (lf 5301854223) (lf 5301854223)) (node (lf 138001528610995) (lf 16107044910) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 7674611221371986198536) (lf 761883) (lf 761883)) (lf 2056379)) (node (node (lf 104464276177038) (lf 954846689523777560) (lf 104464276177038) (lf 104464276177038)) (node (lf 125908377215173) (lf 136351925076026) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 936838887815741476) (lf 16443547845) (lf 16443547845)) (lf 3522841)) (node (node (lf 101716168319113) (lf 819741997224280094) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 7600959380553625829434) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 1062977067220303976) (lf 62129722712141) (lf 62129722712141)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 2617368583) (lf 2617368583)) (node (lf 93696104703966975552176150) (lf 8855364989270316662824) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070630109380) (lf 950373880114577422) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9298276040563618513108)) (node (node (lf 3422724115) (lf 1116999922857476160) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244527) (lf 1116994970222805038) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389369941) (lf 8560145008904202862600) (lf 8389369941) (lf 8389369941)) (lf 2056383)) (node (node (lf 10773096719422698307588) (lf 7822239225953552613400) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512007) (lf 113263388508236) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1062940778772791334) (lf 15503777959) (lf 15503777959)) (lf 3309863)) (node (node (lf 90068884532266470469812234) (lf 136350046027806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806735) (lf 8855446063959214129210) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167116) (lf 1062957271447273532) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473761))) (node (node (node (lf 4899151881) (lf 102265520603182) (lf 4899151881) (lf 4899151881)) (node (lf 9076653869361651826838) (lf 113261241024556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 1044951123436044330) (lf 2023641) (lf 2023641)) (lf 2023655)) (node (node (lf 10671546515) (lf 1135023665269669972) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 1080976068271767598) (lf 12819325087) (lf 12819325087)) (node (lf 942183) (lf 936845489046421518) (lf 942183) (lf 942183)) (lf 16980582625)) (node (node (lf 88859811120685952419553314) (lf 9298077831044803428376) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147973) (lf 138553498501216) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 8560226092389193351210) (lf 128108608430249) (lf 128108608430249)) (lf 3277113)) (node (node (lf 11879686315) (lf 7527172388865490616350) (lf 11879686315) (lf 11879686315)) (node (lf 1071971074416623758) (lf 9150512907644345892928) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 9002947961154144174142) (lf 16040911055) (lf 16040911055)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 106114751766697) (lf 11274666024) (lf 106114751766697) (lf 106114751766697)) (node (lf 7584096337) (lf 9150666034429723279432) (lf 7584096337) (lf 7584096337)) (lf 132507057856689)) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 864792845495894168) (lf 8855364991469339918380) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272277) (lf 1062965524495695952) (lf 15101272277) (lf 15101272277)) (lf 9187586568371679461560)) (node (node (lf 2080595987) (lf 7084306412609045069848) (lf 2080595987) (lf 2080595987)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 792724804888477732) (lf 7315693637) (lf 7315693637)) (lf 3408145)) (node (node (lf 97318121824421) (lf 8855193846986918133790) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 8265096208204882935862) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1044939578966605886) (lf 16040960235) (lf 16040960235)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 954870333587488792) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376620322978) (lf 8264961092519480180776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 9150666037728258162766) (lf 696403) (lf 696403)) (lf 68727329415253)) (node (node (lf 113810124955783) (lf 918841538850160698) (lf 113810124955783) (lf 113810124955783)) (node (lf 137451705688234) (lf 864791188308672558) (lf 137451705688234) (lf 137451705688234)) (node (lf 1007691) (lf 936845488643768328) (lf 1007691) (lf 1007691)) (lf 68727329366077)) (node (node (lf 1581209) (lf 1134990677302951960) (lf 1581209) (lf 1581209)) (node (lf 8412670172896167502018) (lf 113262583201856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 792727004045983782) (lf 7449944167) (lf 7449944167)) (lf 3473695)) (node (node (lf 128105521225897) (lf 1008893184392413214) (lf 128105521225897) (lf 128105521225897)) (node (lf 12249124504285802504266) (lf 7600977394952135344186) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 7674674294856513683506) (lf 68727060930605) (lf 68727060930605)) (lf 3473749))) (node (node (node (lf 11208302727) (lf 1135014319085289502) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669491) (lf 11543101484) (lf 135802102669491) (lf 135802102669491)) (node (lf 729171) (lf 950352990869733412) (lf 729171) (lf 729171)) (lf 1135041812513980628)) (node (node (lf 46730922074117) (lf 1008916280780783688) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356146207) (lf 954868679756480558) (lf 35738356146207) (lf 35738356146207)) (node (lf 778271) (lf 7674584203072756809742) (lf 778271) (lf 778271)) (lf 16846282943)) (node (node (lf 10773348923200854310916) (lf 7600896311467144855576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 136353133035596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 855780697632653354) (lf 66528037642341) (lf 66528037642341)) (lf 3244331)) (node (node (lf 837764100167843978) (lf 8264961087021922041886) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929432590) (lf 8265042170506912530496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298226494919463764140) (lf 1071971067906097212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195235))) (node (node (node (lf 110511187370119) (lf 13087719478) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737953558553) (lf 136350985551916) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 14161412156) (lf 1728663) (lf 1728663)) (lf 66528306077753)) (node (node (lf 12282159239) (lf 1117015865977405536) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260921) (lf 1080977167783411758) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 936826793187835918) (lf 1990885) (lf 1990885)) (lf 16712081633)) (node (node (lf 127005875314855) (lf 8265096191712208519192) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013061) (lf 7084387493895012302902) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 1062947380406353970) (lf 128108474212521) (lf 128108474212521)) (lf 3277117)) (node (node (lf 11879686309) (lf 7600977379558972555294) (lf 11879686309) (lf 11879686309)) (node (lf 62127843434573) (lf 9298113881832055013440) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 8781713142954398154832) (lf 62129856946257) (lf 62129856946257)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 1080969475564863656) (lf 1008898681950552104) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573321) (lf 8855365009061525962828) (lf 123709085573321) (lf 123709085573321)) (lf 132506789224625)) (node (node (lf 1679493) (lf 16913031292) (lf 1679493) (lf 1679493)) (node (lf 1531963) (lf 12214255662) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 792723703497785352) (lf 15101272265) (lf 15101272265)) (lf 8389615675)) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 828759099465728036) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 101716705222823) (lf 6862963501421172195358) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893214411) (lf 9298239977124063477814) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 936856486444400708) (lf 16846282987) (lf 16846282987)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 1135014318682636312) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 8265006128515753967656) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 9298167936022699835476) (lf 1990867) (lf 1990867)) (lf 13724918087124272316500)) (node (node (lf 113260302033034) (lf 1116999922454822970) (lf 113260302033034) (lf 113260302033034)) (node (lf 68723839311931) (lf 1080963973643681838) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728715) (lf 8560117987306438590472) (lf 1728715) (lf 1728715)) (lf 14020088513050138345532)) (node (node (lf 303139) (lf 109961363914776) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 136352327729216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 855780697364217894) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 8560081976655523119240) (lf 102265185058846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980293) (lf 9298077849736501100602) (lf 13758980293) (lf 13758980293)) (node (lf 110016382146554406048989228) (lf 7674701319752812838968) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 837764092583575587) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 927836086473179180) (lf 101717107859607) (lf 101717107859607)) (node (lf 974931) (lf 116010289250342) (lf 974931) (lf 974931)) (lf 8121147495)) (node (node (lf 1237015) (lf 1135017070347386952) (lf 1237015) (lf 1237015)) (node (lf 34638307647519) (lf 1135012667535654958) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457348696) (lf 747675607495917582) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072801)) (node (node (lf 1026915284316102818) (lf 8265006119719660945432) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535120437257) (lf 136353267253326) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 1062946280492073002) (lf 62129453998121) (lf 62129453998121)) (lf 3506479)) (node (node (lf 1053944578863022218) (lf 9297996769550045495326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858267791) (lf 7600977398250670227520) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929839) (lf 1099005860212703292) (lf 62129856929839) (lf 62129856929839)) (lf 3342691))) (node (node (node (lf 756688309476966532) (lf 12886237248) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 66524279136281) (lf 7600878308063751618604) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108004269683425430) (lf 127557510234216) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 13872496543862660726840)) (node (node (lf 10330573011789929414664) (lf 1135039060579942512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028280) (lf 1080980466318344238) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 8560226076996030562318) (lf 1990887) (lf 1990887)) (lf 3252619)) (node (node (lf 8486322021408760414342) (lf 9298167903037351002136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 8855301946572114755638) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1044936280431722552) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193)) (node (node (lf 1062946280693907620) (lf 9150503881753393463326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 9298239982621621616704) (lf 62128917192783) (lf 62128917192783)) (lf 1657386792662171728) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 107212584632344) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 9298167931624653324364) (lf 132505178579145) (lf 132505178579145)) (lf 16846332147)) (node (node (lf 2080497675) (lf 954870335600754742) (lf 2080497675) (lf 2080497675)) (node (lf 33539064487979) (lf 13690830894) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 792724803009429512) (lf 14564270233) (lf 14564270233)) (lf 16980599019)) (node (node (lf 10551960982613777367054) (lf 837753097467314200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 113262180548666) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1044931881579905060) (lf 15638241445) (lf 15638241445)) (lf 3293461)) (node (node (lf 128104447402121) (lf 8855211861385427648542) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 8265006138411358617658) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1044949474571255888) (lf 15772246187) (lf 15772246187)) (lf 3539277))) (node (node (node (lf 1105927) (lf 13087522846) (lf 1105927) (lf 1105927)) (node (lf 34638307680295) (lf 8265060171711282511912) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 9298276029010826690656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213)) (node (node (lf 18254266382) (lf 954870336271843392) (lf 18254266382) (lf 18254266382)) (node (lf 11658900736126696767532) (lf 918836583665713198) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6510321749) (lf 1044909887320457224) (lf 6510321749) (lf 6510321749)) (lf 16980549869)) (node (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 5302181895) (lf 123158724870216) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 1071953479478394918) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 1400875) (lf 113260301500446) (lf 1400875) (lf 1400875)) (node (lf 15906513101) (lf 8265096210403906191418) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639725) (lf 936853181466918972) (lf 139104127639725) (lf 139104127639725)) (lf 3318163))) (node (node (node (lf 1122313) (lf 376867) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 102266124582956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 116009885728810) (lf 974871) (lf 974871)) (lf 16712130791)) (node (node (lf 10268893331) (lf 1135019269370642508) (lf 10268893331) (lf 10268893331)) (node (lf 12953575611) (lf 1117002666804314158) (lf 12953575611) (lf 12953575611)) (node (lf 1843409) (lf 801737500225060878) (lf 1843409) (lf 1843409)) (lf 2040001)) (node (node (lf 1368103) (lf 9298059816646293913624) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 136353669906516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 7674674290458467172394) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277107)) (node (node (lf 59927477723179) (lf 7822284265248361283614) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 9298077853035035983936) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 8560172060188781084734) (lf 16175194343) (lf 16175194343)) (lf 3359083))) (node (node (node (lf 900812294652502148) (lf 13691805772) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 66524279021593) (lf 7527109346167288709164) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 116010825252920) (lf 8120901717) (lf 8120901717)) (lf 16712130745)) (node (node (lf 10268893321) (lf 86871619387416) (lf 10268893321) (lf 10268893321)) (node (lf 12953575601) (lf 1135030259721961518) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 9003056021156922195982) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 22542605918217) (lf 756691601904173086) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 9298059833138968330294) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052578913616040) (lf 104465416306748) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522881)) (node (node (lf 61026049810447) (lf 8265096195010743402526) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418185) (lf 9150503904843137646664) (lf 62127843418185) (lf 62127843418185)) (lf 16175194349) (lf 3424633))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842320922066958) (lf 9298239963929923944478) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192777) (lf 8855446071655795523656) (lf 62128917192777) (lf 62128917192777)) (lf 132507191877809)) (node (node (lf 1663115) (lf 16107044899) (lf 1663115) (lf 1663115)) (node (lf 136901614297257) (lf 9298059827641410191404) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120901705) (lf 950373883335802942) (lf 8120901705) (lf 8120901705)) (lf 136905641238713)) (node (node (lf 14564139161) (lf 8264852997332330070040) (lf 14564139161) (lf 14564139161)) (node (lf 1581233) (lf 109963377180726) (lf 1581233) (lf 1581233)) (node (lf 7852597349) (lf 129754184122388) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 57728185999397) (lf 7527028273677414498334) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769480) (lf 8855364996966898057270) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 130853695766588) (lf 7449960491) (lf 7449960491)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 878307490654584856) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 131952670539816) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898670284) (lf 9298113889528636407886) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2007157)) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 138001528610987) (lf 16643981358) (lf 138001528610987) (lf 138001528610987)) (node (lf 778315) (lf 828759097586679816) (lf 778315) (lf 778315)) (lf 16846315707)) (node (node (lf 1302681) (lf 1008889885857529880) (lf 1302681) (lf 1302681)) (node (lf 117111478853765) (lf 138550948364346) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1062939679261163556) (lf 16443547813) (lf 16443547813)) (lf 3359007)) (node (node (lf 128105521160357) (lf 837756396002197534) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 8265042167208377647162) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930661) (lf 1071984266475061352) (lf 68727060930661) (lf 68727060930661)) (lf 3490127))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407757334) (lf 8265096200508301541416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118761551708356) (lf 116009885581332) (lf 118761551708356) (lf 118761551708356)) (lf 1135043461982863588)) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 1135009369000722478) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369933) (lf 7674728314962298044424) (lf 8389369933) (lf 8389369933)) (lf 2023663)) (node (node (lf 10773348923201055662114) (lf 9297978751853001097240) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503843527) (lf 116561923440716) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 8707800042780114944038) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247)) (node (node (lf 102815948431499) (lf 138549069316126) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 9150593969139103825978) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 1098986069003108412) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490145))) (node (node (node (lf 4899282953) (lf 136352529055790) (lf 4899282953) (lf 4899282953)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 1062965521945559082) (lf 1777815) (lf 1777815)) (lf 2023607)) (node (node (lf 12282159251) (lf 1135023667417153620) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 1117004865827602478) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1062946278613024782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 16980582593)) (node (node (lf 88859811084653856798556166) (lf 8265069170114444247064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 136355548954736) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 8707800044979138199594) (lf 132506789388489) (lf 132506789388489)) (lf 3359035)) (node (node (lf 130304007577771) (lf 8265042151815214858270) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071970524325265550) (lf 9298086860234290741312) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1080995317913796814) (lf 8560226106682844512324) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 132503030833321) (lf 837761893560336424) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858317001) (lf 9298239987019668127816) (lf 114912858317001) (lf 114912858317001)) (lf 16175177937)) (node (node (lf 1417355) (lf 16644333688) (lf 1417355) (lf 1417355)) (node (lf 1116998273120780440) (lf 8265096202707324796972) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564368585) (lf 1098994321514725456) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 2080595979) (lf 7822176175558769311768) (lf 2080595979) (lf 2080595979)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 747687702123823140) (lf 7315693605) (lf 7315693605)) (lf 3440913)) (node (node (lf 101716168335525) (lf 9297915704756752678942) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181279307) (lf 8855392018564662329398) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 1062953977476120638) (lf 16846266603) (lf 16846266603)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 1089971177395601554) (lf 7084387486198430908456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 679955) (lf 9298239990318203011150) (lf 679955) (lf 679955)) (lf 68727597867109)) (node (node (lf 86871016292486) (lf 954870335869190202) (lf 86871016292486) (lf 86871016292486)) (node (lf 137451504287914) (lf 900819985864507438) (lf 137451504287914) (lf 137451504287914)) (node (lf 614427) (lf 1044931879700856840) (lf 614427) (lf 614427)) (lf 14020088513050675347548)) (node (node (lf 1843353) (lf 100065759117336) (lf 1843353) (lf 1843353)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 765703200144965670) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 128104984289417) (lf 1116979577059917854) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285802504260) (lf 8265060181606887161914) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722466349) (lf 855785088431390776) (lf 62129722466349) (lf 62129722466349)) (lf 3490133))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (node (lf 105015777091751) (lf 819749693805674540) (lf 105015777091751) (lf 105015777091751)) (node (lf 729159) (lf 116010289233956) (lf 729159) (lf 729159)) (lf 1135043461982748884)) (node (node (lf 1243006692703223812) (lf 1080973874818842696) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638576148527) (lf 1008911876090232878) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 8707601871202370748430) (lf 1843297) (lf 1843297)) (lf 137455464202430)) (node (node (lf 125905692598437) (lf 9150422813661565763608) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 882802295396925482) (lf 62129454227529) (lf 62129454227529)) (lf 3326251)) (node (node (lf 1053944578930204834) (lf 9297978755151535980574) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405666967755) (lf 8855337980866691924032) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007367613317292) (lf 1098992666072973372) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3228003))) (node (node (node (lf 110512261111943) (lf 12482723875) (lf 110512261111943) (lf 110512261111943)) (node (lf 66524816023607) (lf 138550008840236) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 116011228856382) (lf 2023623) (lf 2023623)) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 1135030262339436640) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 1117005965339246638) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1062927584633257998) (lf 1876163) (lf 1876163)) (lf 1135043461647171776)) (node (node (lf 819747502366670982) (lf 9150539907251877609496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035269) (lf 7527136373262611120182) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 101166881407032) (lf 136905372803273) (lf 136905372803273)) (lf 3244351)) (node (node (lf 130304007577765) (lf 7822338308443889827870) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 8855446067257749012544) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913489) (lf 9003074071839315427408) (lf 62129856913489) (lf 62129856913489)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 131954281685164) (lf 1116985074618056744) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178595529) (lf 9150539935839179931724) (lf 132505178595529) (lf 132505178595529)) (lf 16174948529)) (node (node (lf 1679533) (lf 900827140072210486) (lf 1679533) (lf 1679533)) (node (lf 34638710399027) (lf 12482723886) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711950553) (lf 6789140484234552836104) (lf 16711950553) (lf 16711950553)) (lf 8255266875)) (node (node (lf 10551960965571011592206) (lf 8264916047727113371672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 105565599039546) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 96768029589540) (lf 15906709733) (lf 15906709733)) (lf 3178773)) (node (node (lf 97318121824393) (lf 7379472335485979164702) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 9298276005921082507318) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1044942877501489220) (lf 16040943819) (lf 16040943819)) (lf 3490121))) (node (node (node (lf 1351813) (lf 878296495940796446) (lf 1351813) (lf 1351813)) (node (lf 34638441930803) (lf 9298023796645367906344) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 9298239993616737894484) (lf 1728659) (lf 1728659)) (lf 13724936101522781798484)) (node (node (lf 113260302033030) (lf 900827140743299136) (lf 113260302033030) (lf 113260302033030)) (node (lf 68723570860077) (lf 1135007169977434158) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056403) (lf 855758700152324104) (lf 2056403) (lf 2056403)) (lf 14020088509751603462204)) (node (node (lf 319523) (lf 112160387203096) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 936845490657034278) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 8560118005452542083208) (lf 105563719991326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906480331) (lf 7822347331036307374138) (lf 15906480331) (lf 15906480331)) (node (lf 110016824868412175078228012) (lf 9002866893062316474424) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 837764099630121004) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 954857684640055340) (lf 135802102669479) (lf 135802102669479)) (node (lf 679959) (lf 116010289283114) (lf 679959) (lf 679959)) (lf 8121147447)) (node (node (lf 2080579607) (lf 1008918479804039244) (lf 2080579607) (lf 2080579607)) (node (lf 11732417495893935570990) (lf 918844280247222318) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1585320401457348688) (lf 7674593210272011567118) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2072769)) (node (node (lf 8412490009117514285188) (lf 9298023787849274884120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 138552290541646) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1071953479746830378) (lf 66527500509225) (lf 66527500509225)) (lf 3522863)) (node (node (lf 1417261) (lf 7379562407478526738462) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 8265060184905422045248) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 1071986461069115452) (lf 62129856700463) (lf 62129856700463)) (lf 3211625))) (node (node (node (lf 900803497552822404) (lf 13087801408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737953443865) (lf 8855256905078282829868) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 129756533489772) (lf 1777753) (lf 1777753)) (lf 13872496542763149099064)) (node (node (lf 10330573028832560988180) (lf 1135043458626453624) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223011896) (lf 1135023662652096558) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 8707800029585975410702) (lf 1892547) (lf 1892547)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 9150666008041444212760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 9150449851752004452406) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 1062950678941237304) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440961)) (node (node (lf 34637770743847) (lf 9298077834343338311710) (lf 34637770743847) (lf 34637770743847)) (node (lf 6510223439) (lf 9298276011418640646208) (lf 6510223439) (lf 6510223439)) (lf 1657386792662138960) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 11289668611578869858322) (lf 105564391079976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353741) (lf 9298239989218691383372) (lf 132506252353741) (lf 132506252353741)) (lf 16443662515)) (node (node (lf 3154239499) (lf 1008906378532012067) (lf 3154239499) (lf 3154239499)) (node (lf 34638576115755) (lf 13825065006) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 747672308961034248) (lf 16711884953) (lf 16711884953)) (lf 16980598971)) (node (node (lf 10671546511) (lf 864774695634190360) (lf 10671546511) (lf 10671546511)) (node (lf 97926681115943859833552900) (lf 116560715481146) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1062946280089419812) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 101716705222821) (lf 9150359766565317345310) (lf 101716705222821) (lf 101716705222821)) (node (lf 8634004080183119200394) (lf 8855301948771138011194) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1062963873080770640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 819744752982736926) (lf 1006706695) (lf 1006706695)) (node (lf 93694038668630720082395158) (lf 8855355982071061905448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 950352988990685192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028053)) (node (node (lf 149538950201352) (lf 1008913531800387648) (lf 149538950201352) (lf 149538950201352)) (node (lf 1423205656064114732) (lf 927843783054671918) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510321741) (lf 1062924286098374664) (lf 6510321741) (lf 6510321741)) (lf 139105000128748)) (node (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 131954818023496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 828753594928267302) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 32438747504683) (lf 116558836432926) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480325) (lf 8855392020763685584954) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823949) (lf 1062953972912341052) (lf 132507057823949) (lf 132507057823949)) (lf 3375457))) (node (node (node (lf 1677795335) (lf 1335342) (lf 1677795335) (lf 1677795335)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 950363986388828202) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130743)) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 12953575607) (lf 1135017065582231598) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 828759097989333006) (lf 843877) (lf 843877)) (lf 1974497)) (node (node (lf 30239724216359) (lf 8265060162915189489688) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 138552693194836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 936842186350624810) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326259)) (node (node (lf 59927477723173) (lf 8265006123018195828766) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071971074416656582) (lf 7822347334334842257472) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192058063) (lf 8560226103384309628990) (lf 132507192058063) (lf 132507192058063)) (lf 3309933))) (node (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 11511308769138242404392) (lf 7822257251347178405932) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385241) (lf 116011227922492) (lf 5973385241) (lf 5973385241)) (lf 136905775456441)) (node (node (lf 12416393367) (lf 6862900447727854010392) (lf 12416393367) (lf 12416393367)) (node (lf 1581247) (lf 1135039055815114798) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 96768029392916) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 8265060179407863906358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 107763951239228) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 61027123585063) (lf 9298113863140357341214) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448841) (lf 9150512912042392404040) (lf 5436448841) (lf 5436448841)) (lf 16175194345) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c08544d589921352139c2730cae19ca7a3c41107813d1626680d702313d0e34e869b0a051e4e3ff87929e833bfc079471f8e3e1ffc3bb82f09e7f3aec33a4f3d886e11d279dc2731e73195c33a443f885a10fa78ec4cd1e393cde25a84749e6b09e417a44498922112237cc0070f7a1be2768c4cd1da1173e0a085ce9e67035c07b4f0f88623c3a3d7c06301f11e7e1a08ef68e4315f4390477f8f921eba38ac77f0e291d7640b879e81f705043ae40f381f6114c0794f318ec21dca797cefd0eed112621884489ddf10c47774eb388623aca69ec7cb0efa0bda3f5c7ed0fd5334e6968cd303fa34f2222c3250889394e3338e531de5112631f84488eaf1dfc3ab480d8efa0bd212fc25f10193cb616380d705e23ae47654eed899a028c77682f29e573b343ba4e538d4a0b8c7298f269e533c5c3394f2781d60492792c39509753c8e1c584ba84bf203c3fd425d84ba11cc12f4f059e0a19ba790c42d0c62110278fc2b505e13c7608c8f1b9d720bd278cc5eb0d5d3c5e71587fa9d87132424184c11d8539662188e588ed3203c3b44f15806202623b0c8170ec11ece40b87b308bd3c4e33086650a053c4676a82f49e1f124c2244ed38c4e19ca3bec77f0ef91f1e3e382b51da51e963f687a49e1b019407c4e539ca60ab2785c5510b563742784c4870aa219d2268c481080e1342783cdf500453c1622c835e9e07116c07a4edf8902102426947278ee61dec40b87c90e4e1f1c76f81189da33b4406b87cb02321cc63bf87308ec71ffc3b14f0181ee3bfe3e18efd8ffe1c7a32ec65d0cb2140a769ced305e13bee407880d0d693be63b9877b102e1f2439387c70232129426a4ef78bc20f7a76bc4c90222134c3df881701ae0b4c76b4ed99db21c9a350c6a30d42140a397c72f1da60bca77ac1fd1b0d3bce35282e50d9d3bc621884489ddf0c842224eed8ef63af408d4eeb8a2e171a774c43108893b9e3e487c69dcb035c765407d868a11d203dc07b001201f2771c26d05e93b862e885f69dbf114c26a4edd8d2a0ad43594edb8bb617742814ed9902e1efa76bc72702313b563e38ed38f921dea768c48509a93b3e1a083869d9b203c4064ecb899a0b1c08881189d9338a47024ec7885a11e42208ec59c5a38123d5c7ab101e1ca2761c6b309aa38a6714880c9d83029405f4ebf886219042ca85029d7b1f243974ebb8f8e1f244014eb98e4e205c3b94eb781c6199c1304149805e052275ac48f088d3ace19084469d6309ec24580f89d5f02142e745458a8a150c23a4ead90061c8e3e487229d57145c2bb4ea98b2602140f581d29d2308ec2998e909d4f126c23a4ea58c260852751c58f1d013a8624f8e8d8cb61a323a5c58703fa01fc0e1473f8a7a066473544e1808a07e409a84e102ce137c27181471d1a3a62270c1350e7e1d0440388090e661d2c0a384e11d313a7e04583db1d3b02bc74dc05108e91db63f1876c9d3301fc0fc81c29d2f181417e82189d2b197c749c49b0ae61a32748c13502f607fc0b24e8f81120742746c7490e653a2e0a1861f045d3a260a18623045d1e263de87889d0f06b410c4e859cce1cca0a6c13502993a0e0a184ed045d1cde39b87f70ed60afa740c3b7097539fe1a183869cfb0ed425d42f985f2086273dc345004539e6184843b063939de09a8513028d39d62f485c49ce717a42bb47f5891e11d2378c6f1000d1d662cd84ba866b0c3c1df8334863f0c24288843b063d1c9640387588e0703e438187248c6f18dc06886fb0fe9056609e851d02b139c609e81589cdf015423a4e6d861e0cd23f9c7870fc61fca735c05302e539a60b78171002613cc0ea47e18a4e055609e81548dff1bfc3f04e67900e1cfa3a1c13d007614a40ac46f58dea1d0a3eac4e70dfe1f52732c5c51cc7163c2c884ba9cc303b4132415b827a149c30f815b001a08ba3aec59303a11bde37b875c9cbf04f40ad4e5d861e00ec29483308e3b0c3c01d852906651bee37d871c9cb704f428e81548e93201c3a4475b8e8220243ad4e59891e11223c2c7f70f0908c630f823082a704f40a94e57827a00ec29481569cab1fdc39b47cf8dea1f3c2734e538112173e2cc81d08b97172c27585ce9ca304e402281f902cd393e38580b7902e1c9a05ac0b5002602da726c61f0c95392e4a0806516813926020853102cd391e2308e45811a12ea721c2f50f2b1ff43ff87768afb1fb43ca457b8afa13a42bd4e418c2e086271fc431091a11d271ec411072a0f8271dc5990bcd38e62cd81d09c6f35d42f88d769c6b0abc1c4c6a90d4e140a1c1c38908c60e0a719c13d0a52056a2cac5970b2a12ea718c399097616541f34e2f893a042a716c7c11c57203c3d54e29901e1f02713c38d07511e9e09e813f036d1b0623a86c109751c0638087a69c4b0d041ca840f07c1388e20a8e2186820f9270fc341082a0f8270ec69f0d7d386e3528623046138662cc81d49c2f07442cd859d0975385629685870bb1384e07281249c2316ec2e085029c1f16f42e185029c1b01cc1c24e0b9122223c2814e09891609d43394dff859637fa703c5ef0bda3742702c4c908f212f426a4e03897e100c26b4e0192822cd41368b129bff036c08c4dfd897e100c1d44dfb8992103424284d89bf312fc26484031bef12142684df5810e12ea64dc02f0052326a6f9c1350291) (q (ReplayFast.packedGroup 6 0x1f0c3cd87bf016e297c53c8a751342385c7f34a759c0a1f0c3cd87bf016e29d470b8e47150529e67f48a791502391e08882d11e8929ee7238a5e94eb035c2068e050f823b343b887bf016e12f41a78a7b0c62169c08b8feb14ea29ca723c6a508ca0b7436782ad0b32391c0e84a6594be1b5c5324ff7806e397a7faca5f1fdf04a44c84fb18aca15b42814a6594ce29bc52f8915060a244c5348a5f1c0a10343df87c10f861f1405b879b0fd604a44c88ff514b6298c3188a6d060e3ec2531c0d7098a0d3c2d38117013602947f78a651c4a298a7face171fe71b745364ff18d4a0aaa7f7c7711d9a3faa7f6c0631fda09f4401872301f13fb613e85530ced3ed60528fb507953ec632f86271d2a1a345058fb100c61ab4654837b1b01169e25881110b4d29d604d80a51c4a29d27f5c5ab1f453fa6094899e9fcf04a44c94ea3895e0eb2547c0a5022d169e7668e2b098a10f422086b30d5e00b415d85ab0b4e1dac3c2831a872f0e5c75183c0922f055c0048172922b245c48a8485151d245e23f8479122d3f962d58a628fef018c3fb4fe38f161cf27f0c5e50bc6140a7efc52106613f7634a84b29f773eec08b4f8b9f161ca27edc4f50c8d3f6639888049faf3b9c26a4fd58c3a191a7e9c71510293f4635286ce9f9f11bc1c34fcd86820f7a035c06b01c23f027e5c039065d3f2629283329f330ce47cc4fc785c61b3a7e2ced909a5189611386249f87118c238810a9dc3026c77083e69ef31e4c3cd8f789f83127c145810a9f7f14a47364fbd8f4a1f127ddc45b07910f1e1f583c69f730b440888f5e8cb319641164fb7879a0f2c22d8fb5895e045a7d9c341084d3ec62a485f89f5f01340d94fad862a189c77440f580ca03d27d5c5370bcd3ea601c83309f4f020c04c4fa58f260d7a781c36106be10ec7814fa3875a12b43574f8381d6199c173826086bb1224313844b062a0d847c1835c9f43199c17386ce9f3f15cc2b583309f3b012403b4f9b81ae3e6605284ca9f2f0f2c7cac7a50e5901f6028807c9f270ef404c4f9188ba19ca7c7c54907093e366fa80989f1738ac21e4f899efa3ab479c4f878112173a7c2c72b0f46132a7c1c45b0cda03e207ac4850aa20d841af845b08b203d421d866e9f03189c77843dd8b2a0f741cf4f3984ea3ce27bfc3171edd3df606c827501f11e663cc87d69ef700d41974f798c623dde2a88f049eeb147c2e34f73872e12ea3f2c0ed0fc93dc605b87bf09a93dbe25e86311c0a38b6716843c9edb02dc08b4f6b81360f2a380c7010fdd3d967b286ce9ed303940114f678b5617d27b2c5d107993d8e24284d89eab15243464f538a4a0cc278bcf1708793be61ca83de8c9f0ce41e646498c9e13b43244edf871a0f2276bc4af07913b1e2698e2d08813afe07280c89d3316542f34e699caa0512730c6f90f69392628d83309c6705ac7304817902e19ba70bc6311c11380e01d8e32902f11641ad480f822e202605b87bf09b10f1e1c683c6900f146c19647ff8cbe1a323fec34106fd1fde1388f528fdb00d4223404f809e11d23f2c0e7004518ee31d8ebe8997132c7aa47e38992380a3eec4c91df11c9e26487268fb7050470b47d3890a3b5a3e8c4bd1d8d1e7e20b879e8f9b132476f41498a2a05223e4c1411cd11ef609b8e988f77060c724411b899a046a0b1c13702c5136626484d8844304ec11042238276088a10fc13b043d059e09b816682cb04dc0b241c38272070a0e2c1390389070609c81c086370c2418d431d86120c720a3c135028d0f2626583c8888310b4220443d885a10f226bc4c909ad045e2668116823b133408e43cd89960f321e3c4cb078d0f2e26583ca829704d40a54145826a05123c7c7c90f1d1c4e3e487128f2f1f243cb46f38fee1bca3ccc8090f311e0e40487828e33202438c473590121cd2388c7ed0e21117e3ff845e8f371ffc3fe4791901e1e423b8c80f0f351d4640787508b17205c2c544b3902e12ca3b3c8170ecd1d4e40b875287271dc41c946fd8ee21bf23dcc7710fc91ede3b887da8f171dc43c5433f8f7a0cfa384c7bd0e111d963f187648e371f8c38d46f1900e1bc22c5c7dd0b15139e3e884e68f6b1f4c27347998f9a139a259c7b909651e463dd84b288bf1ed422f478f8f6e117a1c9c79907250cfe3c7833e8f1b1e3419f46fd8f220cfa003c6fd000d1bce37980069ec314c40b4c13702d1134626484d09ebf036c08cc4cd02313d7624284d38992134a777c48f1ddd382632b8e089bff13346ff4eb588623ad218fc02d063d1d2e09c874a9d1f05047474e95850e3a52735c13f1cd53abe0a08eae9c9b149c7264231828608c27adc5411c7538e60a08e389c37050c70d4e1982823862196c30f06590cce18783328c4b10d431240c9886e03220abc13d02ad05d609f817482ef04fc0bb41cd828207320b9c13f02e505c609f817082df04fc0b7444b8862112a223c431088d0e7e189839e865f0c3c1974331861e0cc21a6c311069907560a081d4839f05040e741d38282074a0e8c14103a108ce0a18232845f050c117422b828608aa116c14304593d661708f269d530504754473f827e1cfa7abc34308e93d5608b84af07913d4e06c8df7890a132407c8eff1bed1c0e38187ca9ea300c403a44458862190c2224f4f868211d27a6c36b08e93d2e21d8c7a9e93) (ReplayFast.packedGroup 6 0x101e26884070f8a1fd63f585f8896710c43fa4457816e133434a8ecb0222115c25951138862444625d83dd81160f72887c065017d43fe187850109de43fa886c38d2135442e2198311093e442632d8474a20f0ad480f4863858a0b0c4314881910218c444a507d89223ba26f8c57520fa37c2882cecd0d5d3d1e18783131e8d440e2468ee8a2030c3c28084ef092643fe3238ee89c1713bc28084fd09ee382a87ec8330aa220a2840c4bf210141f683e88e89c1b127418783110ae23832876c66721d943ee189843321f31a7c25d50f789420f2a87ac493088d43ce34c8ef7862610cc25d4d3986260c4477b4c9d993a32bc68e817d1a713ff618783111ff943c60d18e5aa1df124422350ed81c611d27b3c0eb04c91ff613d90548d6f10147b346b1882e1ff2251c6b109461ada875c5ad0be9295605280a314a943a625184b11da1439e004801301310cd601c85210669245e29e818d0a3a245a872c0a713f5438e0a18141055d402604290088f7704dc3dd50e1809a01d286fc0850399437669e8e04a1b7016c01150d98a7a05c286bc619044543560888f4482af14740d4803302ad434e27985c8a1a3184410a50cf835e185410d50cd8a7a3aae3048eaaa1970dec03c50c98b0a070a863c54102e14316029816ea187029456550c18b0216d270ac3c51c2942fe0268172a17b01340b750bb809a42e629e8172a16f3a1402250ad808242b285ac197009a15040b950b3808205a2858c3590ab942be7428146808b011410090ad8a66059a855c5e9212d42a60448e18a14f135c26c84a1089e0f22530c47914c1429676c811ca14715743db8746a13b1504735424185a6044484e423f8482117411f4ca78312329a850c3711cb9427e26f84e30b69427605283f71012046a84dc33907e20f2284cc5d707ea0f2a12cc0c704b208ba84bc58d0b89425621583dea127124431f8ee88bbf177c1a383de8b7f0e5420985bf06560f021bac3750a3600d4199509189020fc4269508f840234da846c48109b1422e04281d4a11300d428d837506614166241905909b1421e3f587c4a0b341643e24d0d869e15d264ecd0d031205fc64e4d0d9a1a3252842cd831a3a07646a9508382fe051a840c4830802403a83fc17f1a2d17ee2fd8eaaa0fb23b42a888cc9a3305fc68c4ec788f23b1a83dc7150f9541e601b8152a0ef03c4060506985a241a2806d00d0ce934360c18d0c9e7f120c2a98f3f09a941d60d08152a0e7148c0aa5071880610344b0506f825223f2836c3cb20d712842695069859e268a802c5712009419e25f84d2a0cb12fc20084d2815702b40558022a0c71214204806509b23bfc7be50618f8637e219fc30b0a5e0cfc3ec855c800f001c18e47998f32157282fc03b088d417627585e6a0b702941e44f818f363e0282cc7eb0be93f9682c85ad1fc941665a785af14dd415e0a18141055221c2254c72d0f4a1cac26684a88e43122c2a8806501f21c841b044a9814a0ce422f84a90791415624580f694ff122c53f4f819f023822829c31506c1414628f8646a09f191c2928446a09b3d0c7ea504b8a8a05da824c4291d66109a823ce13024a11c407483e10736008a759c48f1d6541162c8839ea087032401150418a2a0c747f1814aa07f00e4223503d8a2e06d2809c037202540ee16a8aa2a0731a543594fe9810602ca3dac4051fd10e3e09489c6808712a41c6838f0f661ed4021833ea06f121426a503589da08b2819c55d0f6e1cf2818c4b907813d7e23384710709169e2d38f5ea05f036c53c892ca05b13ec325502b9fc60c6a814c7090fb1409e1eb8426a04b0fac811c38d0795408606d8a7912353da60748f68a03f16ac34a86b4a03b01741c04f29862e3ca421e501b81522a9a80cc6a30d9d405e3188b5883b707640ed8d84a02b13d43254c338a4e397a29dc48308fa122c4b644418986110229cc53b0a7211d24b7c96f090a30ca809c52303e6397a780cf011bf1404606c80f6887f0c5c21f500f8ce6403675d84d2a0170aac71c82a8a01307ac07d50078392140a3eac7d50e7940161a08417070d400e20684d6a0030c9c75a4a87950e0dfa7ffc6310ce53ff624d856f06fd1e2e7668728800f1e2c0034ffb80c602fa7fcc08900453fce03780229fd71f5402f80069fd316ac1d647af84fa1eba7f3c6270f3638227c4c08503a1391e0268f50952712fc20187d2950f00d473640f581ea297c3708a6a9507385c75d8e0495031f2c38a80be94f71b7452f4a61897a134a4cdc0b70f7e1f322d3ced91c0903d652f813114d2244c4cd85a714ce37ec3e18efd0f261e6c53080f514d9169e52f86e70b4e29a2529c0a3017d0aee15d86b4922b3ee452845a794f6244c5338a5f122a266c0948e050f861e6c3c98efd01ea2a1c4cb8e050f861e6c3c98efd01ea1f043df8631016e035c2d381170146294a07ac40d01e929fe03285511f1129ee7f98a5e94f30b5453ac0a30239299616881110f7e02dc7af499b94be1b5c4cd4a6389760ab452bc59d011a07424cdca6914be24541828a651336244a4d0c2d30235266e52f81290936119c23289a105be09940ae8a631526266c260840d1bf61efc3a98a570fa6028c53f86a5055a1b3c0de85d1040d298e52f812914da26442068e050f821efc05b8a6f0c62298a4d0ca6714be04a424d8a7b1c0a))) (q (q (ReplayFast.packedGroup 6 0x387a7b6c7211d5a0c5431391028f43131c06b848b014a1e8422c825f0ce612c47b687f88f4302941c684c722720f2425891050f413ab624580650aa203e47568450a3ab16ac59951d38bae2ae2758d0d51c8b2c5c1698a988ec739143ed475b8cae09bc339422384f61e6c77e87631e7238243fe8eb10486091c30c80c504461d6c3dd51d18c621aca77dc77509623bea8e7c0d72275473689d8aa2a39711048e4c1150265471e32185c30d7d47162a883fd0bed470e1f680a922852e765ce82cd058e2b0a5cecb9d05a62b3a8e0c03722a93f6e2748fdaa37f09ec8a451bd89de140432351bb896a0f9a0bac54502e946e627784f70aed45f6274917c8aeb13bc27b8574a36f13c427c8576888304b422051b587ce180c1f051b3810646a28d8c66d19bd46be0718264a35b079c2e551ab83da188a8d4c049015d110609884409f7f00ec7df51a78b5e17e2220c6d7088146961bd857aa347020c0575183889639648c18fa8a343250c13e8a2aa33f05bc0b880570a8946762468ef11ea644528cdc3710fda0cc28ccce8b05550ebe04681d487570eac25083ae902338247ec8fb8888311045b247f58fea20428cbc0a319c546568c7852109761aa42e24e4986de39228c9c6a5055946461e884baa31f14842c885c4a31b1a9453151899fe20f640a180229e0b121c2a883fd1e0941060179040a2fb13cc2e2517b868a01bc1c2505189d613ec323504fa30241426c9c04900e911060988440947713ac27d864488830c148c482eb22de28ec8bd83a105fe0c1c22085ab202e36aa220c6ab022a172c22086a5055a071c80b8d7b1b26199c49e8aa3209e028c7198ce9815e33a2220d0170881364e8be893c888311046c9518b836645740dd51898cd61aac51d8648a30f14948c2c0391cd928ee0988a3aa12f035c5474a3ba2f60bac8b782ff060e16ac21886ab074219ac51d9097230a1a941ec82ad097607241cf8aa3080a028c6cf83d119cd461633583a10d56425c2d584411b1d425e8c185c50d46425a8c1c51f0a42112a84bd1810c8e425c77884650d9d460627684fb0b8928ee21886ab0b96460435283d914760ab28c0cb2114d245fe15b8d84a2fb09d4587517b85d617a4098916e908313344204c0388fa121c6015179868a0e1a8bbc3eb20cd45d62918e5e84bf097c3395173810a02628acc1c7055945562938e70a09f09f4512444188822c8229ace5922b1139e1218247044614d42734a3182ba45522abcba70aae28c278bc341096517ee8278ef088830b4c55143198aae130c18b8f16808f10b4220843d0f66031418c80470a6a033c38c85fa9f5f3ebc0dd517185a643528b7c6e105bd2df60328b7ca2db18c458f516b8c622c327d7cfaf00ed45a62ed85e1073d459e05180bc9d473a8c7a24ed384d23b4a53ac0d714e90b7e16f812916653c0606c8f009f670e147d9838285bf2ccc09682de8def065c026807887473b3471584c708fa18c421e83a30ded38b61fd83171c5a134a16fc9c305be2d828b2c6cf0972458e1f183e7068210aa8b0c51f22b7425c80c85c4947710c43ed42dfa2b60b7c8b043d98d4a391415642df927e131c24184d50f7e02dc16f90d505a62a9216fd163060a0b7c06b84c7090613543e18efd07422c8c21886670d4a3fc47e882ad0976050c1128599010a0c4c1cf83d903a2024c01187e51c6612cc8b280f90f5e019451d516584fa289a8b1cb23060a0b7c263848309aa1f0c77e86a51fe20ab40a1822522c6071c33380d7111a1ebc5138e330126008a8b1d1630cd61aac32483a10b9629ac2d883071b55458e3188b5a87470e8c3575161a2b64544263848309aa1f0c3cd87c10ee21efc05b8b110cae3ee433986270c622c8c5ad843108961a948afc31509760e2c6fe515d809a05da8adc6d716d1456672e844aa2af100c8335155891603e433a805d0a9206e28a9c0a30235454649f827516213bfe7998eff206d453e2d086270d7d45363188fdca297044415a8eeca2930ad479651478146101416682f50ef21c4405e47018bae450c38085f4a28b10142eb91430e021ada8a1c5d72045450679582f2a27f002400580aea27b125420a8ecea277028c1668f1b023944e61c680a5022e3e541e44f3185ea3cc4121513789ba368a89ac111058e3c72899c4dd1b3d44c66f78d0b087637a27f9cfb1092a10541a0837f070e00d47f944a38b56128a897c4dd1b0144b615a82b314dd44ae26e8dcaa25313746b95127891609ec33a512589ba36c212fc25f0d5d448e68f81db1aa9336e59b8631165d333e6778ccf03b2336a890c5af0be93c5e23e8f16a23f43d4249911d9ea63bc288dc143027e098a88ccd7f1b1210ec6815117868a016a841c51b1cd941d6024803100f11bde21684c30f2119c681187010bed139e37b84e688a319c422886769fbb130c23e8551062e3c5e78b8676908304447ee483f907e2104011502d89d640b221fc4c3087d38de71b8d72a03f131c80f47af89161eba7bfc4811efd3bb61668eec994f061c6534ec7897a3b1a7bec50b210525be29d896e94f3036c53c4f6f88f23dba79cc48b1e711e362458f7c87270c341c946fd86161bf22fdc30b0f1914de29b85fa8c4700cc83a41cd811207320a4c135029113d631084fb09ea179c31186cea22b12342234445891e1112268c72f0235) (ReplayFast.packedGroup 6 0xc64023920316b1011e165826f0cae11f42618f29008d0c66587845104be0e84071831904d247e45ac845106c211045ce8b2115462cf408880a3062e046c3d587f886330d8412f84511e360e8418c87fb06c2114478d8441228e2e9c18b87f9173a20343d8431988a23c6c12f8179228e2e9c2ab83ff090e0c64033867720a62ef21b0c66704be038c2288f1b07420b8c7e885d106c209a48fc8265167a2a8c5ac815d062e028c166820b0ff21dfc3aa436185c6097c33384511e360e841b086030ff71fec8f98c0323fe2bca3fdca39142a121c8ff460388a23c6c22087fb0872199c12f82e306c20a1430147fb88fa10e433382e31fa20e8433587fb0da610ac6f282cd15b23f7457c4de59c8636d422e913b240d1fee37786490c0a35ea1b0cfd11e3637941b044519e3611448fe91cc8ff311f4261843c808f036c32b84cd08fa130c33987f90ff602dc3b08e2b023a091c12180a5008d47362288f1b161e036c8e647ad8e621e72228c25f1e3611443d682691546028c1668b210222046c396871101c638bc02e80ba8f5b114478d8aa301461eb45905147a28e114c89a51ff859a47fc89d5147858e4802228c66704be038c24e8f1b07421a94171914708a210c47a78a48a28f09e4904445188a2291e8ee86d31e362d848a38aa288a30b8c3338fd104be3c6c90284512396291a228c361059a2bca1b0c2f508a21ddc229844f06c1481617186671fa2097c23e92052413472c51252059e3611446f2c2cd1545114617a8e430eee117422c83618f3644ec1b084510aa64812524d1ef0975180e7e88f1b0c060b3450a4603a41219ac3018a49228e2852301c6d30c0619246f2520987de101452185e11491481e1f78405240b2be42f08aeaa40743d401c911ea00b01cc8025201a26a47fe22e8e429eaf19a47ab4361814a0e341b051fd84de2c3a516c27904de28b28b9c1e922e547ee0eb8f8ca3f3124c88f87ed8fda042a829c80121ea15f482951f78c0647d633382e31fa147ce249911f0fda47aa8f8c52106590e8e24383a2a3d7038c142810aa3bb2d643188b6485df3cac1774dc7862e371a8e5c0e300e60a147174f238b420eb278dc4411661387e2638edc84bf11048e586d504bd205e24384c3062e10f4336835a8f5b04441638f1b02350d8608e8f950e41097e12f836112850e8e21e87ad1c5615f43fd881686c3097c1d191dd04be1b7c8f986df07460d847918495098e097c1a084151c3e47ac13783a10cd61924498893f125e10142d5866705c637bc7d6915a9c87390c33951eb86c21b7c12f91ea8747097c1d18939014a1b7c8f8893ea3e724e449f80a523e3451448d51ef8d4a0f6415691ed8b3a0e7a1d1cf230cd6125487f900108620d8412f86df23d61254137881f074624ba8f5c93f228e246a70fc111058e3b7440580b71c3e115a8f0c3890975387e1c58e1f02353c8e12f8f2323c224d28f4c0a10de1479e13780db2275478636f91dd23ce24fa8eec63112753c8e12f893508620d84263825f07fe47842d5855123ba17e43f3877123ce189c4989103062a0e9c3528f22a3cf0ffc2d585510bf21f9c7d1cecd0ee2131c7d151e184be1b7c49f51dd8d2a0ad416384c7235b450435a4ff38efa0bca782c0a501791c861f783c886c324cc12fc6d504be0d8439082951fe609ec06b913b15291c861b091dd080a09ec06b913b0e42097c17186df0d4a0e8478282ad09ba2aa43358649074216ac8f09137235a37ba8eed1dd06c11c8636a836104f6035c89d8720a3bb09ec06b913b23b947660528a9e8e4309ec1d091dd23b22a6c3908ead23c22bda8f2c2ad03ca35c2125c24b08e9478e55491e18c622a828efc48d1de1477636f8aa4a20b12541a0841507013fce13d80d72276441273dc3111cf53fb61ff80c09b773bf43bb82f686c31b541b0472b8ee23b347d143618e56097c1b086df01ae122c1d0866b1666192466d84051fda3fcc14791d709ba36ea7f9c6a521c6199c17186cf1fe20ab42cc8227044a137464784bb07b24444189839f1fe633ec0518a10a3b71c543ce472b84be0d841d08f050e55475e13a8b048e5712545828f810e563db653c8a989e0b1a9421884bb0626400487184950cce0b8c1d186cf07b20ab42cc839e8f2f1c2c05f4701880a1c022f9c5a107550d8612f848b0d4a475c7b6827516522c142a883fd0daa199c1718b370d9e16ac2e885f30fde1fa43cb879b00ca3c141b08cdb062a44527b6c6d51eda475a8ecc48d207e46728a6c405042e44ca7b6c0d7166e2ca48a683fd1eda2cba8ebc6df1665475613d80d722762a92543c41506821254543913c9f5b148428b837e8e431014390425f8daa097a390c3170e4121063cd87930cee3eb41ad425f84be210489c8b26a20b09ec06b9104a27309ec06b9134a20b195c16582231d631ddc17a4e45811e1f92420c25f04f6035c89d9149152d1e8620285af0759115672780bc84bf097c59b43a38cce3d3c1a084150fca0e6c25d86c307bd097e266825f162e2cbc088869507461ca422a425f84be1b7c59985ab080a2c5c34a84c70f421ca43968ecd0fd61abc33685f88f433ac458b44559c8a3d1212fc6df23aa1b7c06b8b17166610147b68b2904be189c72c425f8d2a044426380d709161abc12f87a11016115459680b71082045c1c58e1f8136)) (q (ReplayFast.packedGroup 6 0xf3c6b991a1168638cc800918892c31a947e385d10cce035c6fd87c31dfa1ebc3e287eb081a19ac08a84390c922d3c51591211c6629bc55481c7014633a24a6c0d70f5e1a947e385d10cce04545a78a2b224238cc5378aa9038e028c05791b10bed252e61b8e050f7e02dc53c8afe923b0aec36b8b691bf61f2c38a87bf016e103436b880f123a24a653c8aa8923b02f4060809b014a2df47128b8a901f1a9416e87cf855a1dbe3b78fc68f430ab43b7c0971d5d09f613e8f3e857704b43e782bb0ede120c83884d90f7e02dc4d0891a8edf0aec3e7876f0f0a268436b8aa88f0b02dc3df8df91bf61b5c60f476f857604443e782eb099e3b44169876f22de2b923b7c2bb0222035c2418a390f7e02dc08b84c10f821f143f587711da20b4c160876f0f9e133c206809b153a16ac35b85d122ca11bc3aa83e6857704b449887cf099e1e1415d86d7164d1e16175891c85770aec0518a968577103406b848314721f2c38a87c11d9a1dc43df80b70982045c25882bb0d5e16ac58d42bb85d618c4317910f017e018458d84af0b560aec1d3876b0f0a0c7215dc4b1095e16ac3d082ba8edf1f3c09682eb0906133c3b78111125245bc60a896107ee029406b880e9253120c20684d90f7e02dc088812d1252120c49c8fbb126d24a64d0811101ae476408b476f85d6133c3b7891da2de2ec23b7c483081a13643df80b70eba247406b876f0dae2afa48ec91d1296470c4a6476f8982120c20684d90f863bf43cd87c11d9a1efc3ae80b705d62c740528aed01ae045c258876f0d5e16ac5d68f9b1f6a116456d476f81ae045c086810f023a18a43178b1d1f363ed4185833d0676174c3b747cf825a120c36b8929081a13643df80b70f9e268448d8483081a13643df80b7134204443e18efd0f261e6c06b81170136029454f8e251cc22b7c03285511e323c0c6074e618906103426c87c31dfa1e4c3cd8e6115363c660328f769cc318c4607ca9b00ca0d7455047cf8906103426c87cb0e2a04b43e7916712392bb605185d71f6d21be22d83cc8f9f120c20684d90f961c5417587cf181e21bc5638aed175521be241840d09b21f0c77e87930f3639840518abb00ca15441af8f7908b221bc5604e618906103426c87cb0e2a443c58c4c0f8906103426c87cb0e2a38945ddc09b01791f3e06b8483081a13643df875d016e1f3c55f4aed8146443a55fcbbb158e175c7da47cf8906103426c87cb0e2a1f0c77e879b0f823b343df875d016e13043e79167157d1f3e06b8fb50bae1f3a437c35d0cdd1f3e06b80a51f363ed408b811d0616116419e833b0ba612c4087810d15b618a4317876f90de0b5e3e78e610ede01843c682d695b73c64337496985323542494c6d7025a48d41fb84091646120c4b4892901ae2b6c05b87bf147238146078eb3186d2b6e08881171342026c56d4929925225e44d08ed9147125a60888c2f12d22bb491bc2d31da148d6591848309b21efc05b8aa5134304444d05233872a103c7e64adb9c4a2b6a835c72d016e1e943df906b079147867de83ca9f770fdc25f84d30f7e02dc3ae8fba8b7f16fc8f05231894a134a7ddc38d014a3eea7aec1171f6a12943ae87bf1eb948be39680b70f4a1efc83649a181462682916c3950f3d48ae175916f183d48a611280c8a44f15442034f0788da03847834347868e11d279dc5531e751d5e10487570f9548962908e6ca44724cc13e8a1e9f8f199c7e3522185660bca90fc77b1dce423290ec7b90e8d447688e8446878f0ce484687bf0eba0f1a90dc04714793f5e7eb877aa43309e413d890aa42f036c165811ca42b011c5a45213a10e17da4acc04712b1484631e8624a41f02dc765520d82d6445a905c5530bed48260a181410551481e290851f1dd11cc63d48731022d3b6e33382e31db63f42902c4f30b8d1cae260848322de16ac20084d30e561f02901d16f1695480627f85c6a3ff0adc35a4e9b80aa3a6a768c4c11da147f630986ee9dff130477f51f78092008a7ffc47d1ffd47ce31883609ddb3bb457b4fcb87763f2a78ec2cb01b63c728e6c2b31dd9115622a811aa28f13143188edca283120c51c90538f961df4807c26f05960bd27eec40901813e46195844a9e5b120c51c87cb0efa0b1c15a82f29e5315140b947178e2e033a78dc2b905e53b7e28a814c9d6f37d41cf4e8f80a602ba397c72f023137962418a3898070c8487a4bbd88d212ea5cec27b1e592b6639382f28d670ad434a91410d65134605284d0948f3b5451cc4c109a9285626088418906403a406d1f70ddd1fee16682cb156d1ec62298f908f57028c554477fa2962a8a3aac38b0759180e54f84030c0512b626386b5095a0e9a390c2cd05e919de2a884870f36210422c8f088c0702948114557859a2a521b0c3fd06c11146137827b125d11061f58ede84bf17848fa404784be04bc02343a3858e0b2c581436189860c5c2a883a286330e34390404784be3c6c228804706c20c6459e83ff0cda189c7878b2123ba2a8c08882c70d32028c08d872d0d7e1b4c3f585a10bf22d821b0c04708a23c6c12f83a1063209a413c826f167a0ffc58786a50c4e3c3c071866705c63f4488d91dd110a289455182651d6e1b4c05182cd02da089c35f82ad085633c4707858d1d1d0c6612f80470c4e3c3c523404788a23c6c12f80ef0742) (ReplayFast.packedGroup 6 0x2eaa5bec7cb0efa24a45be8202970f0b348a94b7d812e1f3c54b82cd14ba0bcc15c8b26952304448e68a9095eb103457a4b3b812e024404a8023042e044416387bf016e046c04d87cb0efa488452a8395069212ec1f386cb18dd2bb65df8aed081a2ce626c8aff8f961c5405e4aed81462b02572c40d22cd2b6e26086b4957f381426c840d186d28c60528b569253034424189291472381426c871914621b4c4a68c0312c128c65f68409144743d41908bd292f328e459b4961881a2fa24a6c409081a2f3a49cc40d17e924a6068893912521efa4a3cc8103b2318a195cf0f21ea0cac7ea842e92731f3c1014929816e244658b887993422a62437c4350c951f3e35282e30f9d203e2f086ee8e33034426791c88aaf01b4717420389061c6406d855704051e1670489328407080c24187850fab103426c478581a21c643df80b71ed9080e10180d1166514be137848301b614ba3a8cb7514be2db45bc8747856e16b434a872b898228e471486b48e33080c2418b11081a13643e5871522ce2a5237ec4cf0ddd1a4e8b58b14887b12f421e466f872a2ef41f345df8d2a16b48ff45d387ee3c12101c6d301a2120c1018b370b7f2c5406d855784de14be16587dd05e9080e1019141090628e410187cb0efa025c52d82b90aae0bca101c48314721efc05b80d10a5e080c32b8b048a5f2c147dc8b168407120c51c87bf0eba02dc08a84cf01a204cc2f483a10cd6133429780db04062cbc8808eb310ea2ca413984091f322cb2297c0d1160910be2188e7d21e90d4615c82f6867b03bc099430ba2822c0a16bc57106fd09ce21883950826177c2df4203890628e43e1879b0f8238ac3df863104e6080c33740d18dc2034215dc2d305a22a52122c307037504d61d884ba81a304b40688135127d081e437878484071304241842d1e423dbc3d9802d0a1214bc1a8855d063607863c187d6826b0344241820714721efc05b82bb025a04d40f09021125d078624186a5147204b43e287eb1f8e174435b8936826b120c15d86a505ba081c51c87c30f3604b43df875d01a20c147f886d70cd60c1c09a8431125212ec241866b125e078479d861f0c8e3a2c29385250a32242c0068eb51f5d04d6096848314721efc3ae87c10ee2080c20687c50fd604d4352812d05d63f1c2e890eb1221080e20684c10d4a189c318893b086212ec1c581e1126e16ac1d383151dd2123c913893483c30e2c7778395126a24e4052909a826b120c51c87bf016e1a9416e82ad037a04b4101840d090628e43e287eb0f823b347158751098204b41758f211ede0c24016809701ea16b435785f903c21a4c34885530a96153409a87d50295080e4a28a791249034617584cf05ae480c06882d70906081c51c87c30f360aec17584cf04061cac7048b088407080c21882dd07b21a9415684bb0b3a0e7c189848314721f0c3cd8793081a3c647f890e31f8e089c2e88fe106162ce41928eb48407120c51c87c30f36382477e80d70f5e1f0476687bf016e13041228b090b560c2c35784b121d2045c1018a94848b103424186a505ba28e418287c50fd60ab47f890e3025a0bac3338fc7044a174487580f5038e0c2c5108e3304890c2e2418a390f8a1fac35b424585d6133c049872b10fa008a068c2d705d6133c90182070c4e0b5c2418a390f8a1fac3e587150f821dc426082bb05ba3fc410e86a5081a0344122843109760e2c1858b090b560e9c18a8ee9152a123c051910f160d0c2e21882dd07b21a9415684bb0b3a0e7c7e38305060e17441e78d730cda17da122c6310d4a45ac5a38fc70ba21ada068c63101ae120c51c87c31dfa1e6c3df8761016e1334831865704ea29e479c878d048a3bfc3dd854b00be01843a087470e320344217810d0f66045c05286fc85af120c1038a390f861e6c3df875d016e0aec352812d101e251c16b8e0906162e3c21884bb072a2e1c1fb8f9b08b24544339430b81ae120c51c87c30f361f0476687bf0eba02dc26086a5081a0cf421884bb072a174c0528fb51f36045c22c830a8ba71e6c7048b0a867b3824586430b89622b6a16bc2bb060e251c40782070c4e0b5c5888b5b20c63bbc59f42d78c5e18a4313848314721f0c77e80d70f5e1e6c3df875d0ec202dc16e8ff1043a1a9414a82eb081a25342188eef09760e544b080a51f6a3e6c5768f99067a0cec2e9811d022e0c2c43c810f021a0b5a4b0cb3b20c62c2a4a6d16b060a25845114947901e120c1038a390f861e6c3e08e2b09820aec35282dd055a06f414a812d05d610e43188f211c2e3dbc0658309012e03d4588848314721f143f587cb0e2a1f0c77e87c11d9a1d44260840d0b5a17e40f086af017a152c2a681350d2643a434880a30142027416b480f901e0aea494cff1044e1a947e38667055a10c425d83951eb6099423385fa9223025c07a478587ee3ed2103c2bb0dae04b4241878512f2103426c87bf0f961f1405b87530e2a1fac49486a505ba0ab40de86d7025a3f1c18283070ba224b405185f7040e02fc2a4855302ba01740dc8910925340bc4a3491d814a3eda3c2c94d0dae24743c289291629258632b8275146209124a6c4cf025a0aec36b891d245637ec3e18efd0f8a1fac3c9879b081a1a9416e82ad1fe2120c3338fc7044a0c141838599129a3c644b08b5f08620f6425d8313073e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad42e8820717a612848f04ab58cb63f441608e1717a529de3528fd105822ad23d0c7cf0f41258616680a30415253617180e30512253413247a18f42130435289611e4a29dc06d82cb156a1b2c11782aa956b3c94234866f1df2026c1f48b7494ef1a944b08f2508621e84260827315a2174453b840d20061f2c3e287150fd643ac8b38097149d29de55a8b8f059a38143e5877d1e36025c53b4ad18d4a3c9423484c10cde3be404d83e915972bfc26b49618d4a1dbc09682730dfa196c260820716162584352865b0982081c5a94961a0061efc05b8a79153d1e863e787a0929b3d6c15647a189821dbc09682730dfa196c3528af515963c9421887a1016e1efc26b8e0512c11e863b7812d04e61bf432d8af515961a9426080db15a2253453c87a0929b48cc337894d01362dd685284d695971a94260820717c6103426b87bf016e29e45654ad195ea1a943b7812d04e61bf432d82c105aa1b3c3d0c7a115a12bd63b7812d04e613045ba840d09ae1f2c38a8af48f43130420684d70f8a1fac2e890eb012e297a103c0a507ee398426b82c10f7e1b3c05b875d0ba2081a139c76f025a034413986d90d4a08146188bf707ee3af41668b0084e71b6426082730d4a08140688b550982303c73044cb816e29e457742058bc20812139c6d90d4a1dbc09680d1099e04541398b7705c63f1c40687a10c0a2b4c05a8be501520fdc672427381a21dbc09686a51dee036c1398beb1c0a1efc05b8a7915a509ce21c8c0304e6132c5e84eff9c0a2d7a5e9ce0517a6300c5f64eed833208625e9c939211a2f4a76bc33920d53b4e0688b6a9d7b398467d8bad0f7e300c8468c1098033004751c409211939861fb84d70eae1efa72fce171c091e863d082049c2f1efc67dc3f70ead132e1fb80a509021f3419c87bf20d61d7426544078aaa101a674ca791db2135a671c51f0c9930b66198f911cbd230e2068c2c84e7230c5f5827317c908be21b8435045d30e63688b68986f09ac17a4c1fa0362d52607c2cd177b1b645534bb19dce28e21e4cfbd07911dbe35280d1099e045409986d70dba0b741568b6b1282130481b87bf016e2a9c53c876f16252eb626084bd1871205e0318816957f3b9c75e9037094a3d1252ac4911de121e651c8abe902f09c407c47ad8032007c18880af07c11d5e3ae80b7014a047408d845b1dad1c6606b811c8a5f121451c432b89b2135c24284c112f508161ca8413177a3be2101c40d1759034638c80d10616080c24182050a5e1b4c3d684bf09aa1efc05b8a551342120c25f84d50f7e02dc16381111d96117422d87cb0efa1f0c3c9879b0f8238ac071866708063eec79a82f5153e28343ab832b102e21e252ac483097e13543e5871517611eb62418b1b16962a74206880913411d5e78b8a548a5f120c29784bf09aa1efc82980b71606268454a452f9612479c54e42058e32034418586990406120c297866701c61b4c1718fc717aa0ab42e881bd0eae12fc26a87bf0f961f143a9877d0fd61eb42008c0f059a1c84102826902ba0992607d20b141a471443cd1cb15351eb65528209859a028c1044757953a2d1c16680a30eae3812297c4830a5e12fc26a87cb20a61c5454a840322cd14be2978b0881a30c2c10180d109061c643d68b17165612fc26a87bf016e21e23d6c7ad16562cbc70284030f961c548b38a988f5b1a6421890f517aa12ec18a838b16562c1454c8dfd0f5a29e25f4c4cf02652f5634c84310976438c87d82e30cce3f1c15683d923de48447f091c70fb52efe8eb8932975b3b5426c4b3b897a2d1a3fcc27b126d159e3fc914f074d15862b3856095eb459c5564ac9806e45ca494c0b70ee23a8a488c2d316d916fe35282ad0ec63abc2358fd08617080c06884cf022a04cc48884830cd6133c08a830b0b7e24a416680a315922d3c25f84d5175a2c9a564c6a505c63f1c37786050bc202d4671492986162aa2301c4bf1ee22682185c911090628e479687cb0efa180c18580e312520b3479a82f51636287413491cb23f22c647bf8b1e92533cb454b430b9e5a0c2a301c9110cd6133c08a89290d4a0b8c7e386ef0ba218142f080b50c062a4616691968c07120c51c87bf0eba180c54e49299222120c51c87cb0e2a450449480a31612100c05e4929a2822a52488c48312521efc05b89111676120c49487c10ee21efc3ae80b70cd6133c08a8af50d4a20347e386ef0ba2178405a8ac908062a443248cfb0146430a564cac917aa028c1fb82069677189c7878cda95eb120c49487bf016e3db45824a918d4a10c48af90f48b7f120c2df4a559e1e3b4c8fc45618ac2140a494ca3909aa12fc5ee432b93422a82101c48314aa13647028bbf04060cac34c8115099e03440998929012e10bc57a840d152129564948203177e0cac34c80d1058e04443df80b70236026c3e58715012e29541ca84bb08d210dc21983e116760fa48b3885e94ab0b1c08887bf016e046c57682b314a92efe369832a95db3fcc3e542038406045426780d102660cac5df8e0509061f3c3698699085e2bb25dfc20306561f2c36987150f9e2ec654b8ae516452df616082f28657045426780d1026624a43358b7d1e5a0cac5d6c7bf016e2684554432b9c0a044404b832b225a3bb25bec115099e0344099820309062df451c8e0509b21f3c5e184091806) (ReplayFast.packedGroup 6 0x175608892368b473f5c179458b856a0b1417844e781ae122c13d84cd0596195c8078f1d1c861dcc3bb877b095612bc258810d044618bc31480b70ec21e3c273811d048e17542d181f90b152ffe7b9850297c701640b94ba5898212147eb8ba497a70b141794bc385163a4a07bc0d904ea03da31cc5110c711fce28d8332874b0e941aa831a8b93075c2e44639887639e43f986388c6b10ec73c87f30c69161628d9184838b16140e24bc1801239c2009d0b70295002e009800b00e92ee62f690c0821304241be807a976f144c015814a8387142c0a5416782f6052a001c1670006070a5d2c26d07252e8e1369010973f12247864b9b80923fa25ccc497172b3ecc2154b8f803e004404c46798a4a3ea224bc49b092e10aa323c5190cf2191a5c4c39907cd2dd600a801b01652d76241900c96171d0c738851d07092bd657f87e295df11f42418b58958b187c1164ab58a0a14c41ac85f10ab929de28487bb06361e0c3a04a638356040c03a4a498e6a052a511c08903a925ae1fb8756929b0b944a5c6a514910d7e229845b06bd230e3528ef31f0e0ab22cdc59b03a521e624184d88f57122c13d86728ed30f7c1f18349015d1d9e2e7801302e51d4601981588e4f0bac2288e008dfb102488745d385920bd22c4c4031f8a29e222bc305051d113633386ce885f0d5c18d439385863c7a1a6cd3d20050c8e34f8a62854301340cb8172822f024404b900a813b0444163811a8103046437e88c3022e0fdc2068323013a0d341d08e050102115c57a4081858e044426684c10d2a0ad48a58a390e4e114c22692211d961ca43b48791054202042c48392869b0fdc2178c031c0a2eda04ec1170dfa230c1fb840d06460d343df80b713420e8404e8af10da62d4a1a6c119022e0fdc58e4323825a1b645f1411791861bf408b83230699115e22486d318450d363ab8a610da22bd2191c323022e1efc05b89a1153d027608882c70f7e02dc08d809d13421f2c3be87c11d9a488422b432382322c7408bc11706460b1c43c43238dfa230c08c86d10646298426b8ea309822eac6018bc286471f2c38a85d2822f21e437e88c3025a1b4408b8a6109ae3a8c2608a2317d9045e37e82c10da21eac1688111014a196c461849f025a04643df80b7123a045c2e886d901aa114c367910b096e12e4360834d06861d44144911b0ece1a8434683230a3e042c1b483c08ea3025c3a8434d85820b440968b050cb6127c1448265021601342a2834c8f57230c09686fd0232252c5308b9b0892300c5d187ab1731252e08c88c3025a1bf43df891d0db2474c5cf47678ad2158c350445782221d9c2608695056a115c35a82a10b060e4e1c9874f038524e608e811b08a648c248ec75d016e2472461c6fd099e045436e813290131cb491787a5089e0f323abc4c109ad1bf606889390dfa0fdc36988c28dfb202406887570dfa29846128c03211a2ffa37ec6fd01a21efc05b89a115dd24e606889390dfa202409680d10eae2f94618914b15dd1d5e43c86fd101204b406882c705a62b4a37ec809025a04640688ba117720fdc052894b0eae1efc5308bc118062ea43e686fd094a046a4a5c2cd158923961fb88798eae09ce3df82729013133c08a81330dae0cac068896b065603444bd84c10232253c73082d312550cae267811501de04cc36e832a8cc7005c00e80ae8bbf13042ef432b899e045407781330dae0caa312c80921a916761f69142887b11e421e44a78cc618921d9c3b3231d10fe23d843e875f16741d74043894e010a3d0c0b91dc112a61f984a88edf131c883432b890a035c08a84cf02661dbc088832b0f423acc71286e10136045c05b87bf10f11e86068876f0f4202dc3df832b090a2394269893987ee2d52472ceb317591e8608880d70f411eae26087cc8f43307c08b432b8ede0454267813301a21b843d0832b0f7e02dc4d08aa68f4310342048c0c8edf0464398c0d116491bf62408409014a3b5a337c61f0c99179604e91e8899713045a1442f87ee10245d2411982321b443e7811921f61a7c871876f01a2132c7928437086a10bc2f28e110d7e1b2c8cc442f82321a7c068876f09963c94235842f16ba12f453b80db1625132e217869f0cde2d7425e8e05040e1efc2658b888cdf1a7c23586c9055a025c3b144a19bc637842f58dde885f1a7c2174273814a0fdc73084d9094a1284227811b1f2a416a08cc9390f4209cc3b78119025a1bf433787cf0d4a3c9421a843108d20e5424f8ef7129610343988e05211a23946028fe1081e0c8c7d683c08e631fec3d587309297252c5ca466f8d4a3c9421884690cb63f1c7e892330cde3be4160809b07d21cc4702908d18091cc63df80b7023a036c58a41198ede09cc09686fd0f4224e408c865b0d4a253408c85d10cb61a94585840d156a400c26c8e05094a12842298af5014a1cc41e54ab5881a174432d87bf0eba2dd45c582cb15692dd605290f7040d2c2e5ca8c2f01b60b2c05283f7040e04742508f968233196c3528fc71fa20b045b4840d156a1efc80184d91c0a12942508453089e046439687a520b62bd66008c03184d2ad605b8cfb171629e457849398f421dbc09682730dfa127c3528939156a2f9c792846d08622fb453087bf0f9602dc38a8ad514f2028c5bc80bf05122b4602e810a956b24e432d86a5014a)) (q (ReplayFast.packedGroup 6 0x20d240dd0f3114d0fc60088021003e00641618127107d0e9e120884d074e20d41e3848310ee21fc1fb84d90f7e02dc13d8ee5074e0b5c1f890f311e90fc61e3848310ee21fc1fa84d90f961df442d875110710e9e1e3887705ae090418584c1056a1a541878de51d861f0431386311d9a214442188e1024e206c13d834c85af09042198311074e0fc416b8751074d216e16282f485af2fa412082d7074e0904426c43306220fc21d3c3c7048221dc42682d7025e38344528a2d024e0e9c42242d785ae2212429c657061e3b443bb879b0eb63ffc313885111bd21361e3887710fe21344364835a1e620d2428c48f1dd12136424877b1dce0fdc43c484984de20de16182f485af0c3c00883110032125416b84211ff920ce02e8f8e906310cc188883507e3127487643c784e6382a120d0f304810d6e1fa8a610f861e4c3e08771097a120419c838d062e0d6c1e3424187e209cc12086ee903b09b45cf43f190f6090443b812b025e004400c807704e615d443f8501003e13bc05886d51c5a19141f8881d10922134423884300ca15443188cc8903b3b94396871107e6019476043f18a0213bc3228575106a20cc40c8831105a029487e863119f9090636f887b110a090443f887704e612048bb87bf0eba44343e5877d071a0fc419c86d3106e207404d905b1da221b4765883c906f029c433424190fa221443f83f1090221dc04b824109b21f2c3be8e1724420b1c4318838848321fc1f8848104e6216c42882c504823c0c42988369ffb01d41c04f278c6222f2765c2e71e4d38b624690fe85af0c3c188849508420b5a139c2730dba21da434c4791c5920ae08890969053131c261906a903b029c4344273a06a20840978885105620f4163887f103a442c06a8ecb016e09ca40ec82b206a21fc40c8ffd09822074848882909ad207608882c70f7e02dc08d80a910393ff681a86d1106920ae81a80df1041206e2ef876f1036025c415482990520fa41fa8ffd1061037e06f910a912b0c3c8498894a0d70c3c478909311bd40d683590351e2f035c1638f16a06b40d441e506d8222169a835c6d1112940d681a906a90a71d4442943c1861e0c4c1e048638ea2218a835c86d0ea30b9c00f801901d61d4281ac12b206a414e8798894a06b2e944424ef78d4a3bda3a8c0b3024906a60d48750a05f1af42e25029896e11d2810caff09a5406e7318eeaa023141c1ab8e78a01b149c337500b824646a2738d0351ce1400613685d29d6303647584ff3a2762932111c2230eed3ac6032848904da200675880f88e471b54537457d84f6473a1afc0650aa2102c7848801100615f4391835e9fd709ec5364f8d89760ec47c64a8f8262297a3ccc293213a0992319c05d1f6518ae7e183e4895744447e844a98c6618ac3cc445f8952117c2558a8e9fbf197c23a4fdd86f610aa4cdc99b1341162625f85889faf1984116442f805210ba38fc71f173d327e6068c9e83f334cc67081f91a953f1e6968d33053a34c240bc0d9102d247620b8fcc8fef100c3fb4797814a24743cb4fc5890a018c1fb80a7017e1c2c388875d0f8a41b27ddd12d14b939261dd8e489f6f03c4012806888470cbc7a991df223a10ac21184630c0e0f9a7dac47504ae05d273ec0391cfa3e327d7c13900fe00fc3784f7783ae3dda7cdc29504653e662498ee89f2f185c3774a77830614c41ab80290a1a29dc3dd85af21453e463db855c8fb300dc0a9c1d702a515663ec85589cf300b473c4f7983ae380a7bbc51d1fed3dd60eb803302a53dce0eb86228203012c08080749ee30dc479a80769edb031486b4f4f80720cc472c8e6c9e8b00d47ef4f418abe40a40344f3f869e01da75cc43b005a18de06286190c6d088e32b8222970f2e1c75c87209e7709ec17a479580ca09ec205855105ea1ddc3c98efd06bf0d7c5cf430b8d560c2a1c9c47d0c620e4c3ca875a9e6b447c1974f2f8a2a0c747f181489e5b014c0594f2180c23faa78fcf6908e93c5e08882b50e5d3c36249810a9e0f0ce41f983cc9e0b478c5534f0384de3b8690f82f49daf0ad4523ca4705e53b46137839298f731b43568c7a8ffb09ec3d887fc81e73cbc07945798a7215e275ecb871c9e459a2cbc0651fb90e7e2cb839e9d633bf47584ea788a628e2749c1111da1394624d8f4e885f14242174d638d4a0b9415644e589ca05a2001c5330b0e07ec00147bd9cce1d2472884e30f7933ce67a8c9306ae33ca652cd6306ae3292742c0d1008d398628b85c49c4b0ad45e94e17858a4882708cf4109a9381e1628a4c9bc71b1425d4aab856a2daa4e4c017003a02ca4d2c9c7056a26d21d3c0db22690d6e1d385eb06b51a4e3498b1291232aac4e34881910222421d1c3a3134e272416289a4934f0b0c16489a6984f1b0c6fa8c27097536466c68d910bd6363a68ccd191a69374e070804e99b713a49024a3b94763dd255cccdb16692aae31889be853f2ae44d482d1155908f614f81f7047a2aaa687c0e301be0ba2617c0dd1e0d309e2ca83cf073d309630b82169847102c2a88d9c8aef15e42bb865f1d4d303e6078e071b9217ac6e54c0f9b9a374c2f88dd683b7345c0ed8d4a981b06140c08d0e980345640114bb1824602d20f0c0250a0e0d5c21d831d03c2157a083c10701fe11d23c7c02721663a146f9462f9762204a314ce2920cd) (ReplayFast.packedGroup 6 0x11dc1318099041e09e4171845501a226941424279899e1154068828504f20bd43bd8ee710f237944f283fb13d509e613c826f1301115642189ee84c7133c1608455175a098c26a82e30f961df41798b7713c11156068828505e61dec7738de51c0a27fa142c0d1099e2e844eb4263899e2eb426a87cb0efa0bcc4cd408b8d8a1b2c364812305f6046c00a84cf02660d845d88217043210ac0458bcd096a0e6c1ed810723521da208dcbb105f6046c36282048237025c10b401597620bec09186c90d961b145cf811b026600545b186d9093e10ac1ef84b507363a7200ac12305f6005408d866b08aa3a144e0411b97621b145cf86cb024613741ef84b51401015613b8a28802b0b8c091801505f62ec456c86cb0d8a015409980e302361b4c10b821908560a140458263046207c435f411b82460bec404805515b20d8404d811b096230d4261849908f52026091913f05f6447c8ce81328237048c17d8ad906c201542588499098e046a24cc1330c4e126436c88091405126610c86ef09320a14346411b8582048c17d80550962046c5d38e850b56280c36c8af9178a452c5f7405582460bec36286cb15b20d8489f80551761046e091913f05f61b143658ad906c22ec408d80558dbe136c26e812f042e086404580551f3a1da60f681b680ab094404180af0ed2015479b408b9d1e022c5e6cb9f07bd2f260418e8e8237048c17d82c1013604cc25880e3174e3a1408d8a0300ba127c144810a974f274c35989de82373a1408d86d9140512c65718bcd17ad046e5e4811b096204443578bc5174e204c1fe8713017d2f26394872d1d9a1c4435780bf0d2a10145e2447b979230d45028bf3183a302c23d809d062e3e2a501cbc715f6280c61e914b17e130ee7278a5297f710242068bfa90133a144044c17886212ea5f5c019003e02ba5e6c9f1183a452c5d7499b93362f425bbcbdb17d62b4c5f88b7708f216225d0c9d913ba3dfc4f1499b97e227845698bf7174213044cd49d7979a2f4406889d698133f34767839b23512ff624e80731d9d2fe6202840d17f12e7e23483db09752b768e78adc86c3184c1b049e593ca10244f84015802a006c0574a0194020e6c0574a0180a2015426d8be893fb1374215436182460bec1b08461043206b40d7846d021604cc25a8469173e2ec21b0ccfb06c20bec10c8123026601ac8d1436182460bec67d8133043206b40d783611c5e01448d1436185f6085c1b086a513fa079415749fd86c21a9417d8217012e33ec88882fb042e025c215812302660b8c10c81ad035e3f0c5d883df073602bc0f8801523fa3a2c70e49ef97fa305c2048a0088ab2b8c5eb89f11836479c5bf436199fa048c17d8219035a33ec09981af1a1e3c345d882c10136020c10b8097085607c43b484b923fa1afc313836113de2ebc4f88c1917f20444205845493df27f44f989ef081a280625e8aca93fb03445738bfd17662f6c08884091d790d86421836118122bec5018bf1178e30ec1fe89e782223af21b0ce8513ce27f41b08a0099fb0bec10b86cd012e444267dc4db0246020c057805100aa2fa2664c8fd008e25025f4c6c908e92e7e36584dd07bd2bd639a802702892b6633382e8854f0a9c25d4a2d9d2a08b24d3c09b02490c761ab831c84ff09fc15e82351f3525c604183d71e5918e60168638853f0e8c14f48c385ca230a419c02f106503de24580f6914f022480548a58a223ae23fbc4bf0fed21fe0178f2e874b14341d248778596269a434c4bf10d120a625f8828821306c408448458a2239e2323c61b0c8d1eb618987ac81db03b442243dd896a0f72439c1ed21e121b60f99072811b02348f648679a7200822b3cf4700410c36261856680870c340214863890e3c623c2c75b0f09214e2428f0090a3029c8a2467187da19c2426c405234d1c0605387008f5b1eb40104847a432488a422c06f2419210e2018af4907f1c2c38880b70f8a24e2101c72f05e6114c101483d8222130415a8ad88d4f3c7417a84a50ef63b9c80144a78d4e129a41cd033028920de0d39154906b03c403448338a2a40ac0a444998932127c37745b587fe102c2da48319a6e346c0bf8d9c8c6b144431a4823a0e225c4202895e903734ec6d4820119cd20660158012901327f450286311405090612088f08ea3137467b427384e6232a268c48520023b5483243f1830e32521e3c49b0709008677b802110e50e9e06b80a507ee20247ae402180420f1a120c63111bd0086120802111090906068824085af238431888f484e718c446a402182620082120c83d025200861d383c7048221dc43f802104e6221408882c709a20ad489c86d5106109ce12083f1092a0b5c1e3887704e621fc1878311025604bc423881907f209ec26e837f070246e40d881af22510fc601083a70ea22112010c2d710ee21fc010888d014a044416383f908a900861d380110042007c00c83f1107e04ac45243f184e621dc12083c7074e0b0c137865705ea1ddc3cd8efd07e204ac87988f110a63ffc23b90ff11bd0fc61878311108a125409788191e7220cc3c643a785ae0f1c43b887f0022008400f801909060e9c1fb881b024e13643df87cb0efa208c1f8883f04de0bd2411c2c719f5206e1fb848309b21f2c3be882304f620d441b881a906b0ad42608ba5069a2c42411c8231da2))) (q (q (ReplayFast.packedGroup 6 0x8ce61f80270312086c39e87b70a16315c0a5800118b602e462181f118ce17c455a855d18a614ac0ca8e6a843f319461f80270312086c39d870918ae087c0a5800118b610cc218843708d211b42308607046e310c01f806901de08cc180813308560494049808f070a0be4736819509e2436a11bcc570c0e319461f8189043e409c119c14b03ae08ca10fc21f18ad08ce1d083bb1066318210fcc3f004e052c0008c5b043e0c0410c8179035a065410d8c6518a61cf43db84dd18c62ad4110c1f118cd087e01385e90c22319c287861318ca062410d873d0f6e181430b8c6918c614b4858421b8296075c0008c5b1be6144c2858c6b04fe31920a5c42918ae086c10b814b18ae184437682328437052c374847a842b10c410f414b885208dc2898c570002316c11082bd187e009c10d81ad18ca08540a5873d0f6e0c7c23dcc570852085a10dc221057a30fc0138429046e144c62b800118b6052c39e87b71d4a319410a821b063f17a423d42bd8852315c0008c5b0356084a110c221085208dc3138c57096e05e486886be850b298c62b422184420a1436c8233857a08dc1198a6e850b0884633800118b6315c214845518ca0c7c63185f1042a08dc28986ef0cd612642ad87d70e6a31741428e76863f10a46128c568443000462d8c570852115463286110dde172c3358499074208846308237063e1e2439d8bb7188d0c7e18f8c468443315c30884990b9608840008c5b0852085411b85130a420ee42e38c630b1a31a42f7855b14921f5a10ac5310a5a314c63481950c0a085224cc42918ae05e410a44558d1247f2214cc5700020c0462d4237846e315c3088c6b0002316c11b84310d0a1af451d4237846e0af61428c5c84ff10d421885190d0e192a11bcc6b18ae000462d83030d0a319c28784350862192432586ab0a3214943918c65046e31840178c6518ae000462d830314be11a42308a0b1be606ac0ca87330e761cf461f838518a6399c3c487090f6e0d5c29887bb00821e3c2178a8500d213442ae42378002316c0bc81890526040c61f4233886229b43188a668003000462b419d806201340ce90ca844310c4017833518c10006183823718d2317400082ed08a900060008c53046e31a485a8c3f0a8204fc1348435086611a423584610442163428185170a3e14846328c6b0d1a31841c2866d06ae2f42110c00118a608dc63490b5187e06140138c5d050a319c0a287390e761d943b687090c0a3bb46328429093217c46318971188600fc11085510465088615e8295086a10dc13f86cb044112660008c53046e31a485a8c3f004e06140a2873d0dfe143c24c84e30b6510a62348c5d050a0004629823718d242d461f81850c0a3bb46328027028a1cf437f873b0f12319c21884610d5a31ac2148499213e0e848c38c61070a0d5c5e74429886217c42d58c63085e318417ec3bb230d08de25a84690ba20bf408a8307085208dc72083df016908de183800118a608dc63286131dd908de23484b50ba20f9c6218429060e14b4720821918c617a430883c5046e160463344298ba2000462984b508d205e40cb819918ca14b424c85e90bde17ac6318c6709620f9c21442fd88d212d42e882fd07ce12c625b846b002a1b3a17ec4df187e061425885d10002314c25b846b0d9e0bf42da8c650c2643647d0897d1312175c4c645b589be30fc0c284b10a5a1264272c5e90431137e25885d10002314c25b90bf217a14f463281871f4225fa258c00118a606646328179032e14b424c85e90bde17ac6318c67085311a423084dd084e10a41dc8384893330fc01381c30e7a1edc28584310ab61574336834f06ae31ac63080391f9111ee2ae861706b2318a11bc1870a16317452286170c22318c1428c67028e1cf437f87b70b6a1572110cc5f05da09a4235846d18b2098414b823716d9087e1a7835706b231847e58c6282cf065c85d40018862059c0004005835e0862000c005043e3184017800102f6315c00a8c4300261b2c634421f8e7a1edc39d870902f610c401c822118c6087c63283750fe630fc1a78027008208ce41a8c46844300e42188e49077631948c3832f0a6231ac1a7866d0abd087e218833518ce00e429885f10aba156c1a7866d1f9231aa002c0050862059a000c4310002059e28a850f18c20cd4633400180021d0439a800582ce00ac623400198be08ec0bd8431000a1c9439980011ec205a463284df02ce00bc0138c6106ea30fa000c17b086200040208167038630fc28a8c6506ea3182002cc5d18be08ec235826908da0574132817b096e10d421b82ad0466316414b821f0442001427244558d96317a1b0c031086610dc04191f685f708e4435428583be0764633427988c212ea131c533008a046e90e85d8811714b4013818906b220e200acbb1002a022c365923281172ec400a836102460bec0458133082a136c3658c0881172ec400a834106c2048c89f82fb025e127404583d10c2e390413c8073070a1b2425990291cda48942928bc30d7e1bba045c49d17fa3a5c60440158d8a046c00a84cf02460bec5d881330116196c24f8263097611a414243db8c2e10aa142c6cb0db2425213cc46d1bc5098e25a8e9e8117048c89f811b05f600542678133223e2ec4160809b0d921b2c362808b0c2e1b4c5e684b507360f6c057805108ea) (ReplayFast.packedGroup 6 0x6cc2a0918a816302c43a48e6e97a311ac25d474980a202c2001c749000501e6026803100f1229e4538dbe86630d3c198411b8a66046c856467f805e2f42084c1090cfd0c060d68301043129162cc8bce948729142068a4297a3395476f4bcf83ca3e2233fc37b1772469403d867f1ba52f160f48eae97870dbc72e47358e6a070a5dbc60b1fb9095e5db8fe32021040612b847480f3040403c836906f23ed25dcc03121952eb62018bfa974f13a40b94ba183c6022604487da973f1ef4399814896fb075c8ba4b778a423ea25bac12b01692db651d89c492b325644814aff96e62b3c0af8a348133075c04c4af98062364a4acc95912b50bc616582f09497486c52549ff96fe011c5c8497381ae04444ff475993b216ac4f143af875e1d62483c95f120e011c4b944ed89da13ec2e34aed83ae085a56ccad90b5a16bc5ee4ad997ea16c45ec4ab583ee352a22ec35f08ba3ab241ec389107903b605680ec82db19a40b642f181b209ec11182f0950b39547be4a818cae09bc33a4a0b9416273a33bc40b0ced2996137868694c7195c1378e4294932c544a18161155120f680382ac8c6b0b1c41e4509805a18d222ac89113890c0e1818454863b142418e4a3f8bde28fa158c6a505610e9601383a48bbb00e472445db8bba176c2f080210a05139e8df84e690c7102c4314a3f83fa385251dc27b11f9098e1e2820104c5282e16489b093db26ac05389ec94071a947ac911123e90d1e334834687ab0f5423a4a0192f609b45cb46ed86220c4c37649ff858e1cba4f7c26d0d4f0b2c35349e596ea384a4f0c06304ee03e24ebc38917fd27261f589c92049272e21892071cc927267de84d687eb0fd45a2499b87c20082167c5ab059d263673185c69047127480245458a8a0992358c823161d15be2b7849b0d6110965c4842493031dd45be441188223be22a2c4750a8a2f8a4becf550bf125be3138e94922f05744b04911859230da210c6670d4a0b8c210490f835a066447fc66705ce3d9a47dc66705ce211e3fa86ce908b338477a8d4a843f087c67042b185ca0ac217dc2fb19b920d67f080b49067320464185f11909208e1358a248417026c105445388a6483a404c0a721311d7e20085f6859f10042fa42478b5646b20b0c48b04f60b2406c86571d620bd41678e430ee61ddc3b0879b1dfa091c8938ba3102e05842838f6d1f221d7a403c26f0ba51fd634c86ee8f5f1c4c40145538aa61ebc22e91268fe70e642cf47e188b23e923c7c09b10851db68b184268d0f120c343476994ca1f52392c40d19d11c7657690028dff29e476c87d48df73aec3ad46ed87ce00820e2c6f30e9a071213ec7af08ba09f2374c65b0d9d1a1e78887d489570b94352847108de11a425581248cf33b546fd462987f64232311c4851c2118464238e0080ab211c4a080551669183633c90f48b6b354468d81d91b0116ce65481d919410f7e188831307be00820edc1db0b66347c0ee8d108b67076c0ef91228b0335bc6a481d91a29158624184d28ab7149c7fb4557881a2a046fd453b881a2bfc6fd452b881a17e2154c2a91d120ab228ac40d080628fa289c60f205d143e0708556874735d40c28d1c859f0b24798429f87460a7c28782cf05aa2742287c9111395138e0e783d903a1137e88881248963194422c8f64893336ec07c447b85ca3fc2214c0890165108630286ce874b142c0c48df286eb13a4869431f892211d2128c25108e90be64b7853b08f211fc4b942bba0d20aec4d94271923628341388a94857b03c44114285880218a480f416d82da0992127ce290d5d08e624685fa846f23fc16288fa8467014c8254221859a0b144ea421f9a6608046c3421b8a4640f210ac2c9158d07860128636836316ac3fa876e82d3040c03d415b86e23dea0accc4b192210ec645414d886211a4230922523e200d41c340d3834e0562000cc57000231340f68001189a05343f080d3187e0004626814d188e00940bc818d033e068c6298c5b18ca010429881b118c20d5c41a87051cce05a411a823902b631620d8c0011c0631320a6cc6b000231340a68c5b033e41e20a6c0d3187e311c0128001189a10c4236846104d203c4085814d02f206340d18c5318ca010429885070cda0784630871d069e3d020a6c0d3187e03c40008c4d0862395c630843b121e06040c58c53122e3192069c001189a188c00081ed18990006623814d0056034c632850b042a000462d810318ae06ac180807b069e06c4629817f0a62086c39e87b709ca15720d8c2150002316c08181ab00f60c04069846908da1184870803506fe086421090bd0266093c092414d829a315c0008c5b042a040c02480d308c206ac180800b00f602cc3588218829b000462d8215009200d4142414b806a4892069c2150296075c0008c5b086206c41ba8c61005e1454623827f18d610ec0a6873b0f121bec422834f00f603bc0694215987e087c63182150172310a10acc3f042a315c39f8c5302fa10a4013821b0e7a1bfc39d8789043e318c0008c5b035a052c0eb84b7096a10d4219843108d20864306860118ce31a41ef859f0a1e0e945dc89c90ac231841d08806843f315c0008c5b0602085462b861500023a1c62d4215987e319410a8c65187e009c0c4821b0e7a1edc2858c57029608cc631821f18d214b42ae85eb0441)) (q (ReplayFast.packedGroup 6 0x139c4c983931329139e8df885510b2139c538445d933a2c44165845c88fb29a4391891906be1fa452f827b08fa18c4095894f1326195c72182c10b7d253e3f4891911ca297a48cca690fd2297c36d812b025e24644cf80d71fe63fac52f48e58afa29323f4c13114d119de31386ad12f919a616688e488bb1c8c245835f0c62298a1afca67025e04ac36f81310cd226741af89970e461aac22e86770b9645344cc46779d66265a22ec5ab1d6626621afc1311226297c246872304f6253c2a8840b06be117433b86ad0fd1253e334812b0dbe2672334ca8f025e1836526857d122513e63b9877b0eba3b9c85343b586ce0dcc23a434b9e1e1ae449584310926038c7ab866908ea0d2c78784f909ee37d43068023088e0ed465d46618cc236746d285ed1b4d198633085f10bde36a2330c6611b3d24ae249903e920f0acc50e47ed89261fb2448d0df03b5218e25b85391e8520fe249874320be45547cc420d8dae083241acbad107d198e3318beb10690836098820c84fb04a44e1420d8dba0834094827d138920fe5fc8c0707fe306217cc0931c8909f636e827d041a2d8a13ec20d04fa1b745b542df8146103441f8d1084fb1b7413e820d0656130481b87c50fd61efc05b82f90dc20b7c5929171154d0b7e8fa85d116ce1adc5a6427d841a0be4370812d12ee10343ab87bf0f8a02dc3f5827d129e2684495427d823247d44b185d1059d08361068b65041a04a406889c6841b04a410689c1012e4854106c2eb0252025c37084c101a2120c51c87c11d9a241c096889120de1f143f587c31dfa0c144e9869513760b7c43185ab04fa123c29586af12fe19b410689cb1aed274e09480d1120e26d2448c48314721f0476684c1112226d434a86af137616ac16f4907890628e43e287eb01a20be4370809702520bac8fa85d113760b3c16f48639372218c4e142f982620be2408cc3b14f1033606680cb0de518be096894285f31b7409482f916c604b417c80970c5e28244bd8485172d18be37084c11a710be609482f913820be4023809716910be617c80d113650be617c881101a218bc4f586e1140d18be241906314721f0c31789b8902304b461e42f993fe04a4096809705f2241c4e98b6323ba204458742f993fe04a409682f91a3a2d344e28b250c062a9a408c8111381347606889c711fa26fc54189b293ff04b418286e1012e0b74094864905f2368448389ff16c6477413a8d1d1b6d36860948b3b09aa1f0c3cd8d3901a2115447e8e09136535262d5824f20c934e64e28d39162534fe54b8725136934ee3018aa89a732a9c3928b66875f0ebc0ea4d238be2360a68fc06f22f1006e00d82298712008c155822910793476587903b1381344620680be98b723fc33dd1f5213a3d622bcc67b0af12cee25f8b3a978f270490a8b6293ff27fc4e64baf81a226d24e9cbc713a6011c5d742df85be2d2a61ec0d111f927ae6fd8a7f0f8618bc4f5433998b639c2154c0a50671006e00d82a89497281460e80471879262e525898a972f2e5c5808589184130069048c008e07121406b8703206d343e90984d499fb2d5c9168b428cf719ec7a646618bd636822fdc4650cc217ea122c305048933ee03185568553071c1544ce988623c9266ec9c91699211642281f89933100c64c4597a0f6165a5e0c7c9178101e60cd8078997b00d47b8415ba336056a5dfc99b208d1c9e3938bbe997710dc25d4b77877e2dda123c4c7048d088e06c8222939312fc4e4462f891e3e020f0d0550f1a38140f044539dba114c3174cb99a0e366421d8daa996705047fc8124993f3b242ef462f898218bc81c435d80ca0d7264cc4bf2041319604d8eca90c7102c032879b0f263bf41ae88629057011c59247e1817e393c38c44cda37e24d2244c4e92029121e2d780bd23b60eaa22fc0651fd90ce619c8487099a036c32b845f1f090d7e032848904f60d7a38fc26d01b20b0c38f435f88160bdc1af85510fc21dda262c4c518c9202e4158e4f1931114e229880a93e716b42d889f299330fe47604bbf977e3802631cc63166932467668c5c991747d47ac85d11ed51cbe2d68f1b0e5e129477d4c8385123d22635cf2b05ed12b63188b4684a71dc476684ac84a3094c12847e98fd217e210ac2c3042931a68e78ac6883f107c2b38c678bfa0f7a632c4c7168d318e4db80471655317626291d08933122c13d80d7093130266048c5c98c3023c8214255850601d2080c2550201317e1de842a863b00a418e4c5983d63162115c0c7045531766e48cbb06ae37024cdc3110626266a62dc00d045531660428f1498af07cc0418f9298a711b40854bef97de34ca626c1930a3a14f629e90d897834314422d0c7108905be0b8816f09d22f02625c0530246468a623c1031c8d2f8e68b8ca90312360a2bbcbe3195114f629e90b900b215da3b3c5410ecd310e0eb81d097c72f8c6c04c3f83ee013a61bc34f0855013e00a8dbe8097012c0274bef97de345a2bbc0570aed30d66a18d5f03f637325fcc40b17f130366068c9f1a7d303661a817d181a348a61acc9902f632ca605c0531fd130266048dc306b232e2604c35306aa32f25ffca31136101f603e8fe8863f10c418f4bfd8b323eaa5fdc5950e912fd61ab863897df05f46544be3817233825eec10501fa11d25eccf6902491d2675b84ba8367) (ReplayFast.packedGroup 6 0xf0600888b3116a47cc457431189de007c0108a8701be140400890f30c8a23741ed88db11b223242a88dd5056a3bdc45640dfa1e6037c18888c686272e3c00f90f309fa13bc2b3841f0b8d037e06f83118482007c10684fd09de43cc2e38567171d037e06f80111e4e2312127c12b0f59037e06f824f003e1b8c45c40df803e04ac06f424f89de43cc1d084fd0482171400f850100221914010830f0826230412785ab220a2a1c8dc81af1b55093e00888c5117a22dc8f988c084831b7c00fd0f300220084189824f0482007c18888c7118a22f445c863110d222dc3cf83c087b7004425688da862300841898311078246d4879824107be007c46e840307b6026c56543df8782104400f824107be2d1c3188483004228e409687c111363b348a3825f11590f7e1e08411002243cc010831308662474440824107b6120c1ef83e909a61f0c3cd87c11d9a387c3ad845310d222bc8fa889c88a722ac8fa88968867093c8798011101e0082208c01121e6093c37782410022238c00f88db21e600841898411123a2344440886888231784010401f8042007c1e043dba1e612f426088e684830044879824f0dde090400f80208483004487988df11da090428084ef0c8a0084187831311ae0f043cf8867119a0f6c18b8d9a8783004487986ef049f43cc1278433002223b4120820d0a0213bc322802109fa13dc20984110b8e0f042078df0886723c410680f50b5a16c4474841111ad0b5e879801105ae23ca127c20d09fa13bc87986e10b8e414c07a80110042104c1e08ef707d2103c12785ad11e623844598a610d2a0adc64887c0849f13048798011086623cc47088b305ae298434a824e8867004421988e3193e22d2219c4c10906134c3e08ecd0bbe489c4554413841a2e3a208c0210826266c0948bea842f0c1c0ed40df8042140418884ef0822198c71e40118db2004200fc41307be17f41e040118022037c41040118db6004200cc35319890046446801f012e2214008847f0faa1f2c38a840d01822214206801108fe12f400c85d11a1e15243ea87cb0e2a0c3c02e8b991776266a00cc885002211fc3ea87cb0e2a10345dd86ec8023221400f809721e621f4008889511cd004641484850faa1f143f587cb0e2a1f04766840d00220c3c2d580190a5617d42a485d10dda026c05f8633042d0066187831320fa189c357868f182d0046446849b10f6124424d821701be004400c8077003e0c3c032840b012e125c663831710f9085e465821711bd007e27e84ef003e171c189843303a31aec25d401f89ae1b7407a80df00422e3c2b383c1081e007c87d81d108a60acc41288b1115622bc2cb8e0488a7209c46088bf116e085e2cb8dfa83a3004400c8021171e0f042078077061e0c4c21984bb0d72085c654911911960194416401f971e0f041f48567062613f4219801f0976074406f86dd026603d418984330622358c10b84530d861bb404d811f0d8211dc59c44d7861e43ba229c8e9116223c42d6917e86bf2cec26b40df8032008418984330622007c06f80af07ce1b0c25d42dd9a7a37ea11fd0f50862138a096c4830df6379207ac0f5024e0b7207ac12d01ea29b2096c99101a20d7a07ac0f5122626441af823f025a114c2738a671c0a1efc05b8a5b14f22932273c43121ea2974271c6a51cf9114e1af829509c6299c3688f0f14de3eec31384c108a5138e163835f20da296a096ca5f025a0b7607a8912847f03d411f82dd0512244a16ec4e714be196c1af86d10db229bc7dd84c105c647d4489899114d61744071900304ca1efc0ae875312c2293211fca7b01ea244c4c880e3051208fc36c865b06be29ac3688a6f098218d438e8a5d058247d48c9876704c908fe07a891305120d7c36c823f14d629343b9877b081a0b3405180b71dce24e211fc2eb06be1b6424f80e3042e0bcc63682c1058e0b34876816d14a229648fa9193081a38ec1e98d8081eb17cc11f82e323ea464c2cc82dd05d603d421884e281eb03bc07a42dd8be608fc14a860d1ca60b722f9c72314be1fa42f98a5c8fd31c8c7fa45f386be121436b8a6f0be628e2391ca5d0e461fa43e5877d10aa3eec5e98a4c90ab1fa43e5877d05ea1b447f547e986be12147028a3909b237ec3f18a6714de0fdc34c86d3151a33a454447c78f8e28e2391ce0714b90b761af84cf067908fe1af84cf05ba03bc09982dd14b61c8c3f48a6f047e1a6416e8a5f14b609b406c835f090a03bc3bb877b0f363bf477380f91c0a299c21884491cfa3ad422586271c12392a3f4ca5f06be121451c8ba50f9629443b4c77d20011c8e16e8a5b06be1a946b18a57182e299c70287cb0efa08fe526900114bd04ee09b813b047d18360a1814110ae1a9415745f38f7e02dc8b88a4c85bb0b74175835f090a03bc09480f50be63fbc3068a71065629cc3018a4e8c1b0d7c195835f090a18346fc85890f7e02dc48a460d86be121453e8a8b0ed21b6454445f386be03444c99063132e123c7598f8120c2266216ec2eb01de03d421882dd2319139e096891288fb00dc2ad8c2d0a6911762f98e1c872711e425e8d4886bf1fa452f8a69025e0d7c09588f90c1a24621afc39306be0b8c2df435f94d21c8c48c835f0fd2297c09588e504f6265415a8c6b228d0e4e534872312320d7c3f48a5f04f61b7c095845d08fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72407a41cb839603d2047c08f01e905560eb81548427075c109420f841e03d227ec1d70b9513ee0eb85cc83a7075c0e944f98b8603d20a7c14f01e905460a880f489ef075c2e344f583ae1f6a0e3c1c701e913be0758f5689cf1d6c7ec9216812f1a642188fa105ce03ac04b84de868f10d427d869b0e9107d604b80f48103127c14480e30216196c2188f0f0fda07d43208081068e0c3c67444e3825e1bba26bc2b305ed134e0008c6d03b2313a25ec383083a1fd47c644ad944a28a4068897e895336cc3368dd0892f07746a644539b4a07746a942f983ba355a001ce670005004600882f888a300444314229802208a200dc011003502ae00880aa889700446004433802232ca20fc01118c110660088f1e882700445ec4411802220f21f7c01113ad0f7e008865c87b700447b443cb802230ba1e1c0111db50f0600887e4874f0044826439180223ec21c4c0111fc10cee0088f428627004431d431180223c4a187c0110d410bee008838885b7004471a42d98022383a16bc0110a05008e0088022856313c4900427d83ba353a13acb1116f216ac5b74273893e1a32130cc711e9631220a1c9f3028507d624890ef223a0d9c18f4199833214f20b6cc510975050e50385af13ed00760a1801d07de0fdc60c414387f210142068c12803b30a42018c14801f003c43a801d10e205b40fa8261028620ea130c01d10e207d4130863511250986369816c82870844093886b103e2e943698892803b05b40fa801d1126050c41d830b0db2223a12ac24f05e505b60b68231841621c20a1c14102860ac20b6c231112605b40fa8127103e2e94108886a82db07d441d82c704aa130415a871d02d9095644982318462090600e8870846308c40f081f5048220ec108812708a221ac1618686848303440fa42318da2223a0fac1f511050846333813f02860b9c075826683eb1b54105812f03ea207c449812b10763c5c438420b8d4a438a0fac00f10e9076e0fa81db01e9007634f90e2801f217c094801d002e20ec05780a30dae003c0f0820d01ea13fc0a0813d09e2224c2e385ad199d003e3758893041a03d400e8143002e217c007887120ae0b6416d886b107602bc051820b02be213c182821105f6337a105c141027a04fc6688cd503b2332a007c20d01ea217c0a0813d001e04fc00b82b7037e34bc6898d4b0422213c0af817b02fa21ac6ad82551945078610581e11385082e1058b3302da2d84097893f0db647545b3420b82da04c45b041e182da04ac5b0416d84ea2ccc12089c3046224fc0f08b5302da2d6c2188aa504162c8c3528f251696280c3f18b110ed21f2a105c275166609044e18231127e12140f08b5302da2d6c2188aa5058a3b5c5b486991e4a2d2c3f187cb04161df42e886d105ea3e843934241846224fc13a8b33154a09042be8b2316ce452c61c423182da2d6c55282751666049c4e182411646452c16b8b6883c307845888aa504ea2ccc05383f704e613e4800893e83c32a9413a8b3303c224fc093823083c312141e18aa504ea2ccc05383f709b21f2c38a86fd017e2cfc0318a2703c208c633489c283c305b45ad848f04ea2ccc2188aa501d60b9c7ab89e51d3208c48fa82c5164505b65528275166638143e5877d02da0984093893f03c22c8c162900116221a8c173844d0ba2082a0f0c16d0d5207845a9827516660984093893f09f613ac70287cb0e2a1df421c8aa520022c441708f5901360fdc37e80bf167e09f403186d1144e193474a42619c0a1efc05b8311154905b60f08b53061e2a9413a8b331c0a1f2c3be8127127e400458880eb0e2a029c1fb86fd017e0b9c59f806313ca289c11882c5164647d435285e704fa0a1c0b64231954a09d459987cb0efa049c49f900116220b9c33380eb05ea082c134827b0ba209845b391f509ea08c4516430f954a09d459989c3059a397a0f0c1e104ea2ccc18789c3024e24fc70287cb0efa2a942679001162223ec36891f516d23894591430f9c0a1efc05b830f1549078670287bf016e2a940f0831193860c3e12089a1164507862e88e050f961df4552827516662224093893f2002082c58882c1058a03ac5918125015a03ac09286a50556464c729822501260782105c7cb0efa1efc3a9900105ea2c4413480eb05ce23fc092815d04150b46274905c84fb09d42678667108e17445b38b33127e12144458887074e0fdc4e184d901d61efc3e181250eba1e6c04d87991e0e0f341e584b102f22cfc19b833b0722449c3d584b309522d6a13ac27504f909ce09389c304822c8c08882d11f72169c05b8b5b0f7e1f8c751827284eb1b7413a42d7824e270c224827581a22d9a139cb3f18062d2a127c7730ef602dc7738ea70239090655280a30232210c5a541e1802205047fc40df824e2702010cb4516aa011c4de401f81b209d40f04011a1e6007c008830f237a112a00fc01f0042037c120841918cd090606f831309de43cc27e80970b89037e00f80110042090406f8575082a093a06fc0df21e60044120801f0ace1404277864500422a1c18882d7119e234446a85ab04e63bdc6ec82b511550b5e00f8567048243cc0088311061e3bdc16b88f711ce23d42a8831707fa13746f342d781be004418783c1056a0b5c2d58f0b1b8a0c5c47142d78a02004427790f30c8a0c3c47082d71b8d) (ReplayFast.packedGroup 6 0x13ac40785f3189d036e11f80da845f08bc0958aa2845f049c48d823f15321a942b38d6308f62a542e7822f04da305c87c8aa115520ae486e4255847e246c0938a9913461f8c16f87bf016e485c12a409781762a746fc87cb0efa1f0476687bf016e08fc54c8e1f1dca2aa44d1843f01d6025c55087d1022e0b0418cc78f0249045e11f8df90f961df454c8715080641dc17a40bb822e02ec54d4117847e102475180650f7e1f2c05b877d0e2a07d425880bf07d6268c04d8a95087e3d6454b40bb83ea02ec7598aa0817708fc70287c10f9638ac3be8091087a0fac18a8a95012a003c70287bf0f9602dc38a84b1134611647ac82e10632045c04d8aa7044a02f405d849b1cf60fa480e44599c0a1f2c3be8a9703ea10fe11f8a99024e246c24284d704f62a9c36c86d103c21d1c55442df9236116416f84af0fc61f043b88403097e10fc18a83a8887f044454b84af0fc61f047158771080612fc0528a9f21ea2a84763843f15360eb431385a11c3a2aa478285ab0ade078222cc7e30f821dc4430885d05be12bc0868459005a37f216fc23f15321f8c3df80b71bfe095654a823f1532095416f44598bca1c5a18cc459047e2a6413d848506322a743148a951eb21ab43e1879b0ce619442ef81f48d5b38147518aa11d662a6a314c23f090a03bc3c286ad100a1df41f54319847e121407784bf0632135454a87c30f361e1222cc0d113450c6611f8f5901362a6413d84bf0c5237e420187bf10821d7422c831904be2a7a356c23f090a03bc3c288031dce07d443c8403153918a60f08485080212fc7ac809b204112c611f8a9901b63b9454b445b890a03ac3b4812487d72a6413682f505820b0c2df8a96847f08fc09489a2847f034436e8aa681b72a640688aa704aa2a5416580db1e360faa06dc0db15320b2c3bd87dd157e11e448d823f1541110617185be84ab09541f5c6d115510b7e3df80b707d61cc44d082de87d71efc3a991f505c6464c2e881bd04120b7e0688aa684ab133c08a824f03c21034355875704aa133c08a824f03c21f2c38a8ae484ab0b7c3e287eb04aa2aa454b91f50ba21adc3cc42df881a003c6fd8e050eae21e44a18b5f01022daa12ac40d058e044431a86251552250c4d082df170e038c05b805d04d21efc7868efe849f1b4c1f5844108b6095436983eb0882093c185914b0961093e36c830b162604645a680a3061602a45aa82cd242e093c05b89110f7e28a429786291282208c5a042558da60fac220830b04aa0ad435686d904be47d408c8c1f16aa174466e46ad861612c636c8b2484ab1b4c1f5844104aa116e1858bbc8883110436c89c488831b4c1f584410bc2268c6f287cb0efa1f04766866b0982116c8fa89b51dba162c37d8b6c88831b4c1f5866b05d626f422086a51346116c17191f5084220342fe84b088b737943e5877d100e26ca220c6d307d637943e5877d0f823b3433584c1136a3b7437d8a3b0b16268a1f5c9c70db23b4a1e4c79f08062d3a08ecd3b169d02a61c683eb059a02a4220811d1272116c1e444b187ee25ac0538d9f0f7e362c6c086ad0eba0bb42588a1481e703cc17a443381d60b847ac82ad055601241128432909f04ac4f445fb8cb617ea154c3f305511fd684581da85070a0c3fa43a7801e0e9a2b3c2110acd211e0178ede8fd304fc3f4483d806e315a0cdc19b188d0bc65ce82f0890f1014243472f85721cba20fc093083d1046904841090770ffc3f045b38b663252416c00118da077463b428f844a0a3a414cbff14624392413c69504f631ac62e482580b6008a410ca1f1452242c50d81611419207e627880f98da077c63b47f585122cd23f6cd9f03be346a3f4c08300a6008a3d2cc75097515162308c52834b06947ba444f81c60a2432f849f0a8909ce32f8272873f0f3c1cf4077806201da220c0b70f7e1cb43d29177089e11023f2cd750bd635e23edc28b04e508ae075822a8fab0c3c36747ad8746062468a44fb9cc6148427d477f8efe2c823d5c20716591e7e1fb840919f9189624286248f33046454e40c98192008a3b4c09b19311d9e72c8b188ec71b4c0f0475b8dfa2ca2391c479090a24ea37dc6271e1e1152376c69f0559074e2cc81d28dd7148c27b44979afa125c6c746e38bf2421c26c46a987be0c7a32ccec5087912f624889ca84ab0b34051825481eb127c13987ff0cb1025e04b80f483af075c25e41cf83ae073a158c1d7056111f60eb847c847f075c11f408983ae0222350c1d711211a6e8e380f48023004407a4229845203d200dc01b01e919a68ac80f48897112c07a420d841a03d2331c1d71f4d19760eb8cda883f107c07a464d83ae439a276c1d709d9104620880f48c8b075c4c640fb83ae03ea1bac1d706e9156e0eb855a8c77075c775463383ae437a318c1d7203518360eb8f8c8be7075c7fb45e783ae30922efc1d71185166e0eb859a8b9f075c52b432383ae0c8a2e6c1d7186516fe0eb85be8b97479407a45c783ae1d8a0abc1d702ad170e0eb90ce8b7b075c72d45b183ae3e1a2d3c1d70b9d15d60eb8fe4839b075c0e6456783ae394a29ec1d71d5d140e0eb8e3885b30b6407a45018b7a03d20f9c1f301e907be0f780f483d307a407a41ed83da03d20f8c1f101e907ae0f580f48127024c07a41e383c603d20f3c1e701e907960f280f48393)) (q (ReplayFast.packedGroup 6 0x16f211fc08f004506a62348461035221cc0f68f73070906a6809803705aa04f425b84b5086a11a423081a9070a0e0458585710a3a0e440c985f303d2167c11f902707ae2dd211fc08f02a506a616a8461035208fc09e9013006e10dc047802322f6470413084b70d7e10c463b8c7b16bd08fe564823e85ab04f421b846103ea00dc3ec85f30a3a45ec16a42eba026402409482448317062c1f8424f8bde093a122c20d060e0b7c02f830502620cfc842858109a6078417b824509fa0ef474085b50bde1b0c127cd5705d6361a122c307041a1b9c35d85c123f600c4122824f09590bde73182f70c890cfe26983378a2e398c31882f78b921aec74042eb83b23482152c2a51d010b7e18381da85ab024401142a989d617ca12fc51503c2101451e4075809601d20a9c46d08d210dc412400d82a605540068e8284ab2ad46be424f994e062c64a4205812e0aec4da82d5160505ae2c4809680ef019441d405f8dc21b6403b805f0dbe2cc202fc077166a017c5828205136e03ac09389330cce0b9c3698125166e026c6f287cb0e2a05ac2f086cf097224743ad416b80ee017c5828b35040a26dc07582e7024a199c09389e5049e17443678e1b1f06099c149816b1fd1093e03b8b2d07ee2cd4267805f160a08144db86d3166e37943df875d01d60b9c092809b0cce049c49980971f8a193c1e689c9143e2ca419b8b2b0ae212cc20e8b2f157219247b78c8f062a02540fa8b9b03ad081603b80970cce1b4c59b84c11bca1efc05b89a1162e1a9412f87aa80bf01dc59a8483012e017c4db8a79016e1efc369897880bf01dc59a8657046a120c26485e9024e24cc39380d920c62ca41028b2b080612fc3f187f710a62d744208df70f7e1f04283862700be1dc472c8b2f085a10ec3d98e27067d081603b893320c62ca47598b2f15061b4c59b416187823cf4011414f96ae0ad458e412d85da362a00fc0d905ea298c3b987770ef61d843cd8efd1dce090c33a8a390a0e007a08bd001012d036e3208f0e81770b7c0ed408d811a41140ed40778dbe04b4175813300ee1a9409686d905d6003c23d80bb022e159c7d08421044e0a4c12480930bfe0f0c219814e817701dc36f80bb052a04b449e86d916c617a40b08b0e80ef02ec36c86df16c604b449e827b0da62d9406d8b21056a08141278b3d0e3e2c3c49e8b3d00ca03ac173812504aa012403b425587d632da127c0bb0dbe04b449e86d316421b647598b65056a2d8c4138b58840b02ec36f8b49012e1b7c05d86d316ca131c096893d16421b645b1827b058a162c35987770c4e405c3c98efd1cb22cf41ff835c825b1b7c05d812713821b645b18bc70da62d940968b3d180648b45ac91dd15de2d4405284e7161e08143e78b20840b451c3c5809c825b1b7c05d81270db22f1c3698b6513821dfc05d86df13821b645b186a5040a2d441548b0f08420b8c04b80b51521035e06b827b2276025a06dc93d1382452459040bb8176049c06d812d0db2115a117c2b905662c9a096c0db0176049c175800f01d60b9c092812d1ac611ec36c856723ea097c2108227052609242ff8429078601240a7c14f036904b636c86d3025a0f2459380db04d22dac43c87cb0efa216c04b412d8176036c1348127025a1b6411783eb0f8d08be2428483128104b605d812701b609a4498852f0f961df41a880bb05ce0f6206dc0bb024e036c117824f14721f2c3be86d904aa24c4592827b025a0bda12ac25507d70b1404b412d81b608bc15a80bb024e24c412a82b9058204b458183d981d6049404d81f510862c6a096c12d20c6189c3b3916c84ab08bc05d8127049e28e43e5877d01b6095415a89310db23cec5924255845e02ec0938a47049f121424186d9128108be36980bb045e0b9c07581250136049c4a1848507922ce2117cb150176049c4a184850792136405d81271286036c59382c3036709b478840db8176049c2f482950da61b6408b80db14922daa0b0c161012d036e36986a50176358c17280db0862305c1ec85fb1fa2169c0fa9168822f0b946b1866704be06ca06dc0bb0db20b946b184c10da617a439184d50f961df406d822f1fa217842ff811703673d6462d8e330851045e04b8d63052a0bac393811710422f140d9422f8f861e6c36c82eb0ca2199c393822f0f961df42e98096845f2c4c7ff8b0c822f192448886931af5036e36c8d6305d6108439382f70572079205dc4cf049d025e05d820d1532036c551809703ea2a7412a800f0126023c077813307b637e43e5877d090a100c25f9021013604947ac82c11dc62a5204bc00f01760834049808f01b62a8c0fa8a9d04aa03bc09983db1bf21f2c38a877d0f863bf42428403097e2a6454b845f2042030454d809b00c6049450682c1022e0bd45d1827b152a2a9c4b7809681b704ac4d180db153a133c023822e85e31c2c494870c81b707d405dc0db134604ac05d40db81b62a6409880ba81b702ec06d82b90daa2aa211fc4d3202620b206dc0bb01b62a5c097844112362a54178822f8db62a9a06dc2b312e604bc48d40bb954608fc54c80bb1346036c54b811105660b1c31a82030ec62aa205dcaa3045e049c48d83eb153a116405d8aa10c4e3bbc54d85971d450fae11f81271236121454c822f152e0acc25f85a305820b0c22d8a9485bf40240428c4309ea) (ReplayFast.packedGroup 6 0xedc35d816c808b07d410b86bb0089013e2068248808b0b7c18383b702da07d2020c2551a6500be83f8d82804b0b9420940058d4a2f4477940039b0a0c1c0228cbf000a00940178d451b66060402080031bae29146b081ed1a4e013c6e8807919de00546df81f70476058c57a874080f32e7c05c8dc50bba372a002c0031bae00143008e86800b011465f80051a4e000c6eb8a451ac200bc6a28dd1004a013e0c183a50e66399c3de87bb187e33ba002c19f000901160018dd70c0a000c6eb8a451ac200bc6a28aed03da349c0228219035e06ac6e885310a16013c6df801509c233ba027cdb31a4e07dc11d90af02c901160018dd702f205fc10c86011ba100be183802f008a000c6eb90b5197e181c1ae897119de00fc6938eed1ba20e9439d87090b3206546d98179011e07d404985891a123edc1a7835708463712022c02f0006375c85a8cbf0a82372c05c8cef179239ac0ca820f1b6607d4093812b057a3422017c307004b000c6eb860515d9000e001804f004a36140c68424804b35146c28079197e013c0228dcb005e000c64280b919de0c1c1098ba11a12067c6b080251b6603c408d4079809e3dcc001404f800607b46c240459b0a000c022846b03c5011601780031ac214040cf81a1034606346d98cbf1ba2351402081fb008a42b43a28709009e37141ab8fb71a11013e7bc8002808b07b4001402f82f2000c6c28307000b084c0f640039a4e00bc0278003000a32fc0248179190a2ee46e8817f030e01146a24005831205f404440039b0a001465f804f005e349c642846b041a01e40f287330e7a35843db80031a8a1cfc6058dd10a1614b47208195041e022c2af866b095237640848f970d724642084c3e92255022e1a783571b8a0eec01c832f233a10aa002c04f0c2e013c183800501163742002c6150009022e5768d270a1600bc0458db3060e051c3998e670432065c6a280031d22229c6b0408b860e06ac2728d271a1200ac1838429009e05a41a7837b1ba2142c2968838811336146e8873f1a89013e0448dd1009e32fc02f85a71b0902266e585ef0491013e0178d2700ba009c6c2808901161cfc0848d451b6630340a28d27005e1ccc7338e91009d022e6e585d11ba2303c285808a8213361430983008113372c6c28167021200bc64280888213349c017873f1a8a05f40138d61023604246d981ad0849046e0fd90ad0e8a1c242c3804100d20fcc205811a82cf349c0138dcb0ba23744607850b0a5a06241ac855d0e6a1f5a017c02f1b0904260788d0880f30e940a48dd10bba3712022c0791b6500be6778d27190a16e465f803104c607946b0874b0e9a395437a81671b96185c08480451a8a067437b80791ba20dc46d9850b1b8a061c0178df2821305e40cb83e2808b3214022817b02fe36cc0848dd082cf098c67781e51ac21d2c3a787b903fa161c2dc8cbf078a28fc6e882eb0bd217640b385331a890bae2dc8cbf04c607946b08cef0e961d3c3dc8a3f0b4e3742131c5d10b7232fc1838cef042616ec0bc8197035e372c6078d4504c615fc2c382ea8b7716e465f8cef1a4e170c1098dd102f2065c2858d450b7a193465e85ba8b7b05e46778d451a4e0eec2ddcdc5005e004a2dcc05d19de349c65f80b91b9616e40f28d610e961d3472a83a51ba217744238dc48b7332fc67783070172179c6e545a7835e168e18382188b3f05e4280c3071c8111ae18385e682d306ac0b44425860e084a1f1c0451a890bae5e78d6083b30b94236846b0bbe04920a0c43509a605042c982d682db134c25d4021804216ec17585010b2616e4731816d15da134a0b6c4690b1a20f40d484248043404c0b681d90256163c2c6859107c61b9426785bb0042166e1fc824882db05b428041d98b761644280858d0b7213ac0ec8fcd0be600740b6c5910b26163c0b689471cc50766809859b0b7616e42c7859109d614042c9883505ee05b40ec80008b3716ec2dc858f0b2220d464084ba87c72f341f145998c0e08622cbcac1159a2bdc4928ab1174a2bca2c5c5e30fe510ce3d68432872300c404183908b130ec41cf453f8bb60e247ad43138a7e0c4a27fc4f109fe171420145818ff22d32232c4651f9d15be00a8cf883bf341c68181df19fd13de2c984f68acf19840f04515962e0adc59b40198032330c6ed83571bbd006600c8cc106b2377200cc3550031141e04284f489cf0214281860c89b331dc63a85eb18f1135e31e864305ad0556275815489ab35440ee8d808963077468040b1810602c222fc45b08a607742f88d5088b7348c6c044599b1236ac0ee8d5888832e9c0aa443f94860fe40f0443d903e13d21fbc3f717e500ce0198b7c83ab075470c9018846f08dc480443b945e243451b8a110baa2612219ccb5194e325a139c28904e510a60d58212884310c4437441d86221b3a1cec6cf089a3f5a124c05f03c10036124818f00190d2e1ce8c16853f190c31e834b05ad0166160844d053d015e02c80571fbe467a201c13d0282076a1ffc7ed1b010fde06889e287e300dc33143d98d3e166a1e6ce631d021d221e4c40301821c443e287e285a3017c16843c38fea16642c681da87230124011401f84f6120c164801e86bb063410c4351861200b418e8faf0f010cfe2188334835306a4182c4311f7e3de40fa42d588620cd441642618326))) (q (q (ReplayFast.packedGroup 6 0x19ac25645f193961af48c141d9803e2ddc0ec8515077a27f22bcc609006215e46c945ef9b0217b46c3418590da2fbc5f190cd0d1235bc65481851a2d108e21185ab07e5179e1ab8d7e8af341d424e8031025e145c2bc81a11d5646dc35d83cb0a7115e683a849d0af2003c06e83908bcb2e640d045e3884a07c22f0cd811b060d4c6bf41d98c1207622efc5eb1b0509f66bf827d1b31176e0b38205092d14561c18c09003d08be11785148bb3198412445d58e6e211a0e8c1db011a07422e3c69f0b8d11760ed881f0b8d0fee70287c10ee20fec43483170c4e1172000c001190e0a6464045cf80de007a1c9c6910c5a0e4a123c2b50d2a0b1412382488b9b3c447b141cd8682007a0e5c1cd03aa072c51145c580be06822e1ce51003d09562d68254892b125400f45c187d20ff40f14597892a0dfa08ec11d0b2d08de08e82368877047421d43f7823a0fda28ac11d0a29016608e80588b7b0474631428f823a0a3a2ddc11d0c21015608e80548b7304747cb44e3823a138a0ebc11d03ad09d608e82748b67047439345a7823a1d622ccc11d15fd162608e8ad88b0f047447d4575823a22ea2afc11d1469157608e8b788a830474595453f823a2762299c11d17b514c608e8bd68a5f04745f24527823a2f7a285c11d165913be08e895289cb04744ed44e1823a2f82266c11d16e1132e08e8be6896304745f944a9823a2fb223ec11d17ed11ae08e8a1e887304744c2442b823a28ca214c11d146d108e08e895087e704744ab43e3823a25521e2c11d12190e9608e8b1685270474149438f823a2cda1aec11d165d0d3608e8932868f047456a433d823a2842195c11d15990c8e08e8ace860f04745564301823a247a17fc11d13bd0bbe08e89dc85d704744e842e9823a26a216fc11d13c50b7608e89b6859f04744804291823a0a4215ec11d17e10aa608e8b72851b04745008bf684c715d412442558572000a11fcf7703b506360c6823b8706007a10cc073003d085e1ca81e39f9a007a0ecc60f1811036e28e82d681030474569401f8492076400f82190d4a085c11d8b3d010219a411f80da8103078c10b823b167a020413682c10cf20bd210bc21701b5086610c8b18848b023c11fc0930a76082e04d841283b3086410588a8803f007c09380da803f007c36881e301020764136893483b3007c36d8b3d03c607644ae84c105720d320ecc01f03c61b6c59e81d905722d0a0ecc2dd03c5007e06d811d0bd204ac00f82e503b20c8c377401f83c604ac59e808104322ea44a4801f157508ee09580da8433036c10c812b1679086610c81e301b60204161812714ca10344ad81b383663d8a10cc6d11686078c04082c309820ad438e40db81b626e2104cd630d4a07642e340db83c6036c0408209167a04bc36d895b23ce2482104c08104122a6c26587248413078c04082cb14ca0912040c081160d036e0f1808101b62cf46fd87bf016e27bc557815d859a29d206dc1e301021b6c06d815d17522dec088826d1e39057612a81e281b7078c040829501b609ec2be815d05ea088c557415d83c6036c2be808105962aba06dc6db03c602045bd826d15b902060f1808101b605741858b3d025e133406d808102ba0c2c59e812f022a19ac10489490f9e2562104c0db02ba078c2be8a9a82bb26e40958218823316ac00140db81b608ec36d884e81b7036c36d8b4081b702040f18b3d047e18d458c86a523ea0b8c15685d1037a036c0f1852f0f7e1d4c1048a9a81b72cf449a8667010247d42e882e30d4a0aac11382ad04160a248d7815d0a7e036c08c81e30bd22eb41af87bf0f8a1d4c3f582cf12c22b5a11fc11d01021aac2f486ee810304745a186d504320cf45a186d5047e020212ac25522722aea12ac57d03c508fe11d80a31535020610c8b3d047e08644dc80e30cce078c59e80d104aa304404082891c0a1efc05b8753013a2eac8fa82e30ba2099448b8ade84ab2cf406882458da22d0211fc90312ba0344368895a8103234c6028081182108ee10c89b8826704740994219824e24d459e8ecb013614ea0b2c469096a321c0b28c72842f049c49a421384f6390a106c2b70005078e08e8b2883bb0ad4177876e839f024c11f41a3823a2bb20d0c11d0ddd03b608e813303ea03b42938421091e13bc1d38fa122263b2a076d1c101d6149c09e8e4d0c92192c20f80ed068d067e08e8b34832b04740ca419d81b220720cac29318b500be0178d32831b16d484283590b65060e0e781da830304745078a19056a28420bfc11d166105f608e8b0482f70474146416d81e2340a0b4c4391a0644640628d6b1c9a403402f86e5173103360ed80370006352c03f8139195200fc04d80691a0644640668fb70e9a35bc8aa818f0b9a07e48644167823a0ba20b2c01507c1058e1c68808823b0bfc08e415581163382098c08502530aa4621411d825204c408e41298b7e083208ec129041a047436b8155060e3de42ad847d22322d620aacb21056e2d9208ec6d7041a047418381291ef2404c2ad847d049216b400182b719722c7a094c129060e08341228ea90d410476317838f164e1214195811c828f263c03189088237046c681414599620774650411b8962341a084c155039d022e67381dd19b102266528d64803f195c00f4079877a076a022c04503ea017c57681f503b6) (ReplayFast.packedGroup 6 0xa420f812f211201a400d91871c3a017c07a802a803700a400b80351e6a01b400781cf086e03f420f836706e601cc78784450c7a006c27990ed02ea08b436484108037005c01a8f35088a003c014806d039e10dc07e8168802f01a401a801b1cda149400b401b80d2422401a811b0a4a3d4c31f844302b60d9c00d829300aa017c0f085a31c6d006e014808f00de1b540078023086204cc75f8419001e00a433386c90cca006c562411b80d211248ef80bb80be00aa045c24d049501a67a280690295011636a8132806714d47df40298066021403d8029087a0764019c02900f6076c34c81d08063114c6c14029a01200a40188033008900fe0ab81a9003e12dc6388c7306a61e92018c0290062026403d81c3006600a603d805f0116046c05d8029007e145c29084dd03ad00a605d808b005102ee045807b0175046e045805f00f6046c0a28029201200fc2908517031a317c5ca849d1ac604ca0a2c08b00f6076c40f85c70237022c03d811b0d3a1aec0c1411b8116017c03d86a11d52046c0228517007d046e045805f001a01ec754804509a647ec3268375007e00e40c68c5f172a12740998c271f4205dc10d8c9d120e11aa045c07b001a046c56483f100be07e40a2808b105a00dc04c808709ba309c3b6408b830a02e404541f98a4600fa08dc1d920263ddc7bc855b0d7e40c426e807b08b20034229814500be1aac015866b02362fd413e41d9810a0f6480981d083af40240c6407d8706007c0eb81d900fa32b20ecc35306b232aa0ebc383003e367465783551b2d07462ad86be8387134c35d8df4837b0eec736419b88da04920c5c40b0491061e159800c828305045a8418589aa367a0b6c415003d05a618883b4829b262c4c380d114810506124840107e904fe27085d7064504e624e801e820b0fdc23e40cd9a323632062c1db0b1e164427984eb028212ea061c43303160e8c6574019803208ea058c3c7003d020e4c782b5130501fe0bf834d0c4a0b7203ecd9506ae367203dc05f0345008617191f5148a464a006c05f03460034010833508620efc27d800d00422ddc19a80698d7a3962020c385003d00a680480448043008428a800d0a2e00a40068c6d05ed00a6304800c804300340148d7f0c1e00340208d831a2e32a45f183bd09fa00842e4851f1b12095c6814041877a145c305803f8b92008427e4029a026003604180bb006e31b401484e7001900a605d8c6d00820984058807b003e35fc0018d830a0a32a401b808307e225c41d0841b1b0e01f421781d70a5a1e243358558801b352c09c8ca9016235fc0148309017631b4020826100f6007c6c180370106100c670803f00fe00341d0841b085e1e0437880c30122075c73d83c6801b352c670807f195200fc09c80b1017631b402082610106193408d813f001a05e4220400d995200fc6a580b11afe00a418480bb18da0104130807b1b0603340348351020a03140068d6a827f32a46bf80290612360c38287070de21e0c0b4831c81633de405d40418a0e02ec0588f791b0634cc0018ca90176020c6bf807b14ee007c0fc804107e2103c5d840b19eee02ea041c577010602c440f813e81633ddc058413f89ea076a082c16d1add02c67bc851480fb177c6c3407b9952179c6c1407587120f9a017ca1b04e209242358a2112161344512402b8342005e34c86be8017002c3048517002e00ac17b85170c12178c43681f5011e07ac73286bd0dca07447a785370af644142bc8e228057178c63640178016182428b85e310da005c1de8c5f0bba2edc1a7818518da345c6bf82f71cca21fc35e9118802f002c30485170bc631b46c082f703ea097c41a818506fa0dac03a400b8016178c00b802b03ea02446368d4b0a063a02015c5e318b2352a00bc01700be002c2f1818503b200ac1de813f08c2127424d8133184e161c80485bb0522356a015c5e30aee145404183bf0072026412f81eb1abd005e02f85e30256136c26e802b03b215dc232913d002e02c2015c12f1ea201ec1a280170b2e3eb41df802e802f11a4218833506fd002e2f1886d037a01f4018802b08c2136c0828af91ea2002c03d8133002e126c1bc8413029a17f471086c5079905360d086cb008a38840e8402b8bc600ac5bb814d003e183c2f0414d80fa00ac03d812f16ee007c2f18c5f0bc100ae03e85e300560ef430784dd06d231b403ac0311cc605d403a865b034101d635d800f23f613e4188402b80be00ac1a08fad06fe0efc0a6802f9e9e1af4732402b8bc621b4015802f00be01f401881bd030e0efc0fa837f09a616d4237843f025e01d20c3c5e310da017c03e81bd030e04bc7a8800b068a165c7d6814d03a239920c3c5e3003a36020bacbdd00e901f60ec85e310da00ac01781bd18da01f426d849d091e04cc19a8515077a183c21385e50d7a1aec613911909763e8450983d1108901f60ec813f0aee1194767807c827f0ef430784dd1f6617c419a402b837a178c6368d831cc600ac0ec8175027e11c47af8387077e0cd4290860f205e460a0bac1d90bc6061463684db093612742478133066a14541de860f0342309c6b186bd0b0e44645e08a12827f0764731813f1e520d141c284750a420c42015c86d0bc6345c681802b18da066c0268d6f1ea2061c0778105024e03f409781c302ea1ce411a87650502)) (q (ReplayFast.packedGroup 6 0x17c1384173a3ea001a05cc4010491002e0b980b8800f001c50e800b074a03bc1228b210492103409980d5890a09dc7b185cd0f861f2c1608efd0e2a27847fd80d5134d028604d8cfb0491001e00381f501422c6a003c00b04920914590853b00520bac0038ac70136028c76589d485d7002c1248245164237ec3e287eb0f961df43e08ecd081a001c26090eb0ba20bac12485ad05723c6c35a82c10d1e1132175c245001609245908dfb0f8a1fac20690eb0ba216b4242800705d608bc39542eb9642002c347844d1f420b0487482ea814302841d2830b00ae09140038287014203d43ff86270da209240058b21090a455c3e287eb0f823b343df80b7097e2c9c2d586b70d5e174404b868f02ba3e844da4007800e2c0a185c0071606002c1228b21049201942ab809b01de3b2c09942458db60282076c5ab0491001e1858007048a0e92003c2490016001c1d240a1874a0d4405080ec86a7024c047820b15950d4618580ed81da2c0a185c3a5048a04ac4da40a18492091426780a1001503b6592824901da1b541a940ed874a0c2c005827b091603b41a88bb513aa011c8ab87cb0efa0d62076c35516421b54124830b17960d5459082490daa0d441d2800b04f603b463489d486b31c845634355899e0d4e00580ef02660d4602f8353068a0d421a9cb1b001604ac59084850ed23b2a00bc229002e007a185c6ab06a60c2c1ac80ed074a002c1b1835517650d8e1ac84cf10550d661a989b481db0d4c07689b486ab15f455e42f1880a0b34178916686170c2c59041618cce0582076c3a5001607d415c80ed00ba126459243538bd21aac1a8c12b03410c961ca8324869f0d3c3878c651ff50d3e3cd8efd0aa5002e498800b025e2c8219dc6130b45002e498833b069e0174005842506a1002e1a7805d00160d460fa83c91635002e3ec822f00161a821a7c2191d4610243e5871506970174060430b964a26d41858b26867724c419d84cf12620e94122834316050d1601481f48687127c641434194ca0922122c341048a2c8419dc12706750d061a086d1164d0d061228b21098209240938d3e848b0914498433b975e2c9219ac71d04910cbe3bc8711018103ce0e68228817303f411440a184da036489d8ac3000f0b2c13682f50ee602dc38c80a10ec204ec3bc87110eee3bf43ba877101b244ec1118f1d021e043425784a51d620cbc19d8f3301e611fc03080b9000e07d419a4007875a0ea42868309000d0cee0fa8335080a1ed41d683a9018214342d28309005a018c37986f90e9a1dac39d81c11be60afc89781e503da344a19ac6db17650cce0e683e4865f00a43978ac6848b2c8410ac48504da0364124840d1bf606cc3e18efd01f20174122802901da0852122c249081a06cc43b8249081a06cc16182c905822194122432d80520912194c05701ea073400f4327803e420c10d4325839a0f820eec2c503b903ee07d843c8107020c21c432199e608ea18ec5a108bd0bde2c08540829f053c28542d98d3a0d2a0a1c029028506f601c81bc84c700a413142d78d46162a084c10903d10ac601484f6852300a437542818052162213ec0290c7508be014822e84e300a427e425f80520ac212ec0290d350966014865c84af00a4276424d805213e2125c34f065908f61a78332845b0d3c197401f870e007a114c37f003d086e1c0801e83f30c9c00f41e1881e007a0ecc417003d075e1b7801e83a30dc400f41c38642007a0dcc367003d06a61b2801e83270d8c00f418f8aca007a0c6c325003d060e194801e82eb15b400f41738ac6007a0b4c569003d056e1bb801e82970dec00f414586da007a036c06d003d01c6038801e8237123c00f4103868a007a07ec343003d03d624d801e81db0ae400640e781ce48a206ec5e9034101a623491ba80af15cc00f401d80ae05ca00dc6d1003600a40f9401b8daa0074014801b08ae3efc01d852901a63974247813d002e037473f806881bb39741b1801d0052006c22b8fbf027a199c00884b280d30cec07686be8067116c001401d827a397401980dd0e8615c40c9856500523efc31e82d90a520b5c31f83a703d2006c0348bc306ca03d4247830508ea03f42ca87f302060e7401481e904ba16cc36a801d04ba35046ae8dad047a36d2081cfbf1cba123c1b2830517d103f636482ac81eb14a41d381e901ea0ab412c82ae81eb0c146fa803b027a0f042d983db02ce08146b840dd806614a472e813d00521d0c2b2833b03e61afa037c5ed1af100ce09e8fbf1cba123c0348305002e00cc35e806f1cfe135c2ca85d880df005c03480330e863efc09e85290076397400d830506c601bc09e84dd091e00a40478419026501be03781b880e71f946bb406f8a86135c35c84dd0696150c23980290d8e1b240378229073a0322037c6d300a62e248244069805207b200dc02903da005c7df8e5d091e04f4014801b0216143c02ac0dd039d006e00b803b0a520c147df8e5d01fe20fc0c78535106e015424791eb027a00a40f4801b025e1b4c34c911300de135c034858b2092347a037c3430cca151a00dc0ff107e063c29a883700aa123c8f58449222e006c1d38069827a135c01481e90c7a04bc20f822d0dda1b4c2c586cb2092159a00dc48f0686006a02ac6bd0a69006e3328474802f005c0818017006a3cd4036800f01fa) (ReplayFast.packedGroup 6 0x1bb400341438bd2050a13ac5e904e9097e2f4825e855b17a474c42a78cf6001a149c669000d0a06225800684b317a412c427d9916001a133c5e91899095e2f4825684cb17a4140425b8bd2272a128c5e90b0d08ce2558006844f17a48b042258bd209f2110c2950441087e14a8a22841f0a54854420d894e001a102c5e9066d07fe14a833883f3358c00341e18bd239820ecc94d000d075e70e800683a32f5400341c98b7e001a0e3c5e922f9070e2f4915a837b17a41d941bb800e17a48ca41a58bd2413a0c9cfd1000d06467f8800683073d6400341819de6001a0bdc2950f9105a617d800682cf17a471d41558bd23d6a0a6c69f000d05163528006826b0ab40034131844e001a094c225000d0466170800681f70a540b3407982d20f7a024c2d3012d00c62d6820c801b01ec018800d006e00c603c808501f500360988b7d009200340c38007105a1a9409a400d801a0ec441684ba801b0124006824900521b0c35286c5000e125c15b830b068e355c6aa81ff0bd634b41308030809b1a9425d4049812203ec026804902520ef408c882d08060ec404a8145029a464c3668134829b20b402684030bb60f0433384bb034a1b34132414588261b3425d4049812a2e6c02491b303c2049c79f404d83220134220412982320ef404b821f19a6206c0aa820105f10466048812901f703ec03c410185a60b1c18040fd8872157c74983c481cb072400340c98982101c21d40c3852a0dea052c1c7000d020e003818105a6020a045c00724120bec1564073981e128414c8d671aca17ac6b4406b86221f5202fc5210a361762029c4dd00210146174853f10a21392017c2b5023100ae4f680a3014a2b82008c051005603f406181d1001e00440938f0f020e1a142564011801e014401580fd038607e421883050186075c0c981450036017c12485a303b6023c0298011005e01cc1cf9027078604cc15384128023003c008866708e9014e007817b0526040404582510cbe0044133405180a2014c047801b01fa05140e8819303ae0c14015818d03f2070c03584310266115c075808b04a2003c02f80c906fa0492028c02b001e014c04780fd028a064c0c681f9038610c4028814d1c6203920a6c05f084d0146047800f00a219f418f405187b60142072c6a907be0622029c0fd0056070c0e8801b03ae06ec1078427036e023c0fc8431032605140a683d100a61fa425d80af01ca3afc814825b0465053607e802b0386074400d81d70376083c21387a7011e05140c98305031a07e403584311c6204cc188841880d701ac007810780aa3c32035c431001e01ac0f2820f2092041c16b831080d7003c8f5808f024e10c40ed8249040a07241888106805701ac0de81f505fa060c18280c301fa0fa418a898b16760d7c3e087cb0ee21c540a68e2706aa26240ec802a86ab03448b38a16837b0dd407e81d705fa09cc0de84e900d605c42788055011e07d401c8183060a064c0e881450216017c21385a306aa054c33e847480d7017c0354375830604ca035c1bd09e20bf40c1830501fa0744099806b00550da6187809686ab09241eb80af09b23a6c32d802a8307017c0c142a383b60a8c3fa418383060eec21340f196ca0e3c4a18b4f079203c42e6418381fa0c140c98145037a13c4292818300560c4c047865b08310c4e2788437096a02ac0cd86cb07cd0c3e1c782c916290c1629081bd08620ee473185131e9d06862c68b888313106402a8132818703f40eb81d1003605e40d0859f003603f40e881d7018605e40c98145020231d46278189188106862808c9c820304048cf40fd80be13741dd8c3681a700e40fa822c818f14941a2833081670124059406f831e03f200dc05f003500ee33384568037023c0f681f303ea3efc294803b0662046c1bc801b060a04f403780c70342196c29a813308320d6418985d8818f1b6c0378249011e07b40f981f51f7e14a401d833102360de43a1813d018e42842e781b902c20da2063c06f03da07cc0fa8fbf0a5200ec198811b060a04f426e85d906ea007c0e68bfa80df092404781ed03d207cc294803b03ea0cc47df837900361d0c182813d1f3e063c0eb81a92112034c0d084cf02560c3c2fd85351c7e031c00882af0b6601bc88883550aed0d46202835086fb02b4213437b934a0b721bcc05f0a5200ec00d8743027a07d4198821900d6138a172c2e5000d0dde23d800686eb03f418742e385c6001a00dc34500350b6e16d800686e701941b8c34d056a250a1b7c1a101ea1b021b6c40b04350dae02f918086d3115c2d98e3680a30144057406f9aee01bc6b9436799f233d42f58cf6847b04e4249823c840b059c1028e191b21031e00780c707823a2a19dcfc3008101c6038833a86cb17bc001433b80da008a0d7c0570fb503860d7833a80ab038402a4363982e0e6426b4359986e109c07a81cd083101ae03580551f81022603d81f10daa00ac00782490d960d640448c37084e309c1e984610081022603d81e503e202241b143598d32003c292918708420d62044c23b0032102c185808886c71a6428a88330a4a461c1accbfb0c7a0e221aac0070b7a025c15a8aab134a15f44a140fd81fa007a0d1c5e903450ae61aa82b90a150d560148b5686a310345a4430b85820a64175d193000d012e081804b003d09de02f85a2848b)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc15880bf068a028c10240cf89921e1c3c4871b0fbe16dc34b85830f22044c067411182220b1c1014089811210663688224852b04ac12c4249852a0922064c0c9049101ce0398248801b00347a74379801a0de2028c249001a0142017c02f049100ae006802a81e300340784375801a0dd41244417801a161220ac7b504910d66124800d06b10cc600683308823308c124436f801a0dbc1244099801a02621aac249001a0d520b1c16304910bc61788248849700341254339867209221b3c3670491005e0068016866f0cdc1244327801a0c9a1c9c3930491103e2e08248827f04fc124440d801a108c1244141801a05020eec1dd0491098e006826283330664124440b8dfe092217ec249001a0bf2204c00d0b790236006808c880f1b8c12442fb8492003417d42e185c20922122c00d0489050e0068143049109d6124800d04e90d7e006835e880b003452544038cee0922156c2ad049110060068bc687fb003459d43fb9a1e09221fcc40704910fde295824887eb121c12443f3901609221f8c00d09890fbe0068bfa84cf099c12443ed801a169c12443e1801a1d22132c249001a09921efc00d09bd096e124800d04b50f763af824884a3094412443d98e4a0922119c00d04650f1e2518248878b155c12442278492003411341b183620922142c28504910f0e35382488407080c124435b86b609221dfc7950491078600681e104910ef60068c2683b300340ec41d1801a07421ddc84d0491071e124800d038d0ee638082488387092400681c2837b06f412441bb801a06ec124436b801a0daa0d2c249001a06921dbc85104910ed633882488767167412443b1801a44421d7c6b704910ea63b78248874f003484443a5a10209221d1c249001a42aa1d0d05904910e7e80f8248873b3c24124439794fe09221cad00304910e4600683dc870f1e84124416782ce09220aac15504910e162a682488707152c12443818b5209221bfc5a504910df62d7824886db003473a824886cb00344af4351801a30821a7c00d168d0d1600689f4865b00344f84329801a258a192c00d126d0c760068b7e86230fb4124430587fa092217bc40504910b6e2fa824885ab39cc12442b98aaa0922158c55104910a962a78248852300345104271801a2592130c00d1209097e2eb824884b300344dd4257801a2d2212ac5f70491093e2fc8248847f0034491422d801a2b8a112c00d169d03be0068b4c8113089404480ef047e08b4099423f81de04cc006824906aa09441eb8eca846f003c06e41d385ce037619682488113003412480ef01ae074c1128133045a0b9c108808918360cb46104089849203bc099834f01ba092400680ef0266094476583dd05ce08440758699065a32ec26f8a3d18e60e444878088845b00341248b8311322dfc5c0827b0d0e0b04196422583a60894006812b045a1b544fb422d801a15f436a8ae8844b003436a8c20842f00344d54205801a2b9a0e9c00d0492074c3688b8313ee3b2c095809b0a7630720fac00d1611074e07781150db604ca0e4c05d00ca0ca20d1c00d049209c412a40d7849210140d1812b025e1b6c06b800d0a6627d44b18ae705ee473a06bc249001a068c09584051376092400681a3025e101449b8249080a035c0dfc00d0a81068e124800d06a100fe01f8346830b046c22340e781ce073a0b4c3050049055e172835282a7023c20c813d886e073a026c0f50b9e040c0268011003d04060068ae881fb003401c822d066214948ef40d1808e0b7a062c09105fd025627280d10a5d02460068531008e0af201fc3f315260b7a019c0fd085100c60808236801b07d403d8249001a024401f85d90a7a0034048803f0bb200c436581c88063003401f8091063a3554019834500620acc0df8346807f40240068091007e134c2da9085049e1b0c740403f801a02441df807d076e0a4401f8396812307d403d8249018a07d412f82b102d2024409e84d3012a055c130815282d3092406281f50562097c09e800d08c211a416a8c7306c20db209ec0c5049208140fa40c583ea0924062800d012204f40e9822f06c904f6062824900620d1400681db105a06140ab83f90816061c26582170d863c92062c24903ea04f420583f9001a031415881a302d214f41b24169801a05a42d88325057105a6006821705710316062807b047d031603d851704be09640b48225076e0efc205800d05b604d40628279054a055c234821a827b00340fa81a318e60df42da8185027a147412b825906210ac628b82b086fb02140fa800d034631cc27a437b892a08a2006c00d03e9013602b81030081001e0268006852b17a45fe40c9852a0322041c29501050de64a5800686eb17a481343598bd20d621b7c5e9186d0d562f48426842b0a5410a43398bd20dba19bc5e91a1902262f48088855f0abc00340218042001a18fc3fb000d072e14a81ca86230fbc0034195832a001a152c2a5000d08261048006804b00940034005800a001a0ccc5e90331047614a811c860b0a541d74109852a042211bc295046d075614a81d4856317a4158422f852a08ba17ec5e909fd016614a805885570aac003428f851e001a0a7c295029d039e073800684570a5411542fb8bd212f2148c5e905210be62e5800685c317a427142d7852a18ca0e9c29503a509c62f48270856f) (ReplayFast.packedGroup 6 0xbac0ca80210166055412481e9036904662e280110fc61efc3ae838d0622022408c827d02650466008831101230004099408981120244008812705fe1f8c3df875d02c60ba2048c12709c902260088091097e045404480950cce1a64103404386de010a08bc1390432007a088cee70fc504161b785c306a903e620186ae81130354082401f803e014c0204011837e022400840ef82720c9a044c0ef04b2022412b80f903ea04440df84c1072a1f2c3be81168223049c19240f981de022407c81bf0346035c007825904ae0464260835281df035c0448257012e1d5c3e5871522cd022636d80ef011206fc095827b02d6096207cc1bf0d560ad407c811102a204bc095826101ae0d1413d803b2249054635585c502231b6c0c4822d0312044409980d702a206fc15a8e25058a1ddc77e8193063a067413680f5015636bc63e8db102420d540e691088327196c07582e71d9631fc6de835506de03d41ea4189837e0ad426083eb0669054607c81bf056a0984095836509820cd4162823e822303e40df82b5024e04bc19684c1066a0b1410b40f9837e0ad407c812f0222452c11640f9837e03e48a5823e81f33c5c0df40d98ba2060206ac6ab0b89030e061828481571aac01dc04b00c600ec07c81890b8a1a2404b83f101aa068c13481dd076e064c5ac8b5101560a2c143893d161e11fc06c82c91002017403081c881570edc5a881dd05ee068c05587730ef202dc3f583af0ba205cc0c08b0f14f22702055ca2504ee003c2e982f50e422c3c16089c101d605cc1068191024a0a9c1c4812906ea02ac0a8883083270e543e587c50efa1fac17a83af058217440c940d584d2095c1ca804f0f961df404b85d30e4207d412c828705120a4406a832483131b6c26e8063025e115c09581a701ae03e40258189056a008417191371b16025c1668454834f04bc2678cc90649062602582691b9e11540b5d1cf012d03e607c868b091a171207cc04b1de100ee33e82e100750286076825280c7012c0c485c504d206fc0bf84c705ee29541ae839308f229843e087c31dfa028416e80f9069a018c0d3870281f306fc23c866b050605ac0be40a1837e131c0bf8269024e0d3403181a701f203640be82871d96028423541a7837e0bdc3358065034d018e0df82690c46214c031817d050e11aa0d3c77101da3e8c28483aa83131b6c0c441a582560b720c4c4cf0256102208dcee922060dbc08d4185831211d209dc0b902631f8c3e287eb049d04b60e6816d06f504060768fa28097012c28c8685020206b47ed82d482030bf402585190d0a06943248fdb0c8e414413f8fd505aa0cdc0d3811b03b640fc0428101025e115c1e08475039a0f82080c6850b89012e342804b0b8903f61b780530309012e342812f001e192422b823908621234223903f0c3e186c30e80fd1bea026408083c10096107a030c36f00c1044e28f836c8207096c1b58ce28203014c01c809881ef14840de83a303c5039e05b815c819f09ac1e140b19ae604b46c0406186aa014c0e680b0808707341aa4025804a049c03082c300b200a400886990256033c137865710921dd43bb877900861dc43cd8711073a20bc05286c90d96048c09080d7017a029c4b381cd00d20f9c23a838b08ee046c531896d0c4e130c79186be819f04ac5b140a581ae024c047820b0179018602c812b15f60164012812b0d320b0c008826f1092010c09389268087195c3bb879b073a1dcc3b0813b1dfa1dd4715877101ae036424580f7065e3ce47048243114a01841c183850c3218dc021830c804b016406782410052035c0fc8127025602944938afb012607ac01281d70136189c05e87af1c11033e06780e704da049c4a040e7824e0b240a6823500520b9422b82f8819f0b2413788070ee61ddc3b0879b0cae00a41bb81f9043a090c3d881eb0c4e075a02cc01101ae12fc02c80cf05820b0c071d05700520d4a067c7e30f961df411a82f5024e16ca02cc01101ae016416082c305960b244d7826f0cae0e9431390570d3200a415b86bf01ca1684126841d0ba20e8202cc011097e0d044e283d9012d004606b801100b2106406780e301ce0d0407740e785960b2410b40e381c60b0c10a80e681c7038c16481b301cf0d04093832881c70b9412080dd024e08fa067c35106820b24080405984ae016414a4089825e0c9202cc01105961b6c09786d504e20d448f3900f2272088a008c089044a004402c86d506c901660978256802307d41128089064a0044007802901ae1b440b982e303a206442e8834f07fa0d7c098812908f21f2c3e283fb0e2a1fac2a482db0b42075c313864b0cb20b4429281cf01820d2402e835702720102000c6990da203ac1288ecb05ce0f7c1078375000100ae0148183015a039a008c22501ae1a6409386d100223c3c35f834f06be033c2d084790f7e1f2c3e28407016e1df43f582db0ba2016417a866d068a2684102401181ae08940938699001e133c01486270d7a033c218829f21ea0974495844321da0b641988011039a040c05781a900560fbc1b340cf844a1b44093869901c6035c1a783fd06be10b423c87d10cb21f043e587c50efa1c543f580cf0ba2016417a8269022604e41a5810a8227133c1b780d71596030404d802b00ba18aa067c02d044a00a404480d705b60fec28680cf0636)) (q (ReplayFast.packedGroup 6 0x35da01fc00d0022068c07681e51b1d007607b80f2801b00fc0938011007e04bc059808900fe003403184b0801b003432d803f003a01fc13b828b012a04bc059804913420bfa04ac01101661a5426380ed007e003424f82f70129012600880b30d2a00fc006849f009101fe008803f0112003432d812f093e0074059827706460d1c145807e807f003436d8011018602cc0bf80890fc61f04766839f06e2004404480c301da05fc3f187c50fd60fdc2a4800d015602cc34a84bf0f823b3435786271d1a124407a8463075e17441cf87cb0e2a00fc09986fd01363b2c1f280c906b6053a064c011018602240598527076e0472061c089071d00fe044838f0022003400e827706de015c03d8083035603d4746862702fe12fc05980ed0d2a00fc35740958e521cb476687eb01f20e7a01fc111102500c634286be803b0034368800d0db605fc008800d003a02cc01f838f01da02ac093803108ee1204242805706e23a34081800280630044006838f015602cc34a80b90cb6419c04a80f50061025600880b3017200fc1c780ed050a003436d836f1b3e071c0938373069a025c656801100ba02e46fc83c50f8a026c3f58ecb05b64574847403f816600fc1228265045e000a041c36f00ae018201fc01d05fa00fc008800d0516127c02a8095021501fe34a804980621f8a01fc0b3007e012400880b305be0b3c24280c2807f004405c800d0db601fc059401d801a1b4400880d90166007401f834700c70b7c4d08ed90fc500fe06c800d0166007407d865f0d2a018c01f8031006500fe00880ed0166003407a849f019100ce3f180108063004407680b9097e1f043e28ecd0fd61abc2018ada803b007417380fa803b022400686db002205fc05c8031003a1524098401d8202003407d801d18da113c099401d806605fc018810101660074041403382fe00c408080fb016600346be8c6f003a113c0194031802202e425f810101f602cc00680ed07da0d1c16987d318de113c206401d802205fc25f800d01f6197c1fc80f5006231bc6c781c702aa0074066403182fe040400680fb0cbe00c4139844f044e31da018c01101660a6c05c84bf00621214833803f0f8a1fac3e08ecd001a197c357806308050406095817f002203ec075831881f7004400681210db6166405c80b30202196c07d810902a21484368822720fa04fc53087bf016e145c12282fd0232004405c84bf06a504260ed808503a903ee0088121001a1b6c2cc80b90cb6040405980fb01120bf409d810903b6367c63b82d7010a024c1ac4109802209140f585a10242003436d85990fc60bec3e187c5027e3bf43f584790211048600880b3001a049407d865b0db60bdc0ab8d3718aa04840824157820202cc006817b02e2076c36881c6824b0404059800d024a05ec0b881db09d20542092c00d0cb602cc6998d3505760a6414b8d2d1a62072c115812482ab148c0e141518cb61b440e141098022003436d8599017202cc07d8123024e0b6c084833d060e205c180410983f6080466c4101801a0404368813b10da02cc08480031aaa0a740ff8d6c827f0cac215815f099904ee00880ed04ea0d1c0af8428820302cc084816f03fe3f1a03bc0770021036606c800c8167003405980d98db605fa059c00d0da20404059836b001a196c0a285a101b216342c88181182e338c00884bf0f9a1f143f587bf016e04642a483f681b3004425f81010f9a1f143f587bf016e02cc006865b0b4202e408981e101b20466267800d02663a84139803b027504060598245001a196c07a810102260784346803b0231036606c82da82030044059800d0cb616340c081730fc61efc05b810102770d1c2ae8a7905bd040626780b3001a196c2c68181020205142c88c1706d604cc01d8ce31d41040600880b30b42152409d40d180ae09da059c01101121f8c3e08771017202cc18a83ab04ca03b408c40b3802202243f187c10ee212fc00690ef01660344080811904ca01ec65c4119802208c43f187cb0e2a02e425f834722ce055c16f4101802203b420a81590716001a068c011001a196c3f187c50fd61f2c38a80b909520cac8b382ef01b20eba059c011001a43bc32d87e30f8202e431386850d021a0c0598869020212a2059c4cf016604cc1728233030208a41de8375033502ce008833b012b01741e440898da20036008819f1d0a067c0d282dd001a03541c7405180220dfc1c08f20801b0044028800f0082003431381270b6605fc0be865707490036006812706990036006817e810307ac0fc400d80a202ec12685a1001e010434c800d02f9010600882f7000200aa006c01105ee12fc2b087c31dfa1e6c3e0877120c63ce43c681cd0a92017400680410eaa09e2028c0b3012a0144008809501da022426780470a5e0ee40404095802202cc04a8089099e034423e40c58d9a0fba059c12b0111025636a808980220254062812707c6022415484e1057a0bdc191813f0772029c81185a10f463f9c05d40958022142c3f187bf0eba058c3e18efd0f3602540938355011203541838347060202041cb86991c123ce43c686270a92017435f823b067e0f3204ac0110a161f8c3df875d02c60ba474280808113035404480b309de132c2ba84e103a60252059c011011203541888119018a12c41738ecb04a200a434c80010526) (ReplayFast.packedGroup 6 0xbdc00a90f5001e27044df805507920c5c434805d00ce3654313897f03e23f0405d40438056005409380268057010c022812b0022010c02282f7005624f425f804905ca038a024c011001a24f425f8029001e0bdc1a982c11dc2012436885b28093004417b800080570044021804505ee00ac000800d00860114015800f00be0b04161804880bf00340218eb1077e1b44589402b801a0044007802b012e017c75883bf161e2c4c18f84491619017e006800f05820b24024c0dd161d010e0098015138e04ac00cc00d002600645b28943042a019458a8c6507890066008803d05ee04ac00c81e503f100fe00989428033003400985c505ca362c0588689003228ac04b8287061d00f600882f7048a0df401dc07b1b3d007600882f700f60072013c013138d007612281431b3d006600883050572367200ac0970022003400982f7059a0074013803b003200f413b807b002a05e46948ddb1b7a1cdc0a4403d8022004c17b8d811b2a346c2ea802d848a0ffa00cc00d00220b3417b8019005a09141be8d9e8033005443991ab003100b6008800d00760b3417b81151b1636541848ebd011e07cc62581e9021e04340578d051b3e34dc6a8803d005a04dc0e24027803a028c01f803b004d00fe00882f719ca21cc8d58320804f004417b8ce500f6009a00ec011001a0bdc4f3801c8077003400882f713cd007600880a3062a0fd400d801d004f004400982f719ca09dc6668ced004e0afc07081970ed633d45428cd6803b0044009800d022a0bdc16680a302ca0c541fa802f028a007425d839b073202bc01d84cf025e1b6c02386d512f60a348e7403b84620514099803b002a0bac20e86e903ce149405d403b8022002417b8d8b00be1b2411e8e9a804f004400982f719da33946668c93057e09dc013876b02f239a200ec011028a0bdc365801c805f00440a282f702e60b8c00ec3b119e1004e00680110d5603b40d1801d05ee012400980531b3e31cc0dd4013802200340248013025e025c17b801d01da1aac0418d9f18e6365473181e1022601f4881805d005e04b418b84110112028c166881100ee362c1718944805f004400e8083012e0bdc1db802f016a339405189bc803b0034008804301da068c0f881ed00fe025c009802f05ee0edc13b8179011600fc00e9115208227e40b68de8803b003400882f7034607940f8807f012e03b401d801d0c4e3e8c386806280870034008801300fe0c1488a812f01da068c0f88097005e131c0218317137e0bc449d408b8022003417b8097002600bc07680a3059a1d4400a80b502da3782044c0130db600bc4e2408389ba004a03fc00d00220bdc18a8097034603b40f881e5075600ec3ce87710e2a018e3f380bd03fa0eba024c00d0022091c04b4043802203b400984dd1bd100fe008801301da1374695403b8022004c07684dd1acd0076008801301da13748984013801a00440d180ed0d56004c001803b003a152428b81e1074615fc2c98591007e010c6c081b1049e357c0f781c10fce34943a6867f0141010e00880b90622103c575403f802203b400980030d5600740f085910b26145c1d1803b007e0c442078140807f32046c0819918690076006801100761aac07680130006071c0d1801d01ae36040f3803f0a2a0a846af8c351a861b2c0fb8dbc807f0044006801301ae03b400180d5062a1484050898102a10076008803b01da004c00180d50d5600fc18280b9062203d400e8aea807f0034008803b01da004c00181a303e2360201dc00d002203b400980030d5600ec1b685910746010c1aa83e7013603541b780f507d2068c01f806100ba02ac7468627017e3f4c1e3403f801a0044076801300061aac01d836d06de164c1f481c701aa152402b81b101160b04031403b802203b400980030a2e147c06a836f01ea02ac74640138022003415a86ab028a035432d802f034603b417b81330076004c16082ed026a039401f868103c236e46bb836f035e09da01fc011001a1aac06a803b05ee196c0d180ed1d42089c6dc8d77010609da009c011001a1aac06a802f026600ec24f82b504620bdc32d81a301da00fc3658049002601fc13b801502f2020c6f683671bd602247e191ab032e08646958d0b1a8e0a9440c4089801a004417b80ed191a068c02a84748107010c1b7811680ff0034008802f02660bdc06a865b034603b46cf8c7700862f7403040138022003402482b5007e0b8c36580d5005e04cc17b84c701da1524340824f1e1e1fbc3f88ee70efa0e5417a86b100220bdc0bc80570ad60dbc1258c8d1b3e37b46f78de90332005443980e10a22326c6a38cf7002634aa024c011001a0ad4017813305ee03540d184c701da01242a486810a2e093c78787ef1dce0e54031805706de07c4008824b1b2a0c5c5ac40638022003407682f7007e01242a4824f0fe21df417a84c70fde3b9c1ca82e30d61012635580d5005e04cc01d81451d42044c28f85930b220abc60b866e807f003435580d5005e04cc01d81450cb6068c09a80e5007e089c0f08ea0807f0034008802f02660bdc06a81a301da32246c78de104ee010c5ee8082805f004400681a3005e0ad41d48813102a1c4c3be82f30582003c052402f801a00bc0d18080805f004400686ab01da000c01782e503f200fc176803b001a00440d180ed03ca))) (q (q (ReplayFast.packedGroup 6 0xa003c0290007025c003812b024e000c1b78018800f000c0c5800706de005409980b5011633946768c4504ee17141458ceb00c633c4365856f04be00240258481081601f4017805e800f000c0c5800d00ca001c5298026800f1c2c05b8099004d000e00180d7002e017400380250116006c05f870b016e1d7404c806d0011001e00b805d0016035c0978003007a00ac095808b000e1e5c3f083f30ba205cc01d40178016133c00b86db0046011c0958006802f005c00e40258256002a00ec00b0256006a00bc00b0256002c36d8495099e0094001808b002e0184023800904be01b403987a90a921df400f802d08d20b040428378802f000c00b805b01323e54036401b8016003609784cf008a011c36d804280170094001800d06aa002c00d801d10e608ea00ec00d2356002e2e2800d004a002c00e827703720e9c01a865b01ea013410c8133001e054a00ec5c50cb60034001807b003a1a1418182770fb60a1c04b8031007e0124052809c803b00e42e280f500060d54006802504ee015c026806f036e05dc6058eca801717140018355001a002c068823a80171714001835501ea002c006805d01c208a423485c5004a003413b804d00060d5403d81f11fd20044156804b003a029c1b340398006025c0188027011200e201dc07701450036006800300f600941aa8c731b0207ac1e68d510d8a0c2c6c5400d800601ec012835518e61714047803b011a12ec36186c50bb21a24006403b9a0a19ac6398d81003607a46ca8d510616362c06285d90d0201e46d140258006009401d407b809e166c025403b848a098c06b83550075009603d80d7048a098c899400d81620032009c013004a003202cc01300b20032052c013061d028e0098a0b001900461e4801081431734006409d8366003204cc15d00190256109800c8117004c4144089802202a4006408787ba0042042c00d00260882041c3bf001901fe3fe800c80fb180c0084079802618e203bc00d00261fea03ac3b90021011e023801080e70ed4008406d87660042035c3ad002101a6261801080cf12fc008406385da0032030c27b0019017e0098b8a80b7004c618404b802630aa024c0131629011600989088087004c4bd403d802624b201cc01316ad00de162800c805b0bd4006402b80262bc2011c013160100760098afc802f004c5044009802627ea003c0131361000e003801502da0fa400482fd000600742e2865b00c2017400b805500da04f4082401d802a05b42e28003011e002417e809307b6001c00a816d00c203d40e69109086a12d41b0831300e9000e008800d001200540b681cd048a0df40018c770b8a0acc07a910904120044006824506fa000c159814505fa04cc1e5803708b9002603d80150012001c0b681cd04ee045c09940178022004c006801d079203044ba8afd01ce1c2a004c0110026001c00a816d039a002407a807b0126018402e8277009a0f24477865b02a5002600a816d0b89001e015800d002a052c004808f010a021c1228187105a001a004c017039a008c00480ad007a00b401c403d839a00540a58017015a03a402d82fd0a3a099c21a84b500e900e600982fd002e104c160801502da049c1f481db01e231240b44023801a004c17e801502da052c0ad8017024e15240e683e90072026c0118093006e09140c381df03060da40784023802e0bf400a83e9039a05b42a4815b024e00e404d809900460f6c2098153086e3afc29c8e310c42078406d82a2807300340088013017a210c388871515fa25d43bc87f120020eec5c9809302c100c60098b64805b06840f0402b802a05b406885c4802f004400980150a9205b400b83bb0fde3b9c3f18b64802f00540b680170056015c2dc402b84ee005e0088013002a056c0a5854902da073417e8017140a007425f839510861f143f58387096a0e64015814700aa11d403c85c4805700440068013140a12fc1ca87c30f36152402b8a0909062a0409991eb139d005e00a854902da00ac00b80570b8900ae0088013002a05b41f485d104aa1fbc77387130fc6459c57e4017802e00540ad814b02da07340348b890056003400880131086028c50c80cf156e04cc7428343160100ae00982fd011e024c20280790309005e0068011002600540b683e901360dd405e88430e16281405b9217013a05cc5c940158026005c00a89c70072005e008802d0056073417b812b023e0114639804300220034016801702460bdc02280b118e600f404980ad009212e41cc804b056e0a0415581eb00620a3a025c011005a048c17b80451b16360410f896880931a6425d4045825600b4015804503c6047c01e80ad039a003c0e7843707621a6419c4045802200b40918277007a07940f8802b05ee12e41cc8391026a01cc0c78175001e01aa016c01105ee0114049803700f600b2022c02b0666003c3658bbe8087171407a91088073011400bc0150056073409c80170436049c008812f00ba0f244e0401d8026010c0084017802600440158139025e073400a801d0072105c077801700ba049c021c3c91409007600a8043024e0072021c01300223c3c093812f002a010c4258a0500960f2402e8106808700ac0c68f0f086204e40e68017001e015429c845106c500ae01580430052024c02480d3018e3c3a024c0110056010c0938029025e) (ReplayFast.packedGroup 4 0x2f438587110eba1de4036802d170a00dc00a83d707a2001200dc003001a1b445c880030da223ac06b80170002006602081d900420d546394017801604ca008c00b00220b9c09940118006003400886d117210046003800300120b0400680d70d320184041802d008e1dd44e687711566048c36580110c4e1afc2d08075170a00540e683e700a60e2c08d8b8d00d201aa008c0070012018406b802d065e1de438887771dfa1e6c3ba87710106122c44f88a3012a01fc32a8653017a029c04f8b85002a07341f380fd07162e3403480cb00a201aa006c0030da2004c20040098012003400588fc801b0034007c6d100050036001800d0016004c497400d8006001c07580d70d3204ac10880010da2094417383df0082020416884210175002e004812f01be049c001800b0da201644d9400b801a000c003800f029a090403383950f8a1fac027812f0da20b8c0c882eb02e60a4c09485d1010e0b6c2a485a103ae12240b3801507a60f3c1b782790015003e0e88002801b003402e8010801b000c007800d1e1a042c2a2849f02721a64097836f002a0f341f0902d0175003e03383950f961df4134802d006e025a006c46701fe003c003805515a20042004c097001200cc3e58715009e459a004c00900061b4408a8400801701c400f40098daa)) (q (ReplayFast.packedGroup 2 0x600580010266002400580d7000a0b04050800f0b65001600482370005000600186d1000a000400b80131565000600180050da2035c003800115f6011c4d6400580061b4406b8005000e000420040078016000c06b8241003204ca002c009000e006c0238061001a004406b88a1139a024c04784130136) (ReplayFast.packedGroup 0 0xc36a800b0006035c0008091000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27396 : (runProg 6 (evenMask 217) (s27396,get4 s27396 0) p27396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h80 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z2063,Z5800,Z2063,Z2063⟩,Z2873⟩,⟨⟨(R u1 Z213 1),(R (R Z4448 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1437 u26 26),Z5461,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2247 43),(R Z6578 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3089 128)⟩,⟨⟨Z599,Z4927,Z599,Z599⟩,⟨(R u80 Z1668 80),(R Z5584 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2518 113),(R (R Z7215 u24 24) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨Z997,Z5196,Z997,Z997⟩,⟨Z1885,Z5684,Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R (R Z7654 u24 24) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4072 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1276 u26 26),(R (R Z5344 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2092,Z5835,Z2092,Z2092⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z305 8),Z4494,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1490,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1490,Z1490⟩,⟨(R u45 Z2299 45),(R Z6806 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u80 Z756 80),(R Z4970 u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1768,(R (R Z5603 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2554 113),(R Z7431 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3436⟩,⟨⟨Z1027,Z5220,Z1027,Z1027⟩,⟨Z1943,Z5714,Z1943,Z1943⟩,⟨Z2734,(R Z7675 u24 24),Z2734,Z2734⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4208,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,Z5394,Z1382,Z1382⟩,⟨Z2178,(R Z5982 u24 24),Z2178,Z2178⟩,Z2986⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),Z4576,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24)⟩,⟨Z1572,(R Z5536 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z6856,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4988 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z5622 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z7525,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩,⟨⟨Z1064,(R (R Z5242 u26 26) u90 90),Z1064,Z1064⟩,⟨(R Z1990 u110 110),Z5740,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2777,(R Z7776 u94 94),Z2777,Z2777⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (R Z4371 u26 26) u87 87) u90 90),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1409,(R (R Z5434 u26 26) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2226 107),Z6422,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u107 Z547 107),Z4680,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1610,(R Z5559 u87 87),Z1610,Z1610⟩,⟨(R u49 Z2491 49),(R (R Z7109 u24 24) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z954,Z5032,Z954,Z954⟩,⟨Z1863,(R (R Z5643 u26 26) u90 90),Z1863,Z1863⟩,⟨Z2660,(R Z7601 u94 94),Z2660,Z2660⟩,Z3572⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z5274,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨(R Z2044 u111 111),Z5769,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2821 127),Z7804,(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1172 u24 24),Z5310,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u8 Z2067 8),Z5808,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z4454 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1449,Z5484,Z1449,Z1449⟩,⟨(R u43 Z2251 43),Z6614,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 Z3096 128)⟩,⟨⟨Z611,Z4935,Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5590 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7261 u74 74) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨Z1005,Z5201,Z1005,Z1005⟩,⟨Z1889,Z5690,Z1889,Z1889⟩,⟨(R u49 Z2700 49),(R (R Z7658 u24 24) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1299,(R (R Z5349 u26 26) u90 90),Z1299,Z1299⟩,⟨(R Z2100 u72 72),Z5843,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2947⟩,⟨⟨Z320,Z4518,Z320,Z320⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R (R Z5519 u26 26) u87 87) u90 90),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z6820 u24 24) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4975 u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1773,(R (R Z5608 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z7462,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩,⟨⟨Z1031,(R Z5225 u87 87),Z1031,Z1031⟩,⟨(R Z1965 u6 6),Z5722,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2746,(R Z7682 u24 24),Z2746,Z2746⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1388,Z5408,Z1388,Z1388⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z6186 u24 24) u74 74),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R Z2995 u90 90)⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4592,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1577,(R Z5543 u87 87),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6876,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z906,Z5003,Z906,Z906⟩,⟨(R u107 Z1828 107),(R (R Z5627 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z7568 u24 24),Z2628,Z2628⟩,Z3517⟩,⟨⟨Z1077,Z5247,Z1077,Z1077⟩,⟨Z2018,Z5745,Z2018,Z2018⟩,⟨Z2783,(R Z7782 u94 94),Z2783,Z2783⟩,Z3763⟩⟩,⟨⟨⟨Z165,(R Z4416 u87 87),Z165,Z165⟩,⟨Z1413,(R (R Z5438 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2232 107),Z6438,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z556 107),Z4696,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1619 u87 87),(R Z5564 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2506 113),(R Z7116 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 Z3304 128)⟩,⟨⟨Z960,Z5038,Z960,Z960⟩,⟨Z1870,(R (R Z5648 u26 26) u90 90),Z1870,Z1870⟩,⟨Z2668,Z7620,Z2668,Z2668⟩,Z3591⟩,⟨⟨(R u70 Z1127 70),Z5282,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2049,Z5775,Z2049,Z2049⟩,⟨Z2840,Z7819,Z2840,Z2840⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,(R Z5330 u87 87),Z1245,Z1245⟩,⟨Z2077,Z5814,Z2077,Z2077⟩,(R u128 Z2881 128)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4460 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨(R u107 Z2271 107),Z6694,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u45 Z634 45),Z4950,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5594 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7411 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3395⟩,⟨⟨Z1018,(R (R Z5209 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u45 Z1904 45),Z5699,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),(R Z7664 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4108,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1305 u90 90),Z5368,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5850,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2958⟩,⟨⟨(R Z348 u72 72),Z4536,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1518 u77 77),(R Z5526 u87 87),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2311 45),(R Z6825 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4980 u26 26) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1780,(R (R Z5612 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R Z7501 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨Z1035,(R Z5233 u87 87),Z1035,Z1035⟩,⟨(R u70 Z1973 70),Z5728,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2754,(R Z7735 u94 94),Z2754,Z2754⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4316 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1392,(R Z5420 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2213 43),Z6326,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4612,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1584,(R Z5547 u87 87),Z1584,Z1584⟩,⟨(R Z2456 u64 64),Z7082,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z928,Z5013,Z928,Z928⟩,⟨Z1840,(R (R Z5633 u26 26) u90 90),Z1840,Z1840⟩,⟨Z2645,(R Z7572 u24 24),Z2645,Z2645⟩,Z3528⟩,⟨⟨(R Z1091 u87 87),Z5258,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2026,Z5758,Z2026,Z2026⟩,⟨Z2787,(R Z7787 u94 94),Z2787,Z2787⟩,Z3771⟩⟩,⟨⟨⟨Z182,(R (R Z4426 u26 26) u90 90),Z182,Z182⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R Z6466 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z579,Z4704,Z579,Z579⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5570 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z7146,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩,⟨⟨(R Z984 u87 87),Z5047,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1876,Z5666,Z1876,Z1876⟩,⟨Z2673,(R Z7644 u24 24),Z2673,Z2673⟩,Z3613⟩,⟨⟨(R u70 Z1137 70),Z5287,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2054,Z5780,Z2054,Z2054⟩,⟨Z2852,Z7844,Z2852,Z2852⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5338 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4482,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1468,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2275 107),(R Z6784 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R Z747 u16 16),Z4963,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R (R Z5599 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7426 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3413⟩,⟨⟨Z1022,Z5214,Z1022,Z1022⟩,⟨(R u109 Z1930 109),Z5708,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7669 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4200 u87 87),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1362,Z5385,Z1362,Z1362⟩,⟨Z2155,Z5860,Z2155,Z2155⟩,(R Z2972 u26 26)⟩,⟨⟨(R u8 Z360 8),Z4560,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1534,(R Z5532 u87 87),Z1534,Z1534⟩,⟨(R u109 Z2325 109),(R Z6849 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4984 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z5617 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7507 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩,⟨⟨Z1040,(R (R Z5238 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1981,Z5735,Z1981,Z1981⟩,⟨Z2762,Z7755,Z2762,Z2762⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4327,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,(R Z5427 u87 87),Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z6406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z522 43),Z4636,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1599,(R Z5554 u87 87),Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7095 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z933 u90 90),Z5021,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1856,(R (R Z5638 u26 26) u90 90),Z1856,Z1856⟩,⟨Z2649,(R Z7576 u24 24),Z2649,Z2649⟩,Z3553⟩,⟨⟨Z1100,Z5269,Z1100,Z1100⟩,⟨Z2034,Z5764,Z2034,Z2034⟩,⟨Z2810,(R Z7792 u94 94),Z2810,Z2810⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4433 u26 26) u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1431,Z5451,Z1431,Z1431⟩,⟨(R u43 Z2243 43),(R Z6482 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3080⟩,⟨⟨(R Z590 u16 16),Z4922,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1656,(R Z5577 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2514 113),Z7160,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨Z989,Z5052,Z989,Z989⟩,⟨Z1881,Z5670,Z1881,Z1881⟩,⟨Z2677,(R Z7649 u24 24),Z2677,Z2677⟩,Z3617⟩,⟨⟨Z1160,Z5292,Z1160,Z1160⟩,⟨(R u8 Z2059 8),Z5791,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R (R Z2866 u24 24) u64 64),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1168,Z5304,Z1168,Z1168⟩,⟨(R u8 Z2064 8),Z5802,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4450 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1445,Z5462,Z1445,Z1445⟩,⟨(R u43 Z2248 43),(R Z6582 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u80 Z608 80),Z4928,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u128 Z1669 128),(R (R Z5587 u26 26) u90 90),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2521 113),(R (R (R Z7229 u24 24) u74 74) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨Z999,Z5197,Z999,Z999⟩,⟨Z1886,Z5685,Z1886,Z1886⟩,⟨(R u49 Z2687 49),(R (R Z7655 u24 24) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1279 u26 26),(R (R Z5346 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2097 u72 72),Z5839,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z308 8),Z4495,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1503,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1503,Z1503⟩,⟨(R u45 Z2300 45),(R Z6809 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u80 Z758 80),(R Z4971 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1769,(R (R Z5604 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2555 113),(R Z7444 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩,⟨⟨Z1028,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1028,Z1028⟩,⟨Z1949,Z5715,Z1949,Z1949⟩,⟨Z2736,(R Z7676 u24 24),Z2736,Z2736⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4232,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1383,Z5398,Z1383,Z1383⟩,⟨Z2195,Z6118,Z2195,Z2195⟩,Z2989⟩,⟨⟨Z406,Z4578,Z406,Z406⟩,⟨Z1573,(R Z5537 u87 87),Z1573,Z1573⟩,⟨(R u45 Z2334 45),Z6857,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4989 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R (R Z5623 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7533 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3501⟩,⟨⟨Z1065,(R (R Z5243 u26 26) u90 90),Z1065,Z1065⟩,⟨Z1996,Z5741,Z1996,Z1996⟩,⟨Z2778,(R Z7777 u94 94),Z2778,Z2778⟩,Z3760⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4376 u87 87),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1410,(R (R Z5435 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u107 Z2228 107),Z6426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z548 107),Z4684,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u127 Z1611 127),(R Z5561 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2495 49),(R Z7110 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z957,Z5033,Z957,Z957⟩,⟨Z1864,(R (R Z5644 u26 26) u90 90),Z1864,Z1864⟩,⟨Z2662,Z7612,Z2662,Z2662⟩,Z3575⟩,⟨⟨Z1122,Z5275,Z1122,Z1122⟩,⟨(R Z2046 u111 111),Z5770,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2827 127),Z7805,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1173 u24 24),(R (R Z5314 u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u8 Z2068 8),Z5809,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2878⟩,⟨⟨(R u65 Z233 65),(R (R Z4455 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1459,Z5485,Z1459,Z1459⟩,⟨(R u43 Z2252 43),Z6638,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z615 u74 74),(R (R Z4939 u26 26) u90 90),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5591 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7279 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩,⟨⟨Z1009,Z5203,Z1009,Z1009⟩,⟨Z1890,Z5691,Z1890,Z1890⟩,⟨Z2705,(R Z7661 u24 24),Z2705,Z2705⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1301 u90 90),(R (R Z5350 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u72 72),Z5845,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2949⟩,⟨⟨Z341,Z4520,Z341,Z341⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5521 u87 87),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2308 45),(R Z6822 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3158⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4976 u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1774,(R (R Z5609 u26 26) u90 90),Z1774,Z1774⟩,⟨Z2575,Z7475,Z2575,Z2575⟩,Z3463⟩,⟨⟨Z1032,(R Z5227 u87 87),Z1032,Z1032⟩,⟨(R Z1966 u6 6),Z5723,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2748,(R Z7683 u24 24),Z2748,Z2748⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4246,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1389,Z5409,Z1389,Z1389⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z6218 u74 74),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R Z2996 u90 90)⟩,⟨⟨Z463,Z4600,Z463,Z463⟩,⟨Z1578,(R Z5544 u87 87),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7068,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z907 u26 26),Z5004,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1830 107),(R (R Z5628 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,(R (R Z7569 u24 24) u94 94),Z2633,Z2633⟩,Z3519⟩,⟨⟨Z1078,Z5248,Z1078,Z1078⟩,⟨Z2020,Z5750,Z2020,Z2020⟩,⟨Z2784,(R Z7783 u94 94),Z2784,Z2784⟩,Z3764⟩⟩,⟨⟨⟨Z175,(R (R Z4422 u26 26) u90 90),Z175,Z175⟩,⟨Z1418,(R (R Z5439 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u107 Z2233 107),Z6442,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3052⟩,⟨⟨(R u107 Z557 107),Z4698,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,(R Z5567 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z7131,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 Z3305 128)⟩,⟨⟨Z970,Z5039,Z970,Z970⟩,⟨Z1873,(R (R Z5650 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2669,(R (R Z7634 u24 24) u94 94),Z2669,Z2669⟩,Z3601⟩,⟨⟨(R u70 Z1131 70),Z5283,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2051,Z5776,Z2051,Z2051⟩,⟨Z2841,Z7833,Z2841,Z2841⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5334 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2078,Z5818,Z2078,Z2078⟩,(R u128 Z2884 128)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4462 u26 26) u90 90),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1465 u90 90),Z5497,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2272 107),Z6742,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u45 Z637 45),(R (R Z4953 u26 26) u90 90),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5595 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7414 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3397⟩,⟨⟨Z1019,Z5210,Z1019,Z1019⟩,⟨Z1913,Z5700,Z1913,Z1913⟩,⟨(R u113 Z2714 113),(R Z7665 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1306,Z5376,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5854,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2960⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4540,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1521,(R Z5527 u87 87),Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R Z6839 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4981 u26 26) u90 90),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1781,(R (R Z5613 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R (R Z7503 u24 24) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩,⟨⟨Z1037,(R (R Z5235 u26 26) u90 90),Z1037,Z1037⟩,⟨Z1975,Z5729,Z1975,Z1975⟩,⟨Z2756,(R Z7737 u94 94),Z2756,Z2756⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4324,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1393,(R Z5422 u87 87),Z1393,Z1393⟩,⟨(R u43 Z2214 43),Z6350,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4614,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1586,(R Z5548 u87 87),Z1586,Z1586⟩,⟨(R Z2457 u16 16),(R Z7083 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R Z930 u90 90),Z5014,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1849,(R (R Z5634 u26 26) u90 90),Z1849,Z1849⟩,⟨Z2646,(R Z7573 u24 24),Z2646,Z2646⟩,Z3536⟩,⟨⟨Z1093,Z5263,Z1093,Z1093⟩,⟨Z2028,Z5759,Z2028,Z2028⟩,⟨Z2790,(R Z7788 u94 94),Z2790,Z2790⟩,Z3773⟩⟩,⟨⟨⟨Z187,(R (R Z4428 u26 26) u90 90),Z187,Z187⟩,⟨Z1422,Z5446,Z1422,Z1422⟩,⟨(R u107 Z2240 107),(R Z6470 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z586 u16 16),Z4712,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5572 u87 87),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3321⟩,⟨⟨(R Z985 u87 87),Z5048,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1878,Z5667,Z1878,Z1878⟩,⟨Z2674,(R Z7646 u24 24),Z2674,Z2674⟩,Z3614⟩,⟨⟨(R u70 Z1140 70),Z5288,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u8 Z2056 8),Z5781,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2861 u64 64),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1253 u72 72),(R (R Z5340 u26 26) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2086,Z5829,Z2086,Z2086⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,Z4484,Z300,Z300⟩,⟨Z1470,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1470,Z1470⟩,⟨(R u107 Z2276 107),Z6789,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R (R Z5600 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z7428 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩,⟨⟨Z1023,Z5216,Z1023,Z1023⟩,⟨(R u109 Z1931 109),Z5711,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7671 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4202 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1365,Z5386,Z1365,Z1365⟩,⟨Z2175,Z5863,Z2175,Z2175⟩,Z2975⟩,⟨⟨(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),Z4562,(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5533 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z6850 u94 94),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4985 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1801 43),(R (R Z5618 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),(R Z7508 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩,⟨⟨Z1041,(R (R Z5239 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u70 Z1982 70),Z5736,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2768,Z7757,Z2768,Z2768⟩,Z3735⟩⟩,⟨⟨⟨Z139,Z4360,Z139,Z139⟩,⟨Z1401,(R (R Z5431 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u43 Z2223 43),Z6410,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u43 Z531 43),Z4640,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1601,(R Z5555 u87 87),Z1601,Z1601⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7103,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R Z934 u90 90),Z5026,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1858,(R (R Z5639 u26 26) u90 90),Z1858,Z1858⟩,⟨Z2650,(R Z7588 u94 94),Z2650,Z2650⟩,Z3555⟩,⟨⟨Z1102,Z5270,Z1102,Z1102⟩,⟨Z2035,Z5765,Z2035,Z2035⟩,⟨(R u127 Z2815 127),Z7797,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3800⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4436 u26 26) u90 90),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1432,Z5452,Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z6486 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z591 u16 16),(R Z4923 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u80 Z1659 80),(R Z5578 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2515 113),Z7161,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨Z991,Z5054,Z991,Z991⟩,⟨Z1882,Z5677,Z1882,Z1882⟩,⟨Z2679,(R Z7650 u24 24),Z2679,Z2679⟩,Z3618⟩,⟨⟨Z1161,Z5296,Z1161,Z1161⟩,⟨Z2060,Z5792,Z2060,Z2060⟩,Z2867,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1170 u24 24),Z5305,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u8 Z2065 8),Z5805,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4452 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨(R u43 Z2249 43),(R Z6586 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u80 Z609 80),Z4929,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z5588 u26 26) u90 90),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2523 49),(R (R Z7232 u24 24) u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3351⟩,⟨⟨Z1003,Z5198,Z1003,Z1003⟩,⟨Z1887,Z5688,Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R (R Z7656 u24 24) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1292,(R (R Z5347 u26 26) u90 90),Z1292,Z1292⟩,⟨(R Z2098 u72 72),Z5840,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2942⟩,⟨⟨(R u8 Z309 8),Z4496,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1505,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1505,Z1505⟩,⟨(R u45 Z2301 45),Z6812,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4973 u87 87),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1771,(R (R Z5605 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R Z7455 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3439⟩,⟨⟨Z1029,(R Z5223 u87 87),Z1029,Z1029⟩,⟨Z1955,Z5718,Z1955,Z1955⟩,⟨Z2737,(R Z7678 u24 24),Z2737,Z2737⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1384,Z5399,Z1384,Z1384⟩,⟨(R Z2202 u110 110),Z6146,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2993⟩,⟨⟨(R u1 Z414 1),Z4580,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1574,(R Z5539 u87 87),Z1574,Z1574⟩,⟨(R u45 Z2335 45),Z6858,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z904 u26 26),Z4996,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z5625 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z7535 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩,⟨⟨Z1067,(R (R Z5244 u26 26) u90 90),Z1067,Z1067⟩,⟨Z2006,Z5743,Z2006,Z2006⟩,⟨Z2781,(R Z7778 u94 94),Z2781,Z2781⟩,Z3761⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4378 u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1411,(R (R Z5436 u26 26) u90 90),Z1411,Z1411⟩,⟨(R u107 Z2229 107),Z6430,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u107 Z551 107),Z4686,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u127 Z1614 127),(R Z5562 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2496 49),(R Z7112 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u128 Z3302 128)⟩,⟨⟨Z958,Z5034,Z958,Z958⟩,⟨Z1866,(R (R Z5645 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2664,Z7618,Z2664,Z2664⟩,Z3585⟩,⟨⟨(R u70 Z1124 70),Z5277,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2047 u111 111),Z5771,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2830 127),Z7806,(R u127 Z2830 127),(R u127 Z2830 127)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1238,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1238,Z1238⟩,⟨(R u8 Z2069 8),Z5811,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2879⟩,⟨⟨(R u65 Z239 65),(R (R Z4456 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1460 u90 90),Z5490,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2269 107),Z6658,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3102⟩,⟨⟨(R u45 Z631 45),Z4942,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5592 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7399 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3393⟩,⟨⟨Z1016,Z5204,Z1016,Z1016⟩,⟨(R u45 Z1892 45),Z5693,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7662 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1302 u90 90),Z5358,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5847,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2952⟩,⟨⟨Z344,Z4524,Z344,Z344⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z5522 u87 87),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2309 45),(R Z6823 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3176⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4977 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1778,(R (R Z5610 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z7489 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩,⟨⟨Z1033,(R Z5230 u87 87),Z1033,Z1033⟩,⟨(R Z1967 u6 6),Z5725,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2749,Z7691,Z2749,Z2749⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4248,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1390,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1390,Z1390⟩,⟨(R u43 Z2210 43),Z6298,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z474,Z4604,Z474,Z474⟩,⟨Z1580,(R Z5545 u87 87),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7076,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z908 u26 26),Z5005,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1833,(R (R Z5629 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2639,(R Z7570 u24 24),Z2639,Z2639⟩,Z3521⟩,⟨⟨(R Z1089 u87 87),Z5253,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2021,Z5756,Z2021,Z2021⟩,⟨Z2785,(R Z7784 u94 94),Z2785,Z2785⟩,Z3767⟩⟩,⟨⟨⟨Z176,(R (R Z4424 u26 26) u90 90),Z176,Z176⟩,⟨Z1419,(R (R Z5440 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2234 107),(R (R Z6458 u24 24) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3067⟩,⟨⟨(R u107 Z558 107),Z4700,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1626,(R Z5568 u87 87),Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z7139 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 Z3307 128)⟩,⟨⟨Z971,Z5042,Z971,Z971⟩,⟨Z1874,Z5653,Z1874,Z1874⟩,⟨Z2670,(R Z7639 u24 24),Z2670,Z2670⟩,Z3602⟩,⟨⟨(R u70 Z1133 70),Z5285,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨Z2843,Z7837,Z2843,Z2843⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1249 u87 87),(R Z5335 u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2080,Z5819,Z2080,Z2080⟩,Z2885⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4464 u26 26) u90 90),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1466,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R Z6781 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z724,Z4960,Z724,Z724⟩,⟨Z1731,(R (R Z5596 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7424 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3399⟩,⟨⟨Z1020,Z5211,Z1020,Z1020⟩,⟨(R u109 Z1918 109),Z5703,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z7667 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5855,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4544,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1523,(R Z5528 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2322 109),Z6843,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4982 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R Z5614 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R Z7504 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩,⟨⟨Z1038,(R (R Z5236 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u70 Z1976 70),Z5730,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2757,Z7742,Z2757,Z2757⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4325,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R Z5424 u87 87),Z1394,Z1394⟩,⟨(R u43 Z2217 43),(R Z6354 u24 24),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z512,Z4616,Z512,Z512⟩,⟨Z1589,(R Z5549 u87 87),Z1589,Z1589⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7086 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R Z931 u90 90),Z5016,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1850,(R (R Z5635 u26 26) u90 90),Z1850,Z1850⟩,⟨Z2647,(R Z7574 u24 24),Z2647,Z2647⟩,Z3542⟩,⟨⟨(R Z1094 u87 87),Z5266,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2029,Z5761,Z2029,Z2029⟩,⟨Z2791,(R Z7789 u94 94),Z2791,Z2791⟩,Z3774⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4430 u26 26) u90 90),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1423,Z5447,Z1423,Z1423⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6474 u24 24),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z587 u16 16),Z4716,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5573 u87 87),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z7158,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3322⟩,⟨⟨Z986,Z5049,Z986,Z986⟩,⟨Z1879,Z5668,Z1879,Z1879⟩,⟨Z2675,(R Z7647 u24 24),Z2675,Z2675⟩,Z3615⟩,⟨⟨(R Z1143 u94 94),Z5289,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2057,Z5784,Z2057,Z2057⟩,(R (R Z2864 u24 24) u64 64),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4068 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R (R Z5341 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2087,Z5830,Z2087,Z2087⟩,(R u113 Z2924 113)⟩,⟨⟨(R u8 Z302 8),Z4492,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1471,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2277 107),(R Z6794 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z749 u16 16),(R Z4968 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R (R Z5601 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z7429 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3418⟩,⟨⟨Z1025,Z5218,Z1025,Z1025⟩,⟨(R u109 Z1936 109),Z5712,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R Z7673 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3679⟩⟩,⟨⟨⟨Z88,(R (R Z4204 u26 26) u90 90),Z88,Z88⟩,⟨Z1371,Z5392,Z1371,Z1371⟩,⟨Z2176,Z5866,Z2176,Z2176⟩,Z2978⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),Z4568,(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24)⟩,⟨(R Z1541 u26 26),(R Z5534 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2330 45),(R Z6851 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4986 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1802 43),(R (R Z5620 u26 26) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2605 113),(R Z7509 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩,⟨⟨Z1042,(R (R Z5240 u26 26) u90 90),Z1042,Z1042⟩,⟨(R u70 Z1985 70),Z5738,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2769,(R Z7770 u94 94),Z2769,Z2769⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R (R (R Z4369 u26 26) u87 87) u90 90),Z141,Z141⟩,⟨Z1407,(R (R Z5432 u26 26) u90 90),Z1407,Z1407⟩,⟨(R u43 Z2224 43),(R Z6414 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z542 107),Z4644,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u127 Z1602 127),(R Z5556 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7107 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z936,Z5027,Z936,Z936⟩,⟨Z1859,(R (R Z5640 u26 26) u90 90),Z1859,Z1859⟩,⟨Z2651,Z7591,Z2651,Z2651⟩,Z3559⟩,⟨⟨Z1104,Z5271,Z1104,Z1104⟩,⟨Z2038,Z5766,Z2038,Z2038⟩,⟨(R u127 Z2818 127),Z7798,(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3801⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4440 u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1433,Z5456,Z1433,Z1433⟩,⟨(R u43 Z2245 43),(R Z6534 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u80 Z596 80),(R (R Z4924 u26 26) u90 90),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u128 Z1660 128),(R Z5579 u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2516 113),Z7165,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3327⟩,⟨⟨Z992,(R Z5194 u87 87),Z992,Z992⟩,⟨Z1883,Z5678,Z1883,Z1883⟩,⟨Z2680,(R (R Z7652 u24 24) u94 94),Z2680,Z2680⟩,Z3619⟩,⟨⟨Z1164,Z5298,Z1164,Z1164⟩,⟨Z2061,Z5793,Z2061,Z2061⟩,(R u128 Z2868 128),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1171 u24 24),Z5308,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2066,Z5807,Z2066,Z2066⟩,Z2876⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4453 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1448,Z5479,Z1448,Z1448⟩,⟨(R u43 Z2250 43),Z6606,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3093⟩,⟨⟨(R u80 Z610 80),Z4932,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R Z5589 u26 26) u90 90),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2524 49),(R (R Z7234 u24 24) u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z1004,Z5200,Z1004,Z1004⟩,⟨Z1888,Z5689,Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R (R Z7657 u24 24) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1293,(R (R Z5348 u26 26) u90 90),Z1293,Z1293⟩,⟨(R Z2099 u72 72),Z5841,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2946⟩,⟨⟨(R u8 Z310 8),Z4508,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1507,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1507,Z1507⟩,⟨(R u45 Z2303 45),(R Z6819 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4974 u87 87),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1772,(R (R Z5606 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R Z7457 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩,⟨⟨Z1030,(R Z5224 u87 87),Z1030,Z1030⟩,⟨Z1964,Z5720,Z1964,Z1964⟩,⟨Z2745,(R Z7679 u24 24),Z2745,Z2745⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1385,Z5403,Z1385,Z1385⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z6182 u74 74),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u65 Z446 65),Z4584,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1575,(R Z5540 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2337 45),Z6863,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z905 u26 26),Z5000,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1827 107),(R (R Z5626 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z7553,Z2626,Z2626⟩,Z3506⟩,⟨⟨Z1076,(R (R Z5245 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2017,Z5744,Z2017,Z2017⟩,⟨Z2782,(R Z7780 u94 94),Z2782,Z2782⟩,Z3762⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4412 u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1412,(R (R Z5437 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2230 107),Z6434,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u107 Z554 107),Z4688,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 Z1617 127),(R Z5563 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2505 49),(R Z7114 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 Z3303 128)⟩,⟨⟨Z959,Z5037,Z959,Z959⟩,⟨Z1867,(R (R Z5647 u26 26) u90 90),Z1867,Z1867⟩,⟨Z2666,Z7619,Z2666,Z2666⟩,Z3589⟩,⟨⟨Z1125,Z5280,Z1125,Z1125⟩,⟨(R Z2048 u111 111),Z5772,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2836 u87 87),Z7818,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1240,(R Z5329 u87 87),Z1240,Z1240⟩,⟨Z2076,Z5812,Z2076,Z2076⟩,(R u128 Z2880 128)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4458 u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1462 u90 90),Z5494,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2270 107),Z6666,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨(R u45 Z633 45),Z4946,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5593 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7402 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3394⟩,⟨⟨Z1017,Z5206,Z1017,Z1017⟩,⟨(R u45 Z1898 45),Z5694,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),(R Z7663 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1304 u90 90),Z5363,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5848,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2957⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4532,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5523 u87 87),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2310 45),(R Z6824 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4979 u26 26) u90 90),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1779,(R (R Z5611 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2578 49),(R Z7492 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩,⟨⟨Z1034,(R Z5232 u87 87),Z1034,Z1034⟩,⟨(R Z1969 u6 6),Z5727,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2750,(R Z7733 u94 94),Z2750,Z2750⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4262 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1391,(R Z5419 u87 87),Z1391,Z1391⟩,⟨(R u43 Z2212 43),(R Z6302 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2998 u90 90)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4608,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1583,(R Z5546 u87 87),Z1583,Z1583⟩,⟨Z2435,Z7078,Z2435,Z2435⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z922,Z5009,Z922,Z922⟩,⟨Z1837,(R (R Z5630 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2640,(R Z7571 u24 24),Z2640,Z2640⟩,Z3525⟩,⟨⟨(R Z1090 u87 87),Z5256,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2025,Z5757,Z2025,Z2025⟩,⟨Z2786,(R Z7785 u94 94),Z2786,Z2786⟩,Z3769⟩⟩,⟨⟨⟨Z177,(R (R Z4425 u26 26) u90 90),Z177,Z177⟩,⟨Z1420,(R (R Z5441 u26 26) u90 90),Z1420,Z1420⟩,⟨(R u107 Z2238 107),(R Z6462 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z565,Z4702,Z565,Z565⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5569 u87 87),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7141 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3316 128)⟩,⟨⟨(R Z983 u87 87),Z5044,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1875,Z5664,Z1875,Z1875⟩,⟨Z2671,(R (R Z7643 u24 24) u94 94),Z2671,Z2671⟩,Z3609⟩,⟨⟨Z1134,Z5286,Z1134,Z1134⟩,⟨(R u8 Z2053 8),Z5779,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2846,Z7838,Z2846,Z2846⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5337 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2081,Z5825,Z2081,Z2081⟩,(R u128 Z2886 128)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4480,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1467,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2274 107),Z6783,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z746 u16 16),Z4961,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,(R (R Z5598 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R (R Z7425 u24 24) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3412⟩,⟨⟨Z1021,Z5213,Z1021,Z1021⟩,⟨(R u109 Z1924 109),Z5705,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7668 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4196,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1361,Z5380,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5858,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4556,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1528,(R Z5530 u87 87),Z1528,Z1528⟩,⟨(R u109 Z2323 109),(R Z6848 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4983 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R (R Z5615 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7506 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3491⟩,⟨⟨Z1039,(R (R Z5237 u26 26) u90 90),Z1039,Z1039⟩,⟨(R u70 Z1979 70),Z5732,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2759,Z7746,Z2759,Z2759⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R Z5425 u87 87),Z1395,Z1395⟩,⟨(R u43 Z2218 43),(R Z6402 u24 24),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z519 43),Z4632,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1594 u63 63),(R Z5551 u87 87),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7089,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z932,Z5019,Z932,Z932⟩,⟨Z1853,(R (R Z5636 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2648,(R Z7575 u24 24),Z2648,Z2648⟩,Z3543⟩,⟨⟨Z1095,Z5268,Z1095,Z1095⟩,⟨Z2032,Z5763,Z2032,Z2032⟩,⟨Z2797,(R Z7791 u94 94),Z2797,Z2797⟩,Z3794⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4432 u26 26) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1430,Z5450,Z1430,Z1430⟩,⟨Z2242,(R Z6478 u24 24),Z2242,Z2242⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z588 u16 16),Z4724,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z5575 u87 87),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z7159,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3324⟩,⟨⟨(R Z988 u87 87),Z5051,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,Z5669,Z1880,Z1880⟩,⟨Z2676,(R Z7648 u24 24),Z2676,Z2676⟩,Z3616⟩,⟨⟨Z1159,Z5290,Z1159,Z1159⟩,⟨(R u8 Z2058 8),Z5786,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R (R Z2865 u24 24) u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4070 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1275 u26 26),(R (R Z5342 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2089,Z5833,Z2089,Z2089⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z303 8),Z4493,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1477,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2278 107),(R Z6797 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u80 Z755 80),(R Z4969 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1756,(R (R Z5602 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z7430 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩,⟨⟨Z1026,Z5219,Z1026,Z1026⟩,⟨Z1939,Z5713,Z1939,Z1939⟩,⟨Z2731,(R Z7674 u24 24),Z2731,Z2731⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4206,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1381,Z5393,Z1381,Z1381⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,Z2984⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4572,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5535 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),(R Z6852 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4987 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,(R (R Z5621 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2613 113),(R Z7522 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩,⟨⟨Z1044,(R (R Z5241 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u70 Z1988 70),Z5739,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2772,(R Z7772 u94 94),Z2772,Z2772⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1408,(R (R Z5433 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2225 43),Z6418,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z545 107),Z4676,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u127 Z1605 127),(R Z5557 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2490 49),(R Z7108 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z941,Z5031,Z941,Z941⟩,⟨Z1862,(R (R Z5641 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2652,(R Z7599 u94 94),Z2652,Z2652⟩,Z3561⟩,⟨⟨Z1113,Z5272,Z1113,Z1113⟩,⟨(R Z2043 u111 111),Z5768,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2819,Z7803,Z2819,Z2819⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4444 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1435 u26 26),Z5458,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2246 43),(R Z6570 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3087⟩,⟨⟨(R u80 Z597 80),Z4926,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5582 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2517 113),(R (R Z7190 u24 24) u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩,⟨⟨Z993,(R (R Z5195 u26 26) u90 90),Z993,Z993⟩,⟨Z1884,Z5682,Z1884,Z1884⟩,⟨Z2681,(R (R Z7653 u24 24) u94 94),Z2681,Z2681⟩,Z3620⟩,⟨⟨Z1166,Z5301,Z1166,Z1166⟩,⟨(R u8 Z2062 8),Z5799,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u128 Z2871 128),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27396 ok27396)
