import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s25300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913528579162128) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 1144006672784916520) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 6272631650169745866760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 882808891795603516) (lf 1892455) (lf 1892455))) (node (node (lf 110511187435657) (lf 123158389522528) (lf 110511187435657) (lf 110511187435657)) (node (lf 1925291) (lf 1008906380142968886) (lf 1925291) (lf 1925291)) (node (lf 130306155323533) (lf 87970325921804) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 8707718976887310499876) (lf 7449747505) (lf 7449747505))) (node (node (lf 10035389073414974177288) (lf 711652306961285144) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094107699) (lf 950356287794053132) (lf 4094107699) (lf 4094107699)) (node (lf 64327135043605) (lf 8560172032700990390284) (lf 64327135043605) (lf 64327135043605)) (node (lf 8120967233) (lf 1062946276330897456) (lf 8120967233) (lf 8120967233))) (node (node (lf 10330428896601853558792) (lf 864791188308672540) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 104466222497946) (lf 950367284923760682) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510321693) (lf 801722101290909716) (lf 6510321693) (lf 6510321693)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 139651063988252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282306727) (lf 918826691014000680) (lf 12282306727) (lf 12282306727)) (node (lf 57729259970569) (lf 7674611221371986198536) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 1099005863165591656) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 1008885487810871312) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 927847084408291392) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967755) (lf 8560027917512914272268) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 846767993437749286) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 1143997876691894296) (lf 114908697043081) (lf 114908697043081)) (node (lf 4093943829) (lf 950350790772703252) (lf 4093943829) (lf 4093943829)) (node (lf 1777875) (lf 6936741461720796839950) (lf 1777875) (lf 1777875)) (node (lf 3178765) (lf 8781695110963702595632) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1008918473160097820) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 1062965522482430002) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 9002866873271107174420) (lf 2089183) (lf 2089183)) (lf 3539277))) (node (node (node (lf 10000375941) (lf 1008906383028650038) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 918839882200645676) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 8707709954294892953608) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 8707628904894762926116) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 819734305072136208) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819194023) (lf 954875279242330188) (lf 12819194023) (lf 12819194023)) (node (lf 6510223439) (lf 8781415867995595816972) (lf 6510223439) (lf 6510223439)) (node (lf 1144050111280365750) (lf 8707655929791062081578) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12013723795) (lf 918817894920978456) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 14161281080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 765699907515662356) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 882808885621522488) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613777399830) (lf 756691606870229022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1062965524495695952) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1071946882005975076) (lf 1990885) (lf 1990885)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 1144019869408149568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1008922871206674476) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 8707502790911056789516) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485263) (lf 7674647265562168016932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892722831) (lf 9371864802941729341456) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 950357387037261832) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 846753699786588172) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523833407) (lf 8781496949281563050026) (lf 8523833407) (lf 8523833407))) (node (node (lf 116558232961156) (lf 1144001175226662940) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639529) (lf 122606552809508) (lf 8120639529) (lf 8120639529)) (node (lf 680011) (lf 8707601874500905631764) (lf 680011) (lf 680011)) (node (lf 3227943) (lf 8707800054874742849596) (lf 3227943) (lf 3227943))) (node (node (lf 106113677861009) (lf 9371810767442782191646) (lf 106113677861009) (lf 106113677861009)) (node (lf 1614019) (lf 6493893499862860808200) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 96767761121328) (lf 7852597349) (lf 7852597349)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 878307490654584856) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 7379562412976084877352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528711) (lf 6936714436824497684488) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 1071960076145508412) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 684626310076760080) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 7600959383852160712768) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629901) (lf 1062937482385784844) (lf 130306960629901) (lf 130306960629901)) (node (lf 893009) (lf 8707800041680603316260) (lf 893009) (lf 893009))) (node (node (lf 79724190736521) (lf 7084306412609045069848) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094058533) (lf 122604942196748) (lf 4094058533) (lf 4094058533)) (node (lf 102762974708232082422267924) (lf 8707908114877520871436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195139) (lf 7674692308155511570480) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988168) (lf 918839882200645660) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 1071972721200316458) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 846758097833099284) (lf 15101305045) (lf 15101305045)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 107212987891742) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 954855488033030184) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527523827993837576) (lf 7674638242969750470664) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 6567788577942053109796) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740152582155) (lf 756683905188560912) (lf 24740152582155) (lf 24740152582155)) (node (lf 59927477723149) (lf 9371900858127027437632) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 747674507715854348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662549) (lf 7674692302657953431590) (lf 16443662549) (lf 16443662549))) (node (node (lf 97317584773257) (lf 8264961083723387158552) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716799950966112276) (lf 950362885400789012) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777815) (lf 846754799298215950) (lf 1777815) (lf 1777815)) (node (lf 3211535) (lf 846774590507515954) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 113257751363612) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 116011630624824) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 9003074038853966594068) (lf 123709890896033) (lf 123709890896033)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 900825489529700416) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 105561169854508) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 8560226073697495678984) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 792723698129174564) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159850864772) (lf 7822284257551779889168) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040583339) (lf 954876378753957966) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 6936768482219049484300) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121032761) (lf 8707664936990316838954) (lf 8121032761) (lf 8121032761))) (node (node (lf 5704425491) (lf 954846691940007960) (lf 5704425491) (lf 5704425491)) (node (lf 3825655833) (lf 122609506451536) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 846764700808478740) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 1071960072789655608) (lf 3440925) (lf 3440925))) (node (node (lf 88521357615247) (lf 954849988058644510) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543153) (lf 5239505895649074839560) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1044926383753330726) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 109964249989192) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289417) (lf 1144037459110920236) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 6493920523659648335884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 846766893926121508) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600770206283894702214) (lf 9371900831738748370960) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 950373879711924232) (lf 4362477609) (lf 4362477609)) (node (lf 123709085524113) (lf 1062926485121597452) (lf 123709085524113) (lf 123709085524113)) (node (lf 140204243140798) (lf 8560226092389193351210) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3691192343) (lf 900812289282998300) (lf 3691192343) (lf 3691192343)) (node (lf 94300641436780481776779288) (lf 1071972720797663268) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810643) (lf 6567806583544469602324) (lf 1810643) (lf 1810643)) (node (lf 3162411) (lf 9003056046445689634876) (lf 3162411) (lf 3162411))) (node (node (lf 864779649745617040) (lf 8265096195010743402526) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 6936642379230459625480) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1062946279820984368) (lf 7315693605) (lf 7315693605)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 1144021517937393688) (lf 1138823) (lf 1138823)) (node (lf 1026913085091496068) (lf 8265006128515753967656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 6494001586253917896712) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 1062957274937262148) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 7822104113566684741648) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898317) (lf 9371846814931498893376) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854107422429315212) (lf 6272631652368769122316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860209) (lf 8781713118765142343716) (lf 860209) (lf 860209))) (node (node (lf 88520417992841) (lf 819738698689380376) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852154917) (lf 950373879980359692) (lf 7852154917) (lf 7852154917)) (node (lf 8117540287063797563540) (lf 9003074034455920082956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326211) (lf 9002857881465015205936) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394325) (lf 105561169854492) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581245) (lf 950362887279837232) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 1062930883168108564) (lf 1810645) (lf 1810645)) (lf 3408201))) (node (node (node (lf 4630618117) (lf 107215269134380) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 864791188308672556) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 846751500763332616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 8560036937906308562980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 756683910288834576) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879669903) (lf 7600977402648716738632) (lf 11879669903) (lf 11879669903)) (node (lf 1712209) (lf 6567806579146423091212) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 8560226090190170095654) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674566190327676371080) (lf 7600923333064909127704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 1098994317488193556) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 8560136005003482988558) (lf 1827015) (lf 1827015)) (node (lf 3408145) (lf 9002857882564526833714) (lf 3408145) (lf 3408145))) (node (node (lf 10478020865789331144716) (lf 1144030862041055260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325175) (lf 134154579509304) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764448) (lf 801730904363253796) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 927847087293972544) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 109959216431148) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 8707908112678497615880) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 7674638258362913259556) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593089371192508422) (lf 7527172381168909221904) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040386703) (lf 1144027563506466894) (lf 16040386703) (lf 16040386703)) (node (lf 6510223433) (lf 8560081960708442816524) (lf 6510223433) (lf 6510223433)) (node (lf 16443482301) (lf 1044928579018096682) (lf 16443482301) (lf 16443482301))) (node (node (lf 46731190509573) (lf 1143997876692516888) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023607) (lf 134154579869812) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 1062937482922655764) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 1071984262045827128) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843072142) (lf 7084369466302363254814) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557105825) (lf 6493884492663606050824) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925315) (lf 93469226237994) (lf 1925315) (lf 1925315)) (lf 3309923))) (node (node (node (lf 79791760605869319544422404) (lf 1008919579315667022) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 7600923349557583544374) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 8559955859918876213260) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 1098968476816965668) (lf 909421) (lf 909421))) (node (node (lf 44531361898509) (lf 756688302966538264) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460905) (lf 950340894631034892) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322158224) (lf 7231970430594467725324) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040505) (lf 801737494453698608) (lf 1040505) (lf 1040505))) (node (node (lf 10268893319) (lf 100059182366748) (lf 10268893319) (lf 10268893319)) (node (lf 12685041835) (lf 950362886608748582) (lf 12685041835) (lf 12685041835)) (node (lf 1827019) (lf 9002776801278559600660) (lf 1827019) (lf 1827019)) (node (lf 3506477) (lf 8707908152260916215888) (lf 3506477) (lf 3506477))) (node (node (lf 1008911880453030032) (lf 9371954882630858309662) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747322053) (lf 792721504474628104) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1062947379332612146) (lf 15638241477) (lf 15638241477)) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 123158389325852) (lf 1335435) (lf 1335435)) (node (lf 10847144912192706764834) (lf 7822320299542938452008) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 40136939708425) (lf 8560036922513145774088) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1062963872007028816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 79167790219280) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 918839885153534016) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 6936714439023520940044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 792724797640802342) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817679) (lf 927825091356885016) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852236857) (lf 950362884998135822) (lf 7852236857) (lf 7852236857)) (node (lf 729159) (lf 6936714440123032567822) (lf 729159) (lf 729159)) (node (lf 3211529) (lf 8560226095687728234544) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711134356) (lf 109959216431132) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956063) (lf 116010422566962) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 8560136008302017871892) (lf 1040479) (lf 1040479)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 10939727916) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 954863182198259756) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 7010609499510527197192) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 6936741473815424745508) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136196747268) (lf 954842291477250064) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468647) (lf 954873080219074632) (lf 16040468647) (lf 16040468647)) (node (lf 44535523155985) (lf 7231889365801174908940) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 6936768498711723900970) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 9371810764144247308312) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 116009886548010) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 8781532962685419290638) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3375385) (lf 9003056040948131495986) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 756691601769955358) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 1044951124644003900) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 882795697656070180) (lf 876647) (lf 876647)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 1008913531800387648) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1144026463994478636) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 6493893502061884063756) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 9002803831672416895012) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 87420906365063) (lf 900799098364952592) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071953479747289230) (lf 1144037459111116896) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573325) (lf 801717703244398604) (lf 123709085573325) (lf 123709085573325)) (node (lf 16376365244) (lf 7231970447087142141994) (lf 16376365244) (lf 16376365244))) (node (node (lf 83572884127876) (lf 927828389891653660) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362543145) (lf 1004399484933111844) (lf 4362543145) (lf 4362543145)) (node (lf 14564270233) (lf 6493992585651732906004) (lf 14564270233) (lf 14564270233)) (node (lf 3522847) (lf 7674728343549600366652) (lf 3522847) (lf 3522847))) (node (node (lf 123705863954585) (lf 7600923336363444011038) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305052832) (lf 7674476113383164837896) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1597603) (lf 1044928582776586282) (lf 1597603) (lf 1597603)) (lf 3342697))) (node (node (node (lf 92919001325703) (lf 116559172272212) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342096881098178570) (lf 9371810780636921724982) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 130306155323589) (lf 747685508469276684) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 8560136017098110894116) (lf 7449944145) (lf 7449944145))) (node (node (lf 26939175837705) (lf 900803493189877784) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995911824) (lf 738667311078342668) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728707) (lf 8781496932788888633356) (lf 1728707) (lf 1728707)) (node (lf 1040449) (lf 8781451916583824146480) (lf 1040449) (lf 1040449))) (node (node (lf 12282224791) (lf 116553870049308) (lf 12282224791) (lf 12282224791)) (node (lf 12819194011) (lf 950357389318963242) (lf 12819194011) (lf 12819194011)) (node (lf 999920077649821850) (lf 8560081965106489327636) (lf 999920077649821850) (lf 999920077649821850)) (lf 3277113)) (node (node (lf 417827) (lf 927833887449907240) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 1044923083607834632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 114359947362360) (lf 15906676901) (lf 15906676901)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 89619862323216) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 7084369471799921393704) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 6493992579054663139336) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 936852087324147772) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261177481) (lf 1144037463741677664) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 9371954895824997842998) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 846764700271607820) (lf 130306960629957) (lf 130306960629957)) (node (lf 893033) (lf 7674728330355460833316) (lf 893033) (lf 893033))) (node (node (lf 10035389090457605750796) (lf 7084261376612771282968) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825623077) (lf 1004399483322499084) (lf 3825623077) (lf 3825623077)) (node (lf 102762974726248130400632900) (lf 8560226075896518934540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 794689) (lf 1071953475719856176) (lf 794689) (lf 794689))) (node (node (lf 10330573011789929414664) (lf 100063611633692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103366039781530) (lf 1004417077522071594) (lf 103366039781530) (lf 103366039781530)) (node (lf 6241820749) (lf 6936777493816350752788) (lf 6241820749) (lf 6241820749)) (lf 3547567))) (node (node (node (lf 1089541) (lf 864780749256523806) (lf 1089541) (lf 1089541)) (node (lf 11342766215) (lf 7822347321140702724136) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 792708304966385672) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 1099008062188847212) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 79172890492944) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 9371873836529263165504) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 8707601870102859120652) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 1044926379994841126) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 97317584773261) (lf 7084369463003828371480) (lf 97317584773261) (lf 97317584773261)) (node (lf 7852236837) (lf 950352989795991572) (lf 7852236837) (lf 7852236837)) (node (lf 1827033) (lf 6936768483318561112078) (lf 1827033) (lf 1827033)) (node (lf 3195149) (lf 9003056039848619868208) (lf 3195149) (lf 3195149))) (node (node (lf 2080612379) (lf 112158239719452) (lf 2080612379) (lf 2080612379)) (node (lf 12953575607) (lf 1098994319501459506) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 8707908119275567382548) (lf 1826975) (lf 1826975)) (lf 3359055))) (node (node (node (lf 11074117765) (lf 1008913531129298998) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 927847081589604396) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 8781496930589865377800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 8781415881189735350308) (lf 15906726059) (lf 15906726059))) (node (node (lf 918813498284261508) (lf 7379562399781945344016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11476983951) (lf 9371900864724097204300) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 9002776796880513089548) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131113) (lf 9002803834970951778346) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013756563) (lf 7822347312344609701912) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 116011094507580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 792721505279934484) (lf 5973385241) (lf 5973385241)) (node (lf 3522841) (lf 936852081955274808) (lf 3522841) (lf 3522841))) (node (node (lf 10551960982613777399822) (lf 9371702681051725103134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592313) (lf 1062972121565462608) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 1098968479770247204) (lf 1876163) (lf 1876163)) (lf 3408225))) (node (node (node (lf 1122313) (lf 1144019866924638272) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 116556286296108) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 720657313635139596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 8707664933691781955620) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 8265069165716397735952) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605713) (lf 116007603994632) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 855760899175546892) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800639) (lf 9002857878166480322602) (lf 8523800639) (lf 8523800639))) (node (node (lf 116558434312324) (lf 92361929850908) (lf 116558434312324) (lf 116558434312324)) (node (lf 8120639513) (lf 950362886474530852) (lf 8120639513) (lf 8120639513)) (node (lf 679963) (lf 9002749779680795328532) (lf 679963) (lf 679963)) (node (lf 3260711) (lf 8781587031169715273788) (lf 3260711) (lf 3260711))) (node (node (lf 123705863905425) (lf 900806794946347038) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630403) (lf 6936615357632695353352) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 846773497706807344) (lf 7047258181) (lf 7047258181)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 927848735823216664) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 7527136365566029725736) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893181639) (lf 7231862342004387381256) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1098981673909780540) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454313395251101828) (lf 684626311150501904) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124898341) (lf 7822320312737077985344) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 1071944681640542220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892977) (lf 9002947946860493013028) (lf 892977) (lf 892977))) (node (node (lf 88520417992845) (lf 7822176175558769311768) (lf 88520417992845) (lf 88520417992845)) (node (lf 4094058517) (lf 950362884863918092) (lf 4094058517) (lf 4094058517)) (node (lf 134705007206549) (lf 8781695091172493295628) (lf 134705007206549) (lf 134705007206549)) (node (lf 3219847) (lf 8560136023695180660784) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560971784) (lf 927847081589604380) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 1098994318964588586) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 882786895388934164) (lf 15101305037) (lf 15101305037)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 1144021518340046878) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1008898683561574440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 8560081958509419560968) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541542600) (lf 747687701855387684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42332338626571) (lf 7084306408210998558736) (lf 42332338626571) (lf 42332338626571)) (node (lf 90673421238059478307602444) (lf 1008911877701107776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 6936723446222775697420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443547861) (lf 8560136018197622521894) (lf 16443547861) (lf 16443547861))) (node (node (lf 114909770817673) (lf 819738703118647320) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716799950965997588) (lf 950367283447365652) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728711) (lf 1062927584633225230) (lf 1728711) (lf 1728711)) (node (lf 3244303) (lf 1044932977064607794) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 1144027563506122780) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 127557509644344) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 747687708834709540) (lf 123709622460577) (lf 123709622460577)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 900827140743299136) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 1144019866924613676) (lf 57728185999397) (lf 57728185999397)) (node (lf 5167996939) (lf 8707800026287440527368) (lf 5167996939) (lf 5167996939)) (node (lf 1071986469458493610) (lf 6936768495413189017636) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1171471) (lf 8265006115321614434320) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 9371900865823608832078) (lf 16040419471) (lf 16040419471)) (node (lf 6510223437) (lf 7010555458514021908492) (lf 6510223437) (lf 6510223437)) (node (lf 113643491687329514818043960) (lf 9002812842170206535722) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946361877) (lf 9371900836136794882072) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 127557510103144) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 882793497827508244) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 1098981670956531768) (lf 3473693) (lf 3473693))) (node (node (lf 8191075032088930599054) (lf 1008893184392396830) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806208975238779568176) (lf 720652915320127496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1062940782262845478) (lf 1892547) (lf 1892547)) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 1008918479804039244) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 139646433427500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114897932) (lf 6567707499954620760076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 936838887815708708) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 1008885489422041104) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 1004417075240370184) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229322191048) (lf 1071933684510556172) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203706269886) (lf 8707800044979138199594) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3691241495) (lf 1008898681950502940) (lf 3691241495) (lf 3691241495)) (node (lf 12819341491) (lf 1098994318561935396) (lf 12819341491) (lf 12819341491)) (node (lf 1810635) (lf 765693304271880212) (lf 1810635) (lf 1810635)) (node (lf 3195179) (lf 8781713131959281877052) (lf 3195179) (lf 3195179))) (node (node (lf 1008894837821472912) (lf 954849990474891294) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1098975076840013872) (lf 6778560549) (lf 6778560549)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 107215269134364) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 864783495485456424) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 747672308692598792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1071964474192019524) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 684626316250775568) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 7600977398250670227520) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854109071898083468) (lf 6493992581253686394892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047094321) (lf 9003074047650059616292) (lf 7047094321) (lf 7047094321))) (node (node (lf 97316511015049) (lf 864774695634173976) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852154901) (lf 1062965519932293132) (lf 7852154901) (lf 7852154901)) (node (lf 9003002018649834406036) (lf 738678309348737038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 8707718983484380266544) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394313) (lf 1144019866924613660) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 1004406082808283184) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1098959680723943444) (lf 1810637) (lf 1810637)) (lf 3424585))) (node (node (node (lf 2483200005) (lf 116559171977260) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 900819985864507436) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 936823494652919816) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541313192) (lf 6494019616045590200356) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 42334217805837) (lf 9371702673355143708688) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468651) (lf 8265060189303468556360) (lf 16040468651) (lf 16040468651)) (node (lf 44535523156041) (lf 765688906225369100) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147447) (lf 8707908129171172032550) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674638247921714299016) (lf 7822284261949826400280) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638441930791) (lf 116009483894820) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 8707709957593427836942) (lf 2023623) (lf 2023623)) (node (lf 3440913) (lf 9002866889763781591090) (lf 3440913) (lf 3440913))) (node (node (lf 10478164980977407000588) (lf 123153356161052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 134155384815672) (lf 1564831) (lf 1564831)) (node (lf 1013431976714698912) (lf 90170691354660) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473749))) (node (node (node (lf 2617368583) (lf 927848738507571264) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128457) (lf 1144024264971190316) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 720654015100207116) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 8560081973902582349860) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 7600959357463881646096) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040583311) (lf 1008922872817385556) (lf 16040583311) (lf 16040583311)) (node (lf 5436416017) (lf 8707655913298387664908) (lf 5436416017) (lf 5436416017)) (node (lf 15906611389) (lf 1062942977796014122) (lf 15906611389) (lf 15906611389))) (node (node (lf 5704491029) (lf 86864371630108) (lf 5704491029) (lf 5704491029)) (node (lf 31339772715033) (lf 950352990869733412) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 1071944682177413140) (lf 14564368537) (lf 14564368537)) (node (lf 3440927) (lf 1071986461069115448) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140077751713934) (lf 819742001653530654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305052832) (lf 630578718380752904) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 846770199171924010) (lf 1925283) (lf 1925283)) (lf 3178857))) (node (node (node (lf 79791760605869320014209030) (lf 113262784872526) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044931881915957384) (lf 7822284278442500816950) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871749) (lf 8707529812508821061644) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976913) (lf 7010609514903689986084) (lf 7449976913) (lf 7449976913))) (node (node (lf 26939175854089) (lf 83565836730392) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879653521) (lf 116009215295500) (lf 11879653521) (lf 11879653521)) (node (lf 1008921229187940496) (lf 7674692288364302270476) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817057) (lf 6936777509209513541680) (lf 8523817057) (lf 8523817057))) (node (node (lf 12282175639) (lf 105557411594268) (lf 12282175639) (lf 12282175639)) (node (lf 12685041819) (lf 1062965521677123622) (lf 12685041819) (lf 12685041819)) (node (lf 1728715) (lf 6567833605142233874452) (lf 1728715) (lf 1728715)) (node (lf 3522861) (lf 8781695128555888640080) (lf 3522861) (lf 3522861))) (node (node (lf 303139) (lf 1144001175227400222) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 87970057486344) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1098976176351641650) (lf 15638241445) (lf 15638241445)) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 10939727900) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 8265042157312772997160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 6494019600652427411464) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1098992669026058320) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 864770297587531792) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 9371864829330008408128) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 7010501415318493364236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 6936768496512700645414) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 954846689523761176) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825508373) (lf 1004406080526581774) (lf 3825508373) (lf 3825508373)) (node (lf 729111) (lf 8707601871202370748430) (lf 729111) (lf 729111)) (node (lf 3227913) (lf 8707800048277673082928) (lf 3227913) (lf 3227913))) (node (node (lf 972861642219094152) (lf 1144024264971190300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672799) (lf 122607492333618) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 8707709960891962720276) (lf 778271) (lf 778271)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 13087211564) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1008906378532012076) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 7231970428395444469768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 7010528450110397169700) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 79172890624016) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819243151) (lf 9371900862525073948744) (lf 12819243151) (lf 12819243151)) (node (lf 53331750412361) (lf 7674611223571009454092) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 7010555475006696325162) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422724115) (lf 7527172385566955733016) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 122606956314666) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 8781587005880947834894) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 8781713126461723738162) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020038557708) (lf 7084306415907579953182) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325175) (lf 1098994320172548156) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 936838893184614436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 105564055994432) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 954876376337989676) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 639588116658765836) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 801730897383931940) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 7600977371862391160848) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176731369614) (lf 950340894362599432) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858316945) (lf 6936777489418304241676) (lf 114912858316945) (lf 114912858316945)) (node (lf 15839494332) (lf 7674692304856976687146) (lf 15839494332) (lf 15839494332))) (node (node (lf 954846693886673028) (lf 954849988058529820) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543129) (lf 950357388916310052) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 6567779561946705330196) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 8560172059089269456956) (lf 3178789) (lf 3178789))) (node (node (lf 106113677910161) (lf 7822284265248361283614) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115624206496) (lf 8559919828922833928200) (lf 106115624206496) (lf 106115624206496)) (node (lf 8929278100447367282850) (lf 1062942981286101034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 116561319755860) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342130966025822242) (lf 7527172402059630149686) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 114912724033677) (lf 765699906978791436) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 8707709969688055742500) (lf 7449944113) (lf 7449944113))) (node (node (lf 44531361882121) (lf 918817891967795224) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 1004392886252634124) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 9002857861673805905932) (lf 1990867) (lf 1990867)) (node (lf 8523620417) (lf 9002812845468741419056) (lf 8523620417) (lf 8523620417))) (node (node (lf 6715326495144419672198) (lf 123151745122332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12013887643) (lf 116009885696042) (lf 12013887643) (lf 12013887643)) (node (lf 1810525) (lf 8707655917696434176020) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 1351843) (lf 954855485616783400) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1062937482117349384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 127554087092280) (lf 16443547845) (lf 16443547845)) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212048367632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 7527091329569755938856) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 6567779555349635563528) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 1044938478381236284) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261243017) (lf 139648916504696) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350187) (lf 1144014369366933558) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793800333) (lf 882793497290637324) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726417) (lf 8560172045895129923620) (lf 7315726417) (lf 7315726417))) (node (node (lf 10035389090457605750792) (lf 711652312061558808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825623061) (lf 950357387305697292) (lf 3825623061) (lf 3825623061)) (node (lf 102762089264516544363790356) (lf 8707800028486463782924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3162371) (lf 1098975073886732336) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988180) (lf 1144014369366392860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 104465551409306) (lf 1044951123436044330) (lf 104465551409306) (lf 104465551409306)) (node (lf 6241820701) (lf 8707664924895688933396) (lf 6241820701) (lf 6241820701)) (lf 3178821))) (node (node (node (lf 872488965) (lf 878307491057238046) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 8265069178910537269288) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877828) (lf 6936768480020026228744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 6272640672762163413028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 7084261372214724771856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 8265096213702441074752) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 8781388846397831544844) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306045013) (lf 1062940778772758566) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 114909770817677) (lf 7379517368183718068248) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852236821) (lf 950356288330924052) (lf 7852236821) (lf 7852236821)) (node (lf 1777863) (lf 7674638246268285353998) (lf 1777863) (lf 1777863)) (node (lf 3244301) (lf 8781713125362212110384) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 954876376337989660) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117047) (lf 1099000916571226162) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 8781695095570539806740) (lf 1843297) (lf 1843297)) (lf 3408207))) (node (node (node (lf 13221601413) (lf 100066497855542) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 954868679756480556) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 7674701293364533772296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 9002776810074652622884) (lf 16040943819) (lf 16040943819))) (node (node (lf 112159850864778) (lf 7527136352371890192400) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040419495) (lf 1008918474770874444) (lf 16040419495) (lf 16040419495)) (node (lf 5436465169) (lf 6567833600744187363340) (lf 5436465169) (lf 5436465169)) (node (lf 8121131065) (lf 801734195918815274) (lf 8121131065) (lf 8121131065))) (node (node (lf 1220629) (lf 927825094175735832) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 116011631378500) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 801728704534691860) (lf 6510288969) (lf 6510288969)) (node (lf 3375389) (lf 1044938474622779448) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777367054) (lf 819741997224263710) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592305) (lf 1062977069569114216) (lf 4362592305) (lf 4362592305)) (node (lf 1876131) (lf 765703206855852070) (lf 1876131) (lf 1876131)) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 1144021520621748288) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 1144030862041055276) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 6051198665889813790732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 8781451909986754379812) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671480967) (lf 927820696129224720) (lf 10671480967) (lf 10671480967)) (node (lf 3288702993) (lf 950362884595482632) (lf 3288702993) (lf 3288702993)) (node (lf 114912724066449) (lf 882782497342423052) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735103) (lf 8707718980185845383210) (lf 8523735103) (lf 8523735103))) (node (node (lf 1237015) (lf 819747494782369820) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 1004406082002976804) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 7010510426915794632724) (lf 614427) (lf 614427)) (node (lf 3309863) (lf 8707908141265799938108) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454617) (lf 918821193455861790) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663171) (lf 7674485120582419595272) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 882802294725836848) (lf 7852630117) (lf 7852630117)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 1008913529116033048) (lf 1335429) (lf 1335429)) (node (lf 92370051022980) (lf 7600923341861002149928) (lf 92370051022980) (lf 92370051022980)) (node (lf 13490512007) (lf 7674584199774221926408) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 936856485370658884) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399558) (lf 7084234350616960499728) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 8265042170506912530496) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1098966279404814348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315529777) (lf 8707908128071660404772) (lf 7315529777) (lf 7315529777))) (node (node (lf 97316511015053) (lf 756688308335345688) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852236851) (lf 1004406080392364044) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 9003056020057410568204) (lf 134704470204565) (lf 134704470204565)) (node (lf 3252619) (lf 8707709976285125509168) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929289) (lf 954868679756480540) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221912093) (lf 116010288349232) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843421) (lf 936830091722686484) (lf 1843421) (lf 1843421)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 107213658980392) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 9371954888128416448552) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 6936777487219280986120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541542568) (lf 6936723459416915230756) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 24740957921293) (lf 7822176171160722800656) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879669927) (lf 9371954901322555981888) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125265038) (lf 8560036924712169029644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 134706416615636) (lf 8707709970787567370278) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114910844559497) (lf 7379562404179991855128) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 1044951121959649300) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 7231970431693979353102) (lf 2023635) (lf 2023635)) (node (lf 3293455) (lf 1062947375842525234) (lf 3293455) (lf 3293455))) (node (node (lf 1269899) (lf 1008922871206674460) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 129756532932664) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764496) (lf 765702107344224292) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 918839888039215168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 918844280247222316) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 8781587002582412951560) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 7010555471708161441828) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 864770301345923088) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 1008919574282502222) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 7231916387398939181068) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443613405) (lf 846770192461004842) (lf 16443613405) (lf 16443613405))) (node (node (lf 46731190542357) (lf 1008889887468552216) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 129756533358700) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 936836693356052500) (lf 8120901657) (lf 8120901657)) (node (lf 3522845) (lf 1062957271447273528) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843104918) (lf 86869472018462) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 6051162634893771505672) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892515) (lf 792727003643379754) (lf 1892515) (lf 1892515)) (lf 3162467))) (node (node (node (lf 79791760533807327459983364) (lf 112163273244748) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044931881915957412) (lf 7379562420672666271798) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082885) (lf 666609714423037964) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983758) (lf 1044925280483213348) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9346855575561) (lf 9371954874934276915216) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 1062965519663857672) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 1098955282677432332) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1148553160883421374) (lf 8707908131370195288106) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10268893331) (lf 92367030124572) (lf 10268893331) (lf 10268893331)) (node (lf 12819341483) (lf 1099000915631702052) (lf 12819341483) (lf 12819341483)) (node (lf 1810587) (lf 6936741465019331723284) (lf 1810587) (lf 1810587)) (node (lf 3244331) (lf 8560226106682844512324) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079192) (lf 9371900839435329765406) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115941660810297348) (lf 738678308946083848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 97867272749106) (lf 15906709733) (lf 15906709733)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 112161125400604) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9371810772940340330536) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 6936723444023752441864) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1098986071956291652) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 9371630615761105649680) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 7822338327135587500096) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 6567779557548658819084) (lf 1695823) (lf 1695823)) (node (lf 663601) (lf 765703199876530214) (lf 663601) (lf 663601))) (node (node (lf 114908697059465) (lf 900803493190008856) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094107685) (lf 1098994316951322636) (lf 4094107685) (lf 4094107685)) (node (lf 9003002017000365523092) (lf 765699907113009166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 720660063086346376) (lf 918844280247222300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 950367285326413872) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 7231970434992514236436) (lf 794719) (lf 794719)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 116561319460908) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 918834384642424876) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 1044909887320424456) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108407095464) (lf 6567806592340562624548) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 81000833945388945089052676) (lf 819734300642869264) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243175) (lf 918844283200045128) (lf 12819243175) (lf 12819243175)) (node (lf 53331750412365) (lf 6936741460621285212172) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 6567833617236861780010) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252850316) (lf 8265006119719660945432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 122606553661476) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 8781496933888400261134) (lf 1630359) (lf 1630359)) (node (lf 3457297) (lf 8707908135768241799218) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020038606868) (lf 1144037459110920220) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2089151) (lf 950367286131720252) (lf 2089151) (lf 2089151)) (node (lf 1013431976446263456) (lf 846766900637040676) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490133))) (node (node (node (lf 9597689991) (lf 954870336271843392) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 954875276826345516) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 6051171644292049518604) (lf 13893197963) (lf 13893197963)) (node (lf 15906726093) (lf 8707655926492527198244) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956875) (lf 7822320286348798918672) (lf 9731956875) (lf 9731956875)) (node (lf 855780697633505422) (lf 9371954912317672259668) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223377) (lf 8781442889593360089100) (lf 6510223377) (lf 6510223377)) (node (lf 16376496348) (lf 1098971775351849002) (lf 16376496348) (lf 16376496348))) (node (node (lf 117108257235091) (lf 864777994168942620) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136297) (lf 1004396186398179364) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 1098966279941685268) (lf 15101272265) (lf 15101272265)) (node (lf 3473695) (lf 1099008059235991608) (lf 3473695) (lf 3473695))) (node (node (lf 88521357598865) (lf 7379562407478526738462) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115624304816) (lf 6936606350433440595976) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990851) (lf 882798996190953514) (lf 1990851) (lf 1990851)) (lf 3211625))) (node (node (node (lf 79791760605869320014209028) (lf 1144027568137027662) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044931881915941000) (lf 8265006136212335362102) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713566560397) (lf 9002677717688710758412) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976881) (lf 7231970443788607258660) (lf 7449976881) (lf 7449976881))) (node (node (lf 44531361898505) (lf 819738698689249304) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 738667310273036300) (lf 12953460881) (lf 12953460881)) (node (lf 696403) (lf 8560136003903971360780) (lf 696403) (lf 696403)) (node (lf 8523817025) (lf 8560090987698906873904) (lf 8523817025) (lf 8523817025))) (node (node (lf 10671546515) (lf 109955994976284) (lf 10671546515) (lf 10671546515)) (node (lf 12684976283) (lf 950356289807319082) (lf 12684976283) (lf 12684976283)) (node (lf 1728667) (lf 792714902036152340) (lf 1728667) (lf 1728667)) (node (lf 3211569) (lf 8781713142954398154832) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 819747494782402600) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 846764700003172360) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 103364830920760) (lf 16443613413) (lf 16443613413)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 13087211548) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 900812292504485928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 765686707202113544) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 1062977066146562152) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624254603) (lf 900799095143366672) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 7822347334334842257472) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 7231862344203410636812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 1008889885857513496) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852204069) (lf 116009215361044) (lf 7852204069) (lf 7852204069)) (node (lf 581655) (lf 6936723447322287325198) (lf 581655) (lf 581655)) (node (lf 3293449) (lf 8781587024572645507120) (lf 3293449) (lf 3293449))) (node (node (lf 972865490711134344) (lf 927853678659469340) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1581247) (lf 950367285460631602) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 8781496937186935144468) (lf 1843423) (lf 1843423)) (lf 3440973))) (node (node (node (lf 11074084997) (lf 864791194952532022) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 100063611633708) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 7674692286165279014920) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 7674611236765148987428) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787525) (lf 1143993478645383184) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583345) (lf 1144024264971583560) (lf 16040583345) (lf 16040583345)) (node (lf 5436465225) (lf 8560054939110678544396) (lf 5436465225) (lf 5436465225)) (node (lf 17114783927) (lf 7231916403891613597738) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 7822320290746845429784) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 116010289201200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 8781695092272004923406) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 9003074055346641010738) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 7379454321087469649950) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 950373883738456132) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 1044925284241702948) (lf 1892581) (lf 1892581)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 107215269593152) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 113257751363628) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 6936615359831718608908) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 6936777502612443775012) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671497359) (lf 8265060158517142978576) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731336846) (lf 116009215262728) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085573321) (lf 8707664920497642422284) (lf 123709085573321) (lf 123709085573321)) (node (lf 134156258083004) (lf 8560136020396645777450) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 116558434312338) (lf 1008893184392282140) (lf 116558434312338) (lf 116558434312338)) (node (lf 8120705081) (lf 1004400584444756004) (lf 8120705081) (lf 8120705081)) (node (lf 761931) (lf 738671706507608084) (lf 761931) (lf 761931)) (node (lf 3162407) (lf 8781532987974186729532) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954577) (lf 8265006123018195828766) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115489988768) (lf 8781280757807751200776) (lf 106115489988768) (lf 106115489988768)) (node (lf 1876069) (lf 1098971778305130538) (lf 1876069) (lf 1876069)) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 1144030866671910996) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736873683535806474) (lf 927841586850152502) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960662733) (lf 792721504743063564) (lf 130306960662733) (lf 130306960662733)) (node (lf 909393) (lf 8781496945983028166692) (lf 909393) (lf 909393))) (node (node (lf 44533509398541) (lf 954846689523630104) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 950352989259120652) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 8707718963693170966540) (lf 1728659) (lf 1728659)) (node (lf 991329) (lf 846773490995888176) (lf 991329) (lf 991329))) (node (node (lf 1253401) (lf 8053424156) (lf 1253401) (lf 1253401)) (node (lf 104466222563498) (lf 950362886877184042) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321749) (lf 8781442893991406600212) (lf 6510321749) (lf 6510321749)) (lf 3375425)) (node (node (lf 1368227) (lf 1008898681950535720) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1071944681372106760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 129753110380600) (lf 16443547813) (lf 16443547813)) (lf 864780748316999696))))) (node (node (node (node (node (lf 1106053) (lf 1144021517400522768) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 819747499211669544) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912811079) (lf 738665109437841416) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1062952876890751036) (lf 7449927719) (lf 7449927719))) (node (node (lf 6198790635083801870468) (lf 139651063988344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 7527172407557188288576) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1044923083876270092) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 8560226089090658467876) (lf 7315726385) (lf 7315726385))) (node (node (lf 10035389090457605734408) (lf 756688303235072024) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852204083) (lf 116007872430092) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632852) (lf 8781587004781436207116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 7231970450385677025328) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252196339615170568) (lf 900825483422728220) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 1062965521945559082) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 9002812830075578630164) (lf 6241755165) (lf 6241755165)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 89620801847326) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 927833890268758056) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 7231916385199915925512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 6494001601647080685604) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1155085) (lf 711647914015047696) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 954868682172563520) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 9002749775282748817420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131093) (lf 7231970444888118886438) (lf 8121131093) (lf 8121131093))) (node (node (lf 114910844559501) (lf 7527091320773662916632) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852040213) (lf 116008409301012) (lf 7852040213) (lf 7852040213)) (node (lf 2023641) (lf 6936777490517815869454) (lf 2023641) (lf 2023641)) (node (lf 3326221) (lf 9003074054247129382960) (lf 3326221) (lf 3326221))) (node (node (lf 10671579275) (lf 1008919572671741980) (lf 10671579275) (lf 10671579275)) (node (lf 12953575583) (lf 116011093688376) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 8781713109969049321492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440975))) (node (node (node (lf 11074183301) (lf 107214598504502) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 1008911876090232876) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 6567833613938326896676) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159649513604) (lf 7600923328666862616592) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819193999) (lf 1144026463994839116) (lf 12819193999) (lf 12819193999)) (node (lf 5436448841) (lf 792710503989641228) (lf 5436448841) (lf 5436448841)) (node (lf 66528306077753) (lf 6936777505910978658346) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190509587) (lf 8265096191712208519192) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825655849) (lf 116012436684880) (lf 3825655849) (lf 3825655849)) (node (lf 6510288921) (lf 87970862792724) (lf 6510288921) (lf 6510288921)) (node (lf 3391773) (lf 1062952873400696888) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572064459407374) (lf 864777994169057310) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575929) (lf 1099008065611399276) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 846768000148668454) (lf 1925351) (lf 1925351)) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 918844286085726280) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 123153356161068) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 6272559594774731063308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452495) (lf 9002812838871671652388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892837519) (lf 954842293893496848) (lf 13892837519) (lf 13892837519)) (node (lf 35737416572945) (lf 1004406080123928584) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 1044912086343680012) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204243271902) (lf 7674728333653995716650) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2080579607) (lf 864783491727163420) (lf 2080579607) (lf 2080579607)) (node (lf 66524279021593) (lf 1062972118612672548) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608356753915930) (lf 6494019607249497178132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326247) (lf 8781695117560772362300) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 927828392710619166) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 8781289765007005958152) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1044931881311469616) (lf 7315693637) (lf 7315693637)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 107212585238552) (lf 1597573) (lf 1597573)) (node (lf 125355601207458) (lf 7822284270745919422504) (lf 125355601207458) (lf 125355601207458)) (node (lf 15503843527) (lf 8560027915313891016712) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 1044942876427747396) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793767399556) (lf 7526956208386795044880) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964965) (lf 900825486644019264) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 6125057699778824273932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860241) (lf 9003056033251550101540) (lf 860241) (lf 860241))) (node (node (lf 114908697059469) (lf 9371702677753190219800) (lf 114908697059469) (lf 114908697059469)) (node (lf 3422855189) (lf 950367282910494732) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406084) (lf 8781713105571002810380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 8781496952580097933360) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 1008911876090232860) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094009373) (lf 122607358115888) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1044916484390191124) (lf 14832804045) (lf 14832804045)) (lf 3375433))) (node (node (node (lf 2483134469) (lf 105564055535660) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1144006672785539112) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 7674647250169005228040) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 7674593222366639472676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143965709) (lf 8264898028930557345808) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243179) (lf 1144019866925072448) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092016033906830) (lf 6494019602851450667020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 8781496947082539794470) (lf 2023543) (lf 2023543))) (node (node (lf 114910844690577) (lf 7527136356769936703512) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638441930803) (lf 1062965520469164052) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 7674692289463813898254) (lf 1728663) (lf 1728663)) (node (lf 3375377) (lf 1098976173398360114) (lf 3375377) (lf 3375377))) (node (node (lf 33537050976269) (lf 116556286296092) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292319) (lf 129757338239032) (lf 12819292319) (lf 12819292319)) (node (lf 8302034753247350751392) (lf 792723705108496420) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391829))) (node (node (node (lf 1006706695) (lf 918841539252813888) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 954873077803057196) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 9002947931467330224136) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 7231916400593078714404) (lf 7315742797) (lf 7315742797))) (node (node (lf 9961376916589078724614) (lf 9371810759746200797200) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583335) (lf 9371954909019137376334) (lf 16040583335) (lf 16040583335)) (node (lf 5436448785) (lf 7674638245168773726220) (lf 5436448785) (lf 5436448785)) (node (lf 16443613373) (lf 882798990016839722) (lf 16443613373) (lf 16443613373))) (node (node (lf 5704458261) (lf 9371954879332323426328) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558553) (lf 130856044986478) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 1044923084413141012) (lf 15101272277) (lf 15101272277)) (node (lf 3359007) (lf 1062977062656868408) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140627843104910) (lf 1144001175226777630) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691323553) (lf 6272523563778688778248) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990891) (lf 801734202898137130) (lf 1990891) (lf 1990891)) (lf 3195235))) (node (node (node (lf 79791760605864921497911300) (lf 1144026468625399884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 7527136373262611120182) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323595) (lf 6936642381429482881036) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976937) (lf 1062939679261130788) (lf 7449976937) (lf 7449976937))) (node (node (lf 26939175854093) (lf 1143993478646005776) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 1071972718918615048) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322190992) (lf 7010609501709550452748) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1148553160883421374) (lf 9003074050948594499626) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671562903) (lf 1144006672784883740) (lf 10671562903) (lf 10671562903)) (node (lf 12819341467) (lf 950352991003951142) (lf 12819341467) (lf 12819341467)) (node (lf 1827027) (lf 8707628896098669903892) (lf 1827027) (lf 1827027)) (node (lf 3309867) (lf 8707800059272789360708) (lf 3309867) (lf 3309867))) (node (node (lf 1008911880453079184) (lf 1008893186003435550) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115943859833552900) (lf 765699906710355976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1044932980823097394) (lf 16443580645) (lf 16443580645)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 123156241842204) (lf 1204363) (lf 1204363)) (node (lf 10846928731713944436742) (lf 7527172394363048755240) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259987013) (lf 7674593206973476683784) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1044949473497514064) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 756683904920027152) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 8265060184905422045248) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028331806735) (lf 738667308461096972) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577299093589848621104) (lf 6936741474914936373286) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 97317584773263) (lf 918817891967926296) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094107669) (lf 950352989393338382) (lf 4094107669) (lf 4094107669)) (node (lf 778329) (lf 6567779558648170446862) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 8560172052492199690288) (lf 3178761) (lf 3178761))) (node (node (lf 7969714099905612644488) (lf 954873077803057180) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956087) (lf 1098994319367241776) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 7674692292762348781588) (lf 778319) (lf 778319)) (lf 3539273))) (node (node (node (lf 4630814725) (lf 123158389325868) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 927841584031383596) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 1062924286098341896) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 765702100364902436) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 864770297587662864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637135) (lf 8265069196502723313736) (lf 11879637135) (lf 11879637135)) (node (lf 5436465229) (lf 7010528436916257636364) (lf 5436465229) (lf 5436465229)) (node (lf 17114783987) (lf 792726996664057898) (lf 17114783987) (lf 17114783987))) (node (node (lf 7674638256168252833928) (lf 864774699392434200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968418983) (lf 116009618112550) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 7674701296663068655630) (lf 2023575) (lf 2023575)) (node (lf 3522833) (lf 8781695112063214223410) (lf 3522833) (lf 3522833))) (node (node (lf 10478164998020038606860) (lf 139646433427484) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 1004417078730031164) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 855774099891798052) (lf 843877) (lf 843877)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 1008911880586788928) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 112158239719468) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 6272532573176966791180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 8781442902787499622436) (lf 15906676941) (lf 15906676941))) (node (node (lf 113809185431691) (lf 8265042144118633463824) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176731369638) (lf 1144030862041350228) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858317001) (lf 9002803818478277361676) (lf 114912858317001) (lf 114912858317001)) (node (lf 16376496316) (lf 7010609518202224869418) (lf 16376496316) (lf 16376496316))) (node (node (lf 117108257235077) (lf 900806791724777500) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136281) (lf 950356289404665892) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272217) (lf 6272631656766815633428) (lf 15101272217) (lf 15101272217)) (node (lf 3490079) (lf 8707718990081450033212) (lf 3490079) (lf 3490079))) (node (node (lf 106113677910169) (lf 7527136360068471586846) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624304800) (lf 7231754255613330292744) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990819) (lf 936842191719497770) (lf 1990819) (lf 1990819)) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 1008922877850550356) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 864791192066850870) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 738678309214519308) (lf 130305886871693) (lf 130305886871693)) (node (lf 909417) (lf 7674692301558441803812) (lf 909417) (lf 909417))) (node (node (lf 44533509398543) (lf 864774695634042904) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751733905) (lf 950349690724188172) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745107) (lf 8707709956493916209164) (lf 1745107) (lf 1745107)) (node (lf 1040481) (lf 8707664940288851722288) (lf 1040481) (lf 1040481))) (node (node (lf 10671546503) (lf 112155286667292) (lf 10671546503) (lf 10671546503)) (node (lf 12819259547) (lf 1004399485335765034) (lf 12819259547) (lf 12819259547)) (node (lf 1663131) (lf 6936768486617095995412) (lf 1663131) (lf 1663131)) (node (lf 3391797) (lf 8781713156148537688168) (lf 3391797) (lf 3391797))) (node (node (lf 352291) (lf 864783491727196200) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 936836692550746120) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 107762877497400) (lf 15906676933) (lf 15906676933)) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 139648916504604) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8265060171711282511912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 6936741458422261956616) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032745) (lf 1071984265401319528) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403045515) (lf 918813493921284112) (lf 10403045515) (lf 10403045515)) (node (lf 59927477755949) (lf 8265069192104676802624) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929432590) (lf 7674584201973245181964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1108019665060905138) (lf 9002812839971183280166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 97316510998665) (lf 83570937135128) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852204053) (lf 950349691261059092) (lf 7852204053) (lf 7852204053)) (node (lf 103367511432038938879508502) (lf 765690005736996878) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3326217) (lf 8707908134668730171440) (lf 3326217) (lf 3326217))) (node (node (lf 972865490711117960) (lf 954875276826345500) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953575583) (lf 1044951123972915250) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 9002857866071852417044) (lf 1827023) (lf 1827023)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 878307492667850806) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 900825483422728236) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 8560136001704948105224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8560054952304818077732) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 7084369458605781860368) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040468623) (lf 8265069198701746569292) (lf 16040468623) (lf 16040468623)) (node (lf 44535523123217) (lf 8707628891700623392780) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577781943) (lf 8560081977201117233194) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 900803496411463704) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 116010423418930) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 738678309751390228) (lf 5973385289) (lf 5973385289)) (node (lf 3473689) (lf 9003083062545895768114) (lf 3473689) (lf 3473689))) (node (node (lf 10551960965571011592206) (lf 7822176178857304195102) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 1062965523690389572) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1062939682751217700) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 1144019866924613667) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 1144027563506122796) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 7674485122781442850828) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584176538450182222) (lf 7010564478907416199204) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113810124972175) (lf 918813496874467344) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176328683662) (lf 950352988990685192) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912858284177) (lf 9002812825677532119052) (lf 114912858284177) (lf 114912858284177)) (node (lf 2089087) (lf 8707709972986590625834) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 86869471903772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825541145) (lf 116009483042852) (lf 3825541145) (lf 3825541145)) (node (lf 761883) (lf 6936714443421567451156) (lf 761883) (lf 761883)) (node (lf 3211559) (lf 8560226102284798001212) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454623) (lf 864777997927317534) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 720654014831771656) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 801737501433020464) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 123156242038880) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130965958639626) (lf 954863184614424630) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 121510062301325) (lf 801728703997820940) (lf 121510062301325) (lf 121510062301325)) (node (lf 909361) (lf 9002857874867945439268) (lf 909361) (lf 909361))) (node (node (lf 44533509398537) (lf 83570937004056) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089971177395601554) (lf 1004396184787566604) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 7674728317161321299980) (lf 1744981) (lf 1744981)) (node (lf 991297) (lf 1044931877552980016) (lf 991297) (lf 991297))) (node (node (lf 31337759285257) (lf 139646432804892) (lf 31337759285257) (lf 31337759285257)) (node (lf 104466222563482) (lf 1004406082405629994) (lf 104466222563482) (lf 104466222563482)) (node (lf 6510321741) (lf 9002803822876323872788) (lf 6510321741) (lf 6510321741)) (lf 3408193)) (node (node (lf 1400995) (lf 92367030157352) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 6125057697579801018376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 134151156957240) (lf 15369543845) (lf 15369543845)) (lf 878307490117713936))))))
set_option maxRecDepth 524288 in
private def p25300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150c27a8c448f031f243c047af89ea150c0b3814f030a1ce439d87fb0ff21d3c3d781c10abe141a7efc0ed03653f4e14085da9f9b0ebc0bc8f8487630ec43854fad8816110a627c42d189b1ebc3fc8790988f054c0da47b18fde1ec2622c507030a30ce3d787f90e7530be2d08c2987421ba260bc7af0ff21d425fbc5070f621fbc3a481b497d7182437347478ff21d1a575c58d0b612ba60d18f870f9b06d43b5c74f0ff61d123b4c16f1f091d762ce8fcc8eb701bc3ae87f50e2d1d0630b86150a711c2e35e86e880bf07f430b805e866f010406342098f921d020f9c5ed0cb100ce08680be8007000c7f08c2e800730cc05c8c0d00063fe461040039fea0dcc0018c29017230341418c33048607cc18d831d17d6313c019833704121d6c3fa87690e163f7a19bc0b9181a2ba45758c468007000c61980b9181a0dac7f940c98bea1b62001c0030ed62f6405c8c0d15d22bac0648c3d06e20dcc610828f189612243e680c48193000c05c8c0d05163fec61040c5818a00240644003986602e46068003062a2fdc61e4003800630cc10080b91fa63032001c003188a30cc05c8c0d15d60f0c4fb8231182e0cdc3748a4b0dca0ae46264003986602e460681f315d22bac1168ffb18423ff460b80030fea1d6c18d831d062a2fac6278c3d00660dcc1048c478bd617a46238c4b009211cc7d64ffd9866080405c8c0d04423f4e18d831d17d63f4c6274ffb986602e46068ff986e23fca5fbc3d117ed3fde2f6860f04be18b27facc33017230347f9c315187926f629389bc9fe316242894f7b80823dea23ac5791efa11d4063478b8f7e1e2a3b5c0b9181a0a34151876a9fdf031c244c477091215e27f6c235182d194e09f85b98082056213dc63b0ca509e61ef850107d900ce05c8c0d004600dc0198c4717d6143409f816080071da43ae827b04f216e4001821a9fd7154429c4fe98bda18b27f3c0490a1a05827f0c0b9181a0c0c619405f80be08aa7e9c69d1ef106b60d681ab00411c8e3fb87229fa317cc7ee4fcf8b261b62382c70500091c2638480049ef7031c3698f7c88030f8424384008fbb07ec7bd4473890611cc2bc47db83121c5638a87428ec30f84200471380be14e231cc1fb00860832107c5fd03f307ec10740b983f202e22dbc7130fb9084e3fa875c83f330cc0fc8c2f03ee30840fd8fcf17d6011c10985fd189e0dc418c8c3c817302e40fd85b70bf2083a05cc0b9185e18e4619470d8e1a1d8231cc1fb060a0c1c5f58c4f008e17f410940b98c7230a40fd80b917d6011c10985f30bf231243438c4a8ed73f4c610470b8c7609ea383c6410af116de62586390b6d02e605c8fcf184102e605c832d0c02313c18f8c328c0307ec2fe869d0426002c17f45b78d1630a205ccc33063e313c1168639185207ec2fe869d0426002c00780230086012c17f8bd9188e024c14382790ed21dac383870b0ebe02e41108c1681730f7c10c85b70c02181c05c85db189a118431f8c4a8c7307ec61987db17d60c147e88317063e18e46178c21187a313c116825704ca1a740fb85fd182e312410986050016010c17f8bd9065a08647f08fe58ebe3f8e3fb876a8c733f5462381fb041e18e41064fe1812609fc31d8fdf8d9e312a7eec1fb04253f6e1f0804b0bfe0ff27ecc3e1009617fc1ff4fd783f617cc1074f9d8fea1da25f2c6430cb11f6e0238c3303f62ba410985ff0bfa313c1838c2f027e05840ac85530b223e723e6c12317ed1e2629483408927164c24946998e4a1f9c3c44639808e2fac0218bd90046002c1ef81fb0b8217742f985f90bfa31246258c4f08c214041f787850f121c1c386875d0f9a1f6c31c8c210c760a54329463985660ac41568c4d17ca305c31c860300a607d42dd821f0d320cb417f8c2e9fab07ec02585ff04213f467e88beb1f9f3f3c6194fd386e230f27e7c317060a3f3a7e8c047042617f46198c4f06320c1c7e7cc3d06e230ba05cc7210f0a02e40a983ee9f9b16242a785ae9f9707dc029821a9f931fec3a74fc78be218aa7e2c5f70da93f0e34e86ac9f831bc454848d391a6134c2638fc091a73f0c7e084b711a53f0e26784c515613f0646d84bd11a13efe028860504353ef64ff862114a13eee139826b0be618aa7dcc0a30af126f62ce86e68c6b18d44de861f13c53ede3f28794938316742aa84e90b5d18d6310861d138118ce31a85bd0c653ed62ce84f70a9e14e27d9c23b045e303a7d8c59d09b211342544f998b3e3e627d7c09b017d1116322866c834f069c010443f888a149421f4fad87c214342fd84008c8b19142bc4fab8ab2066a7d4c55903393e9e3fc87ae9f4b161428281b31f471ec43f787489f4316040d985a70e8e1fe43e14f9f889211927cec1fb042605842fe850e9f2f15542ce84dd1f2e15ac2d64f9b8b3e102c22684d709513e6620584ac9f2f102c2ce84dd09513e562ce84e30b1616b27c9c2cb07013e466088c23047e30aa0cfc74f0ff61ce20cac19f0a5206527c7c175034a074a7c6c5ef0c553e2e32a86570bb53e2617684cf015e040a7c3c59b0346156a7c2c1a903993e0e2998527010a11022adc3951efd145e27a85170ab6141a7c0cf8106b60d2453b4f81926e0d144954f7f82d607027bec099013a15e27bdc04704253de609f82fe97af3de4017802917ad3de664e80251815) (q (ReplayFast.packedGroup 6 0x1dec3ec478d8ef61e32396c7bf0e591c763df871c8ef31f7c3bc47058fea1c122ddc7d10b751c463e785ba8acf1ef42b3451f8f76147a002c711000908760fa821ca0cf05ac0e0c59b038141962a385a78b2a169a804c5510b1e40222adc59b0ab50fce2c883f297d716845f550138b3a404a575c5a115d530362fe8fc287f30f841fc43ff87c20ffa34fc4fb0d3d08460fd8210841b07ec106422b83fa08aa2d9c59d0b6516c62ce85b08b5f16742d745ad8b3a16b228ac4f70a29144627b851088af0f9422b43fb87c20fea1fec3e107f912a62cf84a88b6b16742da441387c6104a255c59f0955129e2cf84a6895b167c25644af8b3e12ba373c5a10dcd1bae2d086ea817302e460642ff84020bfa7bcc2011ef107462d181d08397168c0e541cd8b4607320e7c5a3039d1bb62d086eca0a715548294fcd875e3f327cac5551f293e3e2d18f8ea0c703847d8506182f20ee40e9c5a303a5417e1c98f84a0bb06fc2b2849aa0b700e4043412b825602321f9c4f70d560fca5f5c6bb17d5416635886b314960ef4518505797aa32ac1208cf482ab0c7c1938e6880ef06640ce815500ed41562808b96a0a716742c584e30b5d41063c8873b030614740b3842b138e134c820505182e6066a1aac5a106a9413e626842481b301f436540d381a60364010504b82de408a81cd0010301400e0ec89fa8ed316740ec87689f0b166c0b381c08f271be437f8a6a8f031fbc3c947578eae1e041e5474d8f061d323cac3870db11d3e3a4873d03011c2e092848a877b168c1de870a8e7f02f4010450589ea1412374c0af036d0ec60a585870a96400a1aac3b50dd10d362c2903085d318fc483418ba07216740c583550346166c454873f05d21e5453583b1147a0d342ad83950e9e1fec3be838b07951e5637f83548e7f1be41aad039031622a41aa8a491226059c0d1859b037a15347c287390e7e1fec3f2874f0f2a07041c989130a9a187c2c6859d2096149c374904d8de2292a825c9130b3a16c42d681e9096213a42708a3f148601ac824c40508553e46173872e86ab22a481c8a490c3e155c2ce904914962bac1d881e314620d5445488b705d60be477f86331f2a3e4452050498de229225fbc58717ed411e1f484248e1f00143df870ea08b059c0c24a35916a02bc51a4f7f8b360e6c7bf50438b420ec27c2c16706ce40ca3e4c7470e61062e81c818b1f091ed63e487b49f0b273437f89c68e6f1e0c39b47a38e7a1cca173c7fb0f45062e0c588a906b2062c81f83b31f0a077482282f911520b9c82150458dfe22ea821d0430aaa3e540628cc7015e1bfc52b4f858b1a16747c285290b61410e454808d1846019403489148e8700e405f418b8e8629220c0c18b0a3606023a1c1a90b1a1674454903f122615341b383b30de2292c37486eb0e16149c29b852d0cb628c42d681d30af205a425884a30196111c8198a430e86165c24e87830f5541060ee88b6a07f16344dcc59d03b226e23e3c4c30b021654224903b0e5e1cd43fd87e50f461f1c24d85190b4d40f627a854102a61a9c2c28506a01313dc804503b815e12e40815039a06a1c0c81bc6ff14cd40d652386fd14911f8e3f287e28a1f164c36a43f387e6143a819c14b030940be1d78179205d40c60a58c44a05f06a4816c5a31f0a074c06e81f0a057150c8164f91818a02bc6634a019d3a09547c849f78b261b6a454c8a9205e28041d289f69ff31a8436c4fcd8b4605e40d481d298531874215433d8a6a14cc19e4bf7815e06ca4ffc44d0af10cee0a985850d4e2fda19cc3390a6e0cea4fec6bd1fc127ee2d18fcc93f316744dc407d9f4e1faa03bc07d00ee00821d2c5a10d7a0e9437449f589ea0fa428149b98aae16c24b1c663120d1ee63fd87b90a3d241e35b86bb0bb51ea63f287a8915327d44b189fb13ee3fe44dc8c29115240ac4fe81e5120e27fc1ab854d205627f42ce816b0346166c8178a010296061439c87fb0e9e3dfc0df8393019a27e4375502f8de227fa814c067031130a64ff81e718513fe64ff81df18531bf44fe49f793ee1bfc4ff49fb92c627d44ff8ff9137205ac814902f13ee30a44fe85570a9e241c4fd8357029a161462286a10b1a4072614d02f13ee149c29189ff0de630a4500502f8a7605ac4ff83511f0e1d3c3fd87390e0227f42ab854f120e27ec816c14d030940a681589fd204b16745754ff992c627fc4fa90251ff227f42ab854f120e27ec0b48357204f16140a6900d8d4e31127fcc52713fe3fe4379900d140140962d190291402409c1d5902520571bf44ff50278b463fe481350298b461bdc813caeb13f940964fe85b10ada1ba429b81cca047168c1db8f84a043037c7cd4fd3875a0dfc1c082fd1fa5407e307862ea03b0e4436c501b85ea0f5280cc0670305405e2d1839f1f093fc627b8ff08eb31e0c3ac50159bea382c18e8db4a027162c27385aea0231f1439ec7ef0e79403e28f87390ff61ee2806c5a107561ba2805c04102b2005c06346ef8b420edc377451389ee144a804c3f10a1d401e27b850ea00b18fc0f95003830a40060da87cd8e8e1cea0cfc1a302ce1f340e0408f833e0612046c08d000e023a7ffc58d0db13ff62f6862e9ff7198c33485da9ff31c0c4fb49f98cd627e27fac15317ed3fce0a68bf789ea2fda7f0c5a10dd11ebe1ad87ae988b) (ReplayFast.packedGroup 6 0x51486dd0b30f4943661f481530f9d435e2678449019a06fc3a887550f361ea4234867109391abe088903512e607644e381a30b36078c45b85570b163e542d68a3f096213645218405019a29242a486f11496434435786bd146205ac3f281bf0a3e1d542b087a9093543463738fe10cb60e4c868849e9eff068c7bf50d583460702209c4130a7142460669090a1a7140c827846aa1a31eac3ac81c2a19f1d147e482e7215342a40df50cda07619d423450cb8bf60fe2864c04f0009431e04b80bea18b14cc22150c38c1a3e32860c40b094d42fe0d181b4832f149c29b8196a17b14dc0cc4fbf880a3efa85dc3ff0bee123a072c1d301c60394010469f8d8e37f217ec2fd0d3d42e62ff8760a16f14dc0ce509fa13e1412854c51d0935427e1f38440a13715940df4913881613ba387c63f0cb1044681a870f022222dc48984d3099e28fc8298a40922740d4387858d21361c3c81a8a490b1a427c4898111116e25cc522814d216e28fc033861d189e29042d984d91486101421587910f2e3e9c38a90a8a16f1c3c81a90b58b1a3e7a859c747036542c68088fb2a15b05a41ab902aa13f244c2a68a48989f0fa42c18c4f0a09427602283fca137153c2d8506f82ce03340c190598e7a1f92061c0970185410620280cd20821f92826d06f0a0d41063c0842a9f3f15542d847bd807e0222387d09b0962044445b89130e1e16742d485ab215a2904524854d209a291427b909d20b225cc2c380af0296427c3a4874b0e8e1ef43cf8f9f1486137451f80670c3a41027cfc54d08923e7c23483e7200e1a841b186830d9541364898a490a9a42b4520909b0e1e16a42ce8111116e160c826852d12e602bc0a6909f0e921ec4282850707d21a8451f90ad1482426c38784dd148611244898973029a044445b80af0b0616a425886d90daa0e1c32681bb08d242be3cf874aa09b427452490972099427e0dd81b3070e068484f50ada1361c3c2588111116e244c27184d9147e290c033854b080a292430e842b0f2e1c544b990ab82960d8c0c050a9829a161482ed05d03011f7e0b380cd0fbd429e04490a580260562851c7a90ea942860a78c44a13f1b6c36c85790bea190432c509d822207a284dc70f0b1a292408881e90de216b452590998a4e425e1db8fe08f2b1e540da508b808202fa83dc1a903a541b600b8158989b00e424647e7989a140a3f2c7530f4e1f7a387c11103e1129632284a508ad06260b483490311113e0b48357031110a6227857882231c3c258903502224202201c097018d04460888a41206a25cc2c3891303ba271c0b3870f09621f942638a3f010629242a6814b0fce422a088d0350e1e12c42c585b3122640d40ee89c702ce25cc2c5870f0962425c521844d213228fc2a58a490c3a41b40318111023a3ec4246840307ce10a43cb814b0e2a060a836c70f096240d4524907b20d942667ca9034a12f40d438784bd1f2a28fa83dc9130a9a40d40ee89c702ce25cc38784b10fca161483d814d0fce060a84ac167034606fa849c7c11f9206fa848c1b3211f1dac0df507587d21414231904f8f3e1eca7d2c583209d1c3e387903520ea139c52084e9147e138452189130a96292430e8fa5080a25cc2c3908f209f0fa48278504a11f2914846c54f2049422e1b1818498531014614508982ea0082843c577095d41d6489907506c62922842c5fb07f9420e22684a6a10316342d9507f8aca126a83ac70f1bf141c662684268e1f244c52483630e1d291e32686d68e1f291c4b989131492153483881dd09ce13a427089c7148228fc52181a302ce1124202814b030a1ce47e482e7038212641c9865b0cba1bac52545bb8e1e16ea523c91314920d8c523897320ea292483681dd138e244c0b3854d03121cec83ecfa72079291e4898a49148e0d8c48989731f661f1439e90750296060283ac973149241d40ee89c720da41ee489816700c61f942c2814d0fce0d8c81550798b1a41de2aa85ac8fcf068c39c873b1f921d1c3f35075922629241b19071a0e229142c884f7122625cc5238fb30f820b9c0f690750a3a05a451885a303523f342bc80cb01be111c24d8a42a0eb244c4b98a471f661f1439e8a492067153481950738cde1262838c91312e6291c7d987c31f4e40f4524506f9866060a836d069148941ae04d80c6a0d316242a785aca0bb1b142834ff5809617fc7ee4ff3872627f27dfc44909313ece2c090649f4b052c4b94fa18b22401a3fdc0dd1f991fe661985048fef088419c47e7837e06cc06580a70fcd1fd623785788fdf162c2d647ed8cba12623f3c2f302651f960c589728fc300ec01f85108fbf165c82e40778aa601da3ecc5851fe9067e2cd819e8fa316147f947cf89ea3e922cac5951f411ebe2cd87ae82ab0c940aa47bf84723eca3c1c2411f7d070e2cd81c2842f07d410b421b83ea086a10fc1f5043d08660fa821884fb07dc13e427f83ee09fa1f5c3df07d50fb61ef83ec87df0f7c1f7450989ea142224dc5970935141e27a85068a0713d428141c78b36071a0dfc59b037d07162cd81c4893f165c24f44998b2e126224ec59709391dce3c187728e371f9c38d47118fee1c42384c7f70e111e1e3fb87868f3f1f943cf47358fca1cd228fc7ef0a3d1ef63f787ec8f371fe43cd47778ff21dda2b3c7fb0acd1dee3bd87e08f77))) (q (q (ReplayFast.packedGroup 6 0x6c60d8855f0375427e02280c2a137011c28a5091808e012c28850898726196c375490192021f0a2b0c561093141d63aa87a90ea6166c06684050a3e158424d50738cd61baa82fc0af0b0e42ca826c54f0b12401c8268512a0b7144c803813f209b01240ac50398ada0e0281ac0af09920402818c4ad095614d42bb81d2a023190422b41cd8aa2110a0d3c5c70c5505de02080450a21034e0e680d281b717b413740d381a607340e881cf02ee069a06ac0d501b60082806c04311153f7e858902a92c73f844b186ea988b06a41bf4c178352073a541c5290a6a1102534c6bb0d6e3e2a530c3eb0f0e1ca252dc29b1c751abe2e786ac839b06940ba81cc8acb0e7c0e744cd8a7a161426680af0b4e16543e185650f363e9c23486af0a0d295638e87d6949f112424e494f8de2253a525c6f111d91dd60b48774949305dc84447ed898e112420287ec948b131c224907320e928ee06e81ce9467162c519408f829a150c0d1808e947313842d94a378a82152449e49858d661ac44c240d98a8203642834a358b0a05a48184a3389ce16ca518c54d00ce113a4e5c5cf0cb1071e4bd81c69393160c1f490d2811f05ac0479066886b101421a49c599ae0a34761491d8a5216c248dc91b12e2247475c82a3195d25c61418299052e32d248ec28b051a332248dc9151c96324c1488e32922b2454648829d1c712466141829b052e3b7a48bc28b051e3c3248ac287050a32623f5c2830532330a3f4c8b50c56172435645179e22335c1488ec28837011c20bc5fd1fb9061e27a84170f5a1edc7d387b90e2a1fac0c3841b0d9514260b3808f1f091066378894a882f13d428b85090832061c39c87150f721fcc20b4419883210843dc87e90d9510d6033906e885f10d421785388c1b18343058538922317f435649018f3611a2479c58308d2413c28348b98de22a0a45ac5ef1495222e2fc8fdc906b05a40c2483387d214123bac16713a50ba67f18774841323cc21d4189829625c20b1c747036d05760b1800b02b9060e82f83d480fb0824088818300fa246c0c48a39074a29943788a62831316340ef89c902ce079c45c888b149e152c03382e914ca3dfc3a9873d03110ba62c68833106a0ba2445c1a30aaa3e542d68a5509ba161c05790d714b50ba61c883a105d2407203ec1110306077c0f3820900fa1bc448f89cd0b1a22ec4bb879480fb01f41d281df03ce248445e89cf0f2a1a9c535479582ce068c2a1814d0b0a413428387ad0f6e3f243a68fdf037d159e2b387448d5f1a8452345038a7e41d203ec1df0d5e2404488816b03ce222c2c68585123e15043ca89150c3a40f4353807d0a051e560d185551f2a16b448b84dd015e435c48c46af829a16140ef86af138a05a44e6835720191abe2a1814d0b1a16140f381a302ce24743ca88b50d5e28cc033904d0d421b1436c8387207122d60b3814d0b0a0d5c4bb8c448f2b05342c28a69116a31143ca873a8d5f059c0d185550b5a1abc26e81b3139628da3cac6a10e8e1e5248ec1670a8605342c68585123a28c4528806712ee4132518c1a30aaa3e542d68a5709ba02bc8488a5c9397033484749798382305c283491d83ce22ea357ca350b163e542d68a33096213640338a37080a41ba0c1c183148a29820c1c11103060e94216ca491462299a002c78d0009062e02180be8307062c1048183123a1bf448f4183822210b40ed897914d240d40a685850dfa292426a883b107228f41d58fe10afa05a41a986eb0a4e14cc35b87c30f8a0e444548fa70e7a141c0c186a100ce1b5c528863f0d5d25e60a6858512f228ec5338169201925e637e8a3d117605a426a8978885b04440f580eb085a272c808903594760d5c53350118dfa0d2451e49cb829a16140c28c450e721cec39e86a11f921d1c3e290111396068c7c281b507260e1c80d50118dfa40444e68387217d40462d386fd09963f3c52b4ff980f6008245ac8b5215a22ea534c8b506ae22ea525c5ed0dad25ee851849e92f30614808857c92eb1cf40c14971869206124a9c05720b523ce01f876091330f942bc4417882e1b2a3f8c39d07a915f62be85a6841304444bd81e7113223cc4bc85430b1a25f44a9897500ce18741048a4b12e108261ab86b3089e08243f886cb12ef1a8480e495392fa16340ef89531f2a25dc525c3a5147d25de4b8835712ed28fe378897e92ef25dc2c18167203a1a84850497b947e25ea524c6fd0dee29aa522c6fd14c5290629b81d2947f1bf44be4a318de229a24e3c0431fb91abe35789738c4e18a42ed42e98db617d47f082e90dd522de31f85da90630bc41ea482f819a426c24e46af80c605fc84f4667819a06fa216c16902ce22d40ed89c48317062c48d854714c1062e2a1853d1239044681a81110aae409481a811103c622dc4b986af148202bc06281d9138e155c4178831099e16342d6818b147e13b452486f10a921874525842d148a290c35486ab0cc21b9c35d86bd1f1a28c41a58ce68cc3199c33085da9487144c80386d502ae0ff62fb83fc8a071acc1a586ca885b161c0d183e90f9e051428187510f221094216851d00c607040cd83930a6e3f82281c7471f4e06dc28183871ff1062e08890350aae16342d686af03c625cc0c588b71482133c057858703b2271c0d184dd010a290c22480cd21ae059428e8fab0936) (ReplayFast.packedGroup 6 0x46ac14d82831ddd46ae793828f1d850666290852f033142f629390bca35305c403051a7a16607e48d2c5fd0da9468e10081fd067d238e221843d0be21d823f3c0550072022a03ac4cf099612dc47140738fce1092000c073000201d2627c4c70c3a313a48ec3b3182d074684c9024839f073c0e8856d123946867f089630a4e3f128cfc6bd0d6e0bfa0bcc179077207428bcc5250b5d12b6070866b0959458627085af0a4a14a42548577039520ce2c188328dd3161c374418982d20622627c53f189d1b2e2a686caa28b04b48b05137898244da88bc03b222d25c618f9144922f0a0c48b491592e22452227c54d089d42fe2c090be92a717ec8bc425d84ba254a8cec6091fd144262c59108a1fb026c87e50e5807a439251bc54d146d075e0b781d6a2fb153c8be51078aae441a1f9c55107e53fae0f2908c83af075c80b44a589ee3faa050c57901421292365c6b306ae1b2a8cdc1a90b46164c2bc5199810613aa8cbc54f0b12401a8c4c3e107c6172c2e1855509d210ec21e80830c59020627280809ee73dc478c86751ee5449e6c38d930606358a5ffc26304211efe5ff91890f7e38c41228c18a24b449c8925195840643fc1529120a3270de42bc5191899227228c7c6c91c7d461e4bc8ed305363ada4bcc283051e3c02480c58512f115fe35e918685df15fc25a844912020bba040c3e107c602042ac843ca31b463438086fb110d463642e86f310c9462e6638ce9051232ca8c4cbff1856394c1198e9ca30b09948b55183a3061c0c2ed8fa5230a21728c3c1730a71461622a86f7110d0eae1d5903892f3054c0d18978a307176c7d2888095d30e2c5745181816606c2574c1530b0a2ba28bfc39d07ad3e9637f86fd0de2220c42c8455875240e206bc0d708aa12a2522c4050b0e152c1f4814d0a0a3e943d682e7148945f62c48510a2f708841d68340a2f314341ff47d18a861f428bbc55715d52d968bb8b6516fe0a5c5aa4b65850a2d928bbcb9316b20a2c5bb4401808a17dc200517588f23f6a8b9caa9154a1bcc5535171859e09ca3c1c1f50f05254e08f895296cb0a0c5b2516f8086444a8b6c12303dd45ae2f98baf808608425c7cb8f05422eba8b4d16916062c3414b8afaa2d345a45ac829d16c945a614c82a31725459e03f81ec84cf17cc1339165807a08428b1c5c70cb1458613482f8a2bf015c309822a822b167c2ce8437022a13c28aec4370115456e16083d4a2b3263c4c886f31325455e08e819aa2ab183c115515380ae015416c51518f0241228a7c05104354536028821ca29718f413e514980a6086e303821aa28f01fc13a457d834616040d942ef8a7a15f2174c2e905dd451618b831b1cfd1a6601883eb0d3202d2174c2e904f9450e03791418f1a1c7a6c0d1411b020c8472d514186160c246ae4a3b874e28ea89fc55703c6404a51dc1db147544f60738fcca27714dc37382cf1fc144e634e82fe818700e408480c29563132c5585137896e12f45594ab18982134455849c98a7e272289accc91c960a9c786512d8c8617e432c50fd8086031a81ccfe10d6e0e4489690390b8643f436d86d70b221ab287ed0fd0b2644b481c85d10b861962886d10d1cda38c411e8c0ea21b443411882491831443661a82331d4543f62d0912d20720f947f0852d0af244341bd90fc86a70d4c1a6510da25a40e47f0801f0d6e0e9417f910ca26716442c98760a25b07fc1c8912ca263003400c80bea25f07fc896c20106f940e61c8903907a9439e2fb85fb0dad304630f8968980718744b44bff9806091c11d825317fd300e601824d046a3042601d0e7180544ae72c82a319ad448e8918e7919ea0a647855123a246334414b8ca0a2470a8c14e8e529b932fe46e482331b793ef6454861f1f7940e681c8962a2230bd406250398722448c2fa86d9222240e2894d12922563b1c1518cb0a2570a2c1468cdaa25338d472e82911929449e8938e77051a33ca893c2910516327a892cedb19760a8c71e512387221bac36d82b3207143fe89190ff196a0a3c64c50ff852a43fa891ccf71cf60a3476f5121a2420a441518e40a24332fc1458ca2a23f0a547b0511d821a049c254511b872220c288cc2350476392a88bc18f010d44562fc90a30421444e2fc8210a2230acc375510f815e041a886c39106f921064208844a2170e441ea510989b216b2883c1e52049441645a862c899b0534266510398f60a2c63b51019cee33cc14c8f08a1ff0a9c71c50fd87221bac1be82b307a9058e0b18750a1f70b2c0e950f9817e00e4020819aa1ef18fc2fc90a31fb943d61418289050e396c796900d19b143ce0a78d74a1e33df48454fc58b221aac7e29006a1df1cec3a381b090831bf442050ed9c8a3a4c1448e58a1d7329c74982a11cb143a61478d50a1cf090471350e584c60832871d0e321ca0a3c1468cdca1cb398c14a8c94a1c73b2471a82a71961437e86f90e31dee0a0c73150e385120a3c72350e1802e058286fcec91d6a0a6c71a4f399efa05dc05f4d879e72361c733831f1ab5361e18e831b1b0d3ce67978d81064e396a795d0df1e721b1479550df8d921b0c7974541a1be32541418cc48677150419d50df851a0a1c72350dd803a007c48350d399623ad414c8e3481b31a9c06c50b38bf207e2858c04102c1428e006800f120d06ee2c380b30371)) (q (ReplayFast.packedGroup 6 0xc22794cf29060e0c7472e4f299cd20c44794522384ca3f5a7b4c6c51ed1071e20284bf019a071a623c585188d46de262923e91d3075482545b583b216d2473c0270bc2108428083ed11ab488c312456583be1592464c8d51192239c22a88e891cf1bc4473506782c2066a46ac6ff11cd10a621485da915b05a41ab81848fc3052c6374757868a1d5c83345518a5e14840cd45158b121f844e54513a36e145428984870aa24272448c891115a01ac03288d49123224449e525588b6107c1f545b58aae16d2217c42f0c65448609380c495b3171c3174aad95b21bfc37e86f11559022e0088009011543fe6f1822f1b8d427e87f912105520a4c648476f81a21cb43b740c3a13e030c21e4835869e20d283bc4e920ed494e0f189f8a053152c81451e1819a48fc8f0522f83ca27e2854c2e71f92068c85441cb89c2072a13dc28f04f5423e22984ae95b3423c37c870315b1423e9178aaa93e327bc37889f08afb068c847857c837311a485781b8a4a328b451586f7145d28b637e86f1145927060ee89c0a1f70edc0d48fe10dd614dc87d524f8bc610840009141a2820faa926c4fd09ee058289ac6d30af140f6027802501da01ba7dcc5e30f063e4e1f587870ebd3cc681e81530f6e1d340d84741a26a1d02520c3b7035216847dc40a18142290228dc51b0a3a10aa797c1a91f261bba026c55100990c261848e671e620c547974309861239fc1818f4a86130c041848e7096932d1c5a48578a4733924736823b1c5535766ae83131ce144d691c9135052e0a6467b5135a472334c1519134a4730a94153829b19911d063a0923919260aa489a5239853e48e23a0ce5519460a7473d44138e82104a8b0c3c106ba3e0281dc14b033d3ac61738fc91d613e467c8903aa19b164436a456d827a05620e5c0df22c207742b5856d095214d40e5449d889212e40668587015e068c0df849d0ea21d543cd8735219902ae1ef875f0eca1e1c384871d07d602ac037524b804a177c230924988420faa923c0eb244a134c5464d899b12364c1918d5ca48b05342845243829a067a920c6f714f10f2e1a283caa47f0b9c7e4882ea2c307748b048338a7e20ca3f3c1090fcd061e2a581869e7313dc79c4a438b22290a83ac4bf20e9436629f90d8948b12dc522523d85ca041291dc70311991d6638186f7119d1276066875909390dfe918837ea4730a8464c48ad915a019c50c52378be61f7291ac41b1fe21b72692c36b06810fde20b83f71fb9317e62f80f91a4948ce4588067143948c627e84fb05fd48be37b8aaea0ff1bdc4a84a899f360afc26b41c589a22a220e1c2e71f9203340e281c30a3a41fa916c3630696248a915c5350681035e26f80d695071564541819a913313e444c522985c6040a913c18f04e5489626884d5118546a627d86ac89b7038426d844d095527fe11191a88b77167c4ff444b889616ea911c7870fa920be066882f0a3a127a910c0670005135e22684d72181487e1da8962a43b0e8c41850a988923ac606690a89893312474382331d612a262608a8883770e3c0dd50b78a4e42da90dc14d0a0d409e0b38363204d0076006801d02b148667be80c6a42f144c28a85511fb5485626884cb150d1d862fb8760a4270d8c1b08908a4230a3c6e94f8d808e0582494cbeb23a23e3436a435186a20d9449449538092254a3d7c6a70f5d0ffe2ff83fea41f011c106520d876a482e57585271fc10bf635482fca413053c4d85207876a1baa902c9932407410c4c052018bee17d480351ff8082056a3acc7ab0eb206fa8fec7cd208947ee32d8fbea3f319348c5829505423ada85dc0550041157685d848c836f15740db475d89ce1d728fbc587016606da1fbc3f70a2947d60bb80c0809b0fd43f08177212201327dfc4b31f7d47ce0d68578a3e319ac8eb50cf819a112486781b6a3df187c30e8a08a3db1cdc3db51dd889247627dccfb90af118ae2fb83f88bf72fac3154209881613742aa8209087617ec8ee86dca08f131c82351e7899e02c48f391d8a3ab15548ea4fb99f720e048f5c64908ad47a629686e6a3cf040c39b87a0a3cb2f941c051e38e5e04128f0c72f0205313e0338c4ea3bf05148be4fb58a9e05dc4e5420989ba102c2aa82091f6947762fb85ed0875476e3918718a3b3133c058865108d1475e35e86e6a3ab13742d651d3810647462f6862a8eb71e0c028875aa39f137c7cc51cd9e960c847384d819b0239a4794830f1b11300e3a0822a8d83172c2ea86c11805472e2e185cb0c554726306862aa38f05cc1a04891921601a444850b9809642e28e2d0e707f1470e5f59104a10b17d45f24ff1808e222a2e9c5c50ba619624e5c54f1fe242148be446b8b82272a233c4670aba11aa185cefd06163bc2206c5ff0fb901ee206807b088146fe8df8dfca38317f45d751bf9aa205fc5fd51bd9e023d3c33d8f52a377059c33351b98a4615e28dbc5f50bee14528dac3a10dd51e26293878892271104489843ea1a3033486840d78816035a8d9c057011546c625584af081613ca7dcc5a11f720e02357c5bf0d5d0f4e17a83d2a35f149c294917a9f6b155426e8fac8f471e8c083440f8d7e103c7da4ff98aaa1374205843b088600fc7fc4c119caa245c7604c0387c613e429c46239822188c60151ad9fd217b48b151ab85720ad437650eda1da) (ReplayFast.packedGroup 6 0x36b4326927f24f6010c2f2878d0e3e37440bf8ab5084237645f9c5f3138d179601384511b5a193493f927b0086105c6ee85e504f210847e88dd8967711446d682671bb22cec3438dcc967711448728dac911f022400880be8117047c01c808b017d114610187050c9a114438cc31b17fd14362c9848a88a30a6c1478dcd054e31ec2288bef023e00e459d864d21d2031405f801702c2142e2c78f7c88a30a3c1538c7b053637342f4864d0406018c014850d0e321c141248bf31a82010463c8dd7083e223c06280bf002e114418e81610916142c6ee4c798082049c06280bf08fe005c0b081590aa60674803817322720c0c6e7495384be407a447c0eb021a049c68a8dd7009e450c92a450d851e0a9c63d80630c9a2fcc6a0850d111e4842286c0450a1a254c0b0815d02da3ea2019c09700652fce101831b0e092ad60388001009e03ac8638d148e33350c6dc47059b660a3c6e8413b841e106c2fe8417138e08b4011804b007a1c6493f8bf32446095c63c8ddb1aa2384455a8e1d237e372c0fb809307be181402880710e2e084c382914d02760cb43008df098f30a546a08dd51bb237446e28421249605fc0288c638f1a1c7c0384719845a318c93d8c89190a2f2c91182570bce321c63c8c81084201440bf80710e321e1c32883eaa137426c6418c7b0526322290bcdad1b7e0a4c6da52119bba0a3c71150e996720a3c5a64d439c220a3c6ea4bffa1d235025fdc2bd0dcd295652a82a5242129566ed828b1c0d23ee2d08aac835f06bc47d828d0bfe0a9c6ed86cf111e37720d7c1af1a8629548728bf397f60a545f74a55835e350c2fc899f03f209945f98bf90d92237a4cfc03d17fd23ee0d78d430bfe2fb46d688fb1b7a09a41c882f891f70a544cf8dbe835f06bc2ff88fb052a0a3452a8dbe933f1b3c4cf8dc294ab36cc36792811b8523ee0d78dad054e376c2ff86cf11f5267e36188de91f737740d78dad111f0c746e845ff8bfe36b41518dd28bff0a441468db48bbb189452a807087e7106c3ee85dd0bf24a0a0d7c3f300c6350c2ff888f11f6374c4cf8ddd083635040ca928b035e05fc93e499f911e37446a185ff111e267c6ec86c711bd23ee85c8dd5133e37642fc80630fba1b3c6a081951ba23774280817f0d8e2522447cd430bfe267c2fc83f32172018c1489217111e385470787dd1a9606546fb817f0d8e23ea90bcd43133e1b3c46f92171c09223e2ff83f31fe2223c6aa8d4725031b1446f499f84ca46b247dc9410162224a447c063133e06546ff817f0d3f1a7c05880b311111a7e44780ad11f517fe6a183f32502488c94885dd0bfe1a7c941d223004a011c941820d045a095c46a82951c3a384455a8dcb0c0a014431287d50fae1e1c38e83eb016201ba46acddb1bb237546e2924b0842181446a469f80c61a7a948d22300c61f747ee804b0d3f1a7c14a928f9a823774944c31f1ba11a7e0ca869f1c4646fc7088d510a022522940c41b181a4a0414a8dfd1aa20c146f852819a8237441828dce87e7350c1f988df2502488c94482951bb21b246e852899c3a1b246fe52818d9e488c94692178d924a2a46fc8df015a02c44d143f3a5020fcc46f4ab59c3a108470843f38162164490b87dd0bfe0fcc8038ab50aa6019c4a05281a5024a0e9419288a51b37641488e04a51737441488df4a5131f742f985f90d3d4a0e14a8ddd0fba17cc94752818b22485a34fce230d3e387284dd09b1bb60a44703509b85520a546e94d43a50203146a19289251617e494187dd009600f494682871a8237545f780f90d9e3774280909b11914a3e6e886c71bb1237e46f80b311454a360628d4325124a0494686cf19194a360628d4325164a24941804b190a4a042fc87dd18c6140494682e511914a36350909b8da6426a945d28b18f60a0c63b528b85320a1c6d65289a50a0a74943c2871ba54a16641828518f54a0e44592809a8703149408dcd18fa0a446f186d318fa0a346d782911bc61b3c2fc87dd1a86222c6f5909b009637944cfc501119202b4058899ea50349fc062927aa4ff49fc15082951b9949fe6ed82871bd149f644480b111f549ee63e8c89051231ea93cc0cd034602b41718103036f1cbc3988eb10e8e06da0bcc1dd02f145ee0b9917aa4e749cc419509b8096426a0bcc0dd02f149de0f881ef02de41ea047c395069e023a24fc405097e127a93ac14d0a0949ce3d682e71f7d49c60d48578a4df466c1c8839f06fd499e2c2921a8e9f052c3a781b0a02f077c80b852924cd49b62c584d9091949ae2c2814d036549a63e481b0a4cf077c81252498b2215e21bec37d070206ac89c50cf834602bc25c90ce9f23078c8bb47d98a7a1f62773c0dd1239060e0d181829c5f178c9244d3d83520edc1c0460d8a62149429a852b0c1a09a4218862e9a7334e47178241189134e6101824d1891126e2248f9109352f9e69e8d3908422f9a610cee7084230825ebc02b17ad273e22a89cf0de22732932c44723b1498e1818f3ca4c308040ff83848d33108434c457f8b4215fa92fc2951c6549762c685aca4b71bfc088503b8b1a27e248bd03b1232245c75c503b9c9639ec1448e389203150c0b381a302a640ec28483191201496606285931ef93da63648f68a39b092411e8e2c9b133aa41188e7682ab36240aa91cca4af0c8c72d430d861a)))) (q (q (ReplayFast.packedGroup 6 0x79c92d43e7885a0f9c03e917d028a41a4258908d080a073c2a48713115222ec4908a5909ce22f437f8067022241bc28648bb8de2073a03ec1cf0e2622a403e8a3e915310b438988a903ca10ba454d03b085901f60e7871300fa0606378892080fb073c38985f1039e1c4c21683e90302019c45d807d115218ec27386f1117922ee3898792830312f40c048a9a10210b20c0c1cf029a16142a488a920921b2436181811866486a454c7910f2e3e9c38a905c8c77073c389863a839f1c4c21688bb039e077c217c79302210f6e2c2854b20e249d20e7c8bb085a40fc38987931176247c216908d14c61674088858d204a20e47cf85210a4e14a4528897b074e073c1ed82f1056e10bc4548fbd011a469c6e4497b8396139c52e8a57148a25f22b1c4050cba03344bd86668a3f41d428f85630ccd350e1ad814f208922ee4e6842d1a86298c84690690e2629ac37c81111fd6079c48f897d1176059c0d1814b1a96295c24e8bf714ba1d2426e873d14a2353e2a590189a9710b46a18a63211a1c4c53586f9022225f47f5891f0296079c45d90690962153c7ca910914a229742a584349a871c4c535842d09fe1be4088858d220e247c03e883902ce150c7cf84b114a2350c52b84e709b222ec52e80672082197434884849a871c4c535842d09fe1be4088910700fa16347cf8a511072247c4be83e90a86068c0a68a450f9e297405784e11175350606684bf080a059c82c902898a7162c9174bed815e314a389c71317d934568488416907310b4834807d0b651dbe2a580672081058e2c380af0346058c2ad47138dfe1c4c4e690990dfe10b438989cd12fa20ec41c8aeb03ba22ec3b78a631f8a29a61df89628edf10b481f891f077a28f41a78169107620e42c6814d069a40ac350873b1ffe1b543a38387036202bc84b8a6914ad0f1e3b783c708e91c4e37f897d107620e48218a3d15d2298c259c3b52341104e389841280e714fc1f484b3080a01ca689c14d00ce20cc8f6910e8fa3068c3e84c858ad631ee1c886da8383068c85f876b038131e634e8f7898c73f3c2354b3b8076429a216cb3b08592fc61ab8a3496772cec3818bec97df00ac7174bed88aa044259dc455206e044259ac1590a212ad675182471d31273e8e68c1491ab17548c1476f8346150c922476d8a8e0622382c6a11ffd03660a980d88c771bc452c45f18de229922f2d0b3041e1b5a06cc58501b114360ef89ce8a13079c51c4485819a48fc8f144758b0a490a228c587219d04ee0d18508819f152483a408b86de1222002c0531f96033c39687648003114409d8295090a31dc0028db90e0a0a246d7864d242e011459a8b330c7600cc0458d1301d6047c0938bed1b76013c3b78dc10a1a000423a91330be2235223ac04508e90006689804f012a0dcc0d5836f1b6236dc197827f0eda1c3438d82171b5617940378001004e05f40ac8d3e91ab1a146de450d847a14323b7c095092e1dbc13f45e5882a108c6de85f112a5143615c8daa890b001409d829505123fd46f28c85090a38346fb8043082e3854093850d063e352a286c043082e1792242c295190a0a246f291850d0a383a13cc17f004e01c209cc2130f05022e02280c5017e12147be4005811609e409d828908a214346d78705000a04e46d582b90ce2370209ccd3f02fe0a5463b82891b5e00ac2f38051047a04e46dd841f18c6495209ccd3f166a2ccc0938305027236c21fbc31f1b8504e6062847108fe0dcc2bc400588a2143409d829518ee0a246d7808b008200cc689804f000a2cd401585e711aa05f40b084ff0aa604e43c6871f0b223ce4075812700da107c6dd41398056179c92a83f707dd001601585e707be07dc00b8139017e04340938d131b760254027800524a92356020802b07be07dc0ae900b02b213fc22c801702720fbc05f878d021a344c04a90c88a1b022c031868304f204ec14a82890a1a379c6438dfb0086105c71088d50fba170431c8257156a0c1c6f74ab5827e3de40ac836b216e471a46ac043082e38846fd831f1a9d143609d82950c9a2fcc911927a81171a0c09d82950512022c2868bf1179646145fc450d84ce43946f3408b88a22fb422886831b7a04ec1448daf052a31dc04584370072047c1f3864d018a02fc04e850c811709a404545e5818a02fc23f801702c205641ffc553200d0fde22c91211b7509e609d82890526114432692171bc609e4131826504ae2fd47028dc707e7108401586511f7109e6326845107e6485a09dcdd108a236b43268279027637741068047063e35021f9c639213509e611683f71baa179c1f9841508a236b432682790276488c87282571bba37645f78dc50d8e181446a862511ce31ec3ea8d4100860ffa13cc4511b5a193493f8dcd24f617944e34035806a09e21fbc4511fea36b21f9c4511b5a0fcc7fa8dd487e719342288dad16760fdc63c822d04ca37642ef82571b8a18145f7842107ce374409d8ddd156a1b1c02383f30c4a31ec3ea83ff8f0e0ffa63cc4511b5a483c2288dad041e4a3a5ffc0510c0a090410e4ab5a51235021fbc4511b5a193493f927b008608342288dad1b9a0fdc3ee85e58be61a1c6ec43ff805610841f68e2f09fe11640b08017066d0fde2288dad0c9a49fc93d804316762fbc6a085e51baa3f6c1ff848507ed1796013822d08a2) (q (ReplayFast.packedGroup 6 0x466c435844923cd13364058449015e291c23444c38b2221c225dc3b703520d5429b902c87330e6441284b58dfe00521ccc01508aa1bc441542ef8b3a0f9427c858d0af1078603e838d24f1071e2c68870837749dc48e41838c424122040c14d106900561f284f9030600548cd8828802b20740dd8081101e059c0c1801507c2003c1f2801f03462fb444084e72026162c3ae90530a76123443d815b10d2029c0a687cf24d635343a4841f12e906ee040880f037a060c00a881d03c206ec22a81ec8377068c1f083e509ce162c0f3848d10ba029c41d838d03761d147e481c683770f8493581ba83c3221c040880f030600541f083e503462fb444084e70b16079c246885d014e0e6441d8f85071a1d4423a8747037721ec8ef81b08103060c00a880b227e020444088690a8a12ec0dd81e110ba20742c085a70f823f240e3918c837700540c1913f1102202c0408869097615140dd881d0b02169c3e08fc9038e115442e41c79f0e410c42341bb802a060c04088690b96170c0e3882d0c6206ea0e3c0150306020403f888710d2202c1f085d10b96472c336865d1c26387c2108bfc8307247c0c188a9002906ee443880b0ba2172c336865d0c42387a0c1c80b002a203c0e38881030621b425a881d1f661f0c3a38ee71052068c0a581bb1075060e407886d101600540e38881096a20747d987c11f920bbc0ed882905ea0e440c142ef90da202c00a81c7110212d40f681a910ba203c440881d0ff603741d9884703a605a41a785291fbe297c43d41c7903a203c436918910d22914439887a802b202c007801b100a071c407881d0986217426284cd002a21b406081cf015e20a44fd8847069e320200ac4cd1016071c1778805101e003c00d801520a621a404480670aca20a40748bde8acb0f9427c919a899b130c0e383e509f207a48cd81c7098607a4402885d10160bbc17684c5103a003c00d886d018202bc26685550aca16a4438456587c2003c1f18015199e10f421d8269010d133640e880510da02bc007801b0182202c0e384c5101e0054434808909da2cd2261c2ef002a006c261901701d1130e405880505de13340e3880f103a130c4148167034606fc3aa87a90aca1274443886d1f2a46d4434865b093d159636f881d0346071c4078167100a0bbc40585d10b9619b4262849d0cba158c69d8d4110d9133606580cd1052130e0d4856485df15fc41481a905de032c40283b303a614a448e8881038e203c1f284f92336297c40e81f110da21ec1c884cc85df15fc4148805038e203c440880b09860f9427c919b10e22074436859110763ecc05787c710f61f0c0a682ef0e8e0a7c0d8457f900a071c40788811016130c0668167103a068c8498fb2838f247c4058ccb1052005400d80e9038e21d440e8805001e006c44c886c838f202c0e3865b0cba481c44341c7999620a440e81a303ca217440285571016033400a801b01d2174427c83e30b962f9c33684c5039e15fc1da886d108e05ac1ca81c71a8234da5f3c81d100a03341f082ed098a073c8db8d3b10da1cbc271810510d2472c0318be69a83138c4344ccb97da40fc4404bdf819a2f7a44cc0c11131313e0f3908c9867079c5194bed8b4a247a59ac06717b1299637a888294bf0f84007801f0b222cd252ec1dd146529668be841b232d295e378886492f725ec6c383070622357252ac07d232a427a470c8e11c9a38ec1438c9a94a70c2452892571e51294618483191e5125fe18d8dec92fb0af47f04899819a2fb243ac58b13f121ce1f0800f003e05648be485383464004822480b9016214c37f887290e3168c0d48898901721cc22a887512fe21cc22a887510e225f4405487190e6115443a817d10e228fe1c883e1001e175400f85c30db205648be86ac92ff1634438497da20e21c6379887092f7361c8938305061e39c2490ca55242d10b60ed842c923f17542ec85c30ba2172c8c148e191c20a641468eba91c3332c1418cb6917b325c659828f19d122ee0008dfc907327cc563845115a11f7e8fe81b08edf059c3b74793816602b4470478f99da1b2468647138e261b0c3628eff1cda0a6467347138e261e3c3648e71053233b23c7ce8f05323432389cf230d923c1201ac5e1084200d231dc63d0cbd17c69468c868b77331c64b82831965143660482391c59126e2c985ba885b0e7c1c883d6884f191448343e784623bfa0e7c0cd05da127428e849a83031e64234407d839e1bc4216858d00fa073c3898a531f2a15547cf90770c7616b445e84dd0dfe297c08891071242143451f8167093901f63898793085a16341f3817d030201f40e78713022220e40f3850d02ce1bc448f8a5f117a068c26c814b084e18ea217c14b084f2fdc3e68d4e830310b4213858d085a27e40c04427885a163421685b3039e1bc4216908d00fa073c389897f14ca297c0a684e109b222f4627863a87b7019c2a4816720821b246a0407d880a073c2a4807d07ce22ec25f8067084e1e3c7e482e70fbe073c389842d123e0f6c2f8908d085e1434216491f839e1c4c51f48bb87ce01f420281cf0a921c4c21688bb12fe22f437f861d097a044421281e70f2242345198fa714ca29640a68832915316349294181839e1c4c0c043e7839e1bc438988a9124101f61f38459085a01f4834908d092a10540e7842d09da) (ReplayFast.packedGroup 6 0x245c03e45a9984a0904785455d849a38b2209c07f05e609d2206c413068103961d980e4843b087440c8bc0805f2cbc5e38501177d00b6017802d163d00fe27b852b0a421d84315803f0885087622e8812810f21545a984fb09ee021c4888b8a810f021c59c855d16460c7c5bd408796f621545a980a51646021c57e8043082e0c7c5c5408790aa2d4c7fa802716ea2b7c07c821d170a21545a98087014a2c8c0bf824f17021f1c2308b87063e1b3c5c5421d90aa2d4c0528b23043a096c42a8fd716a50876043821d060a2de210ec4fb09fa14b42978d2505fd021e42a8b5309ee13f47c68b7d010e2dea0ccc4f709fa14bc2909066814b13dc27e8f8c810f0c5c591402790aa2d4c052820f010e2b7c42a8b53014a106c5918027045a095c1328b6f16f62e14028860503322e0421085a90e2e084c10e832d066218045bc419990aa3fd45a940a5810e21545a98b8b014a0664116825704ca2dbc5bd8b850bc21b1c2068b850c0a2b7c0288b810056108431287d30fae084c38e821d09f30d24038419990aa2d4c0238b8b15be14ac2908fd504222e045bd85f3170a1104363825510d102965bd808715be2c8c013885516a613dc297852102fe066c052822d04ae09945b78b8500a218142f086c711ce2e047ec84150bb902960438adf02fe21545a9857309ee14ac2968fd517021404485823d16de0adc15c91ab171212bc4a5865d1285021e42a8b5303f615cc27b856904c62dec043885915fa0294591899f04ce3f542fc85fd170a2e042488b8717161b1c28084611581029642a8b53010e01541318113222e2ce2043c85516a6098c9078b23162e2dec42a8b53007a098c0fd85750ae613e427b84fd0a5614bc4cf82671faa17f45c28b81171614043638a29047e2dbc02b82b9010e00842578199056a0294564811d03a6232406689ea90e71824439408789f213f40fe8057004215d42b9825d010e044c05247cf88421f3a43bc12f0b5921d609181f090ab21545bd487389f613e42f688b690d715a436d48698842287242ac31506360c745be8b231716219442a8afc90cb010492648558d9e01f41538b868abb13dc27e803b10a90fee2b984f70ad215741fd4859807213e427e8097217521560c7815a909713dc27e91fe908f2ca40bf8ae4908714848dc472d892e45243b2872d01a120fe1428cf68fbb0a243ee8c66907720ec41f8caf0526332241fc2a9052a3ae241dccd31d820a447864837a3f2462c1438ed2906b47e4780482d905a0a6415082871c8120b64158ca3050632fa415c28905363242410c31d24c50c361868a9a903311845de481388be2efa408c15506d625ea407c53f13e9202e40584cf0996235a405c8d109aa2aca186c6ff158d05560aa880b12e2357c18e8d9e86130c347948308901b033c0f7430d861a294a405c15512e20c5418c8d6284fb18f48a78fe504f9202601280fb00dd201e67c8e7d054e3daa2ddc5bb100e39241438e36900f0a641468eb6900b108462543af85ca0eba400c42107d91ffe2c289008ff70edc79747cf80563ee23e3c02b249d01ce2c1807283b7152c0ed407980f227fa2f4c54324e914562a7851484f717a413d47c180c62f5a3b5c54324cd028e05191ea84131634104476985ca479a35cc5531485140e2c1850285fb1ae417e475d86ba484a3a8c5891f691bbe02381588d831dac374422984520d020e0c16b0381191601c90c68c631d0403e45a982fe01c20e6c0450802121c0e683fc8aff0dcc322457b9cda1b0c7384545840a301c73682411c550f9e1f38545140209441278c188a8b0f9c6098e9904a63a8a1f3c3e70a8a08e411d8c348a8b0f9c61182411dfd0f9e11b823f047a30aa121c24307ce48e411b823f1ca5090e2a28ab50486092c74e45459c56389c1288e3087cf08bc11a83e6896b31b463a830718d510d6187897e87a7408c29b86ee878b19ac0b783bf01ce1bbc0e98533210d0e660b0802102e201da177c39d07a5076e25f8434819f163400fc5b324ba155c0f4401583b6033c00a85d10b960bbc33684b5003e1bc4410401f8b1a202c4fc858d001e007c439815b147e219440488550cba05346a942ef819e48320e3c5270dcd033e25a83c50732071c00a880b10b2295c40982ef0342165c821883f0d6605ac06787ff1152462443988091096215451b8405099b13d480790ac819f199c24e884f1f2a033c42543c58dfa00521ccc0150dfa0e621d7c0ad02050e6622a8391038e0e64441858d220e079c41086d910e6204440386a10f2a21f21ccc6f10029076e7d28014838f2fb42a281c7101a0e6400a800f0baa007c2e18819098621dc0ad814d03b6216426689fb075e3f340f881170d5a1a9c6d083c51afd133640c880d098621dc0a683e509f2466c435854d108622b439d8747106e0e348c041db802a2fb42a281c7101a0e64007801f0986056c40c8877029a076c421835703520e44438857b07ca13e48cd886b0a9a202c4568a350e761a843cd8a3b100212e426641db898621dc1f284f9233621ac40c800f0baa006c2e189fb03b61ab440080c10d4e02bc63a41c7838e0e622b2c537212d15161cc85a302de15142b2855720061b022b2c5450732075c5f6801514ca21622a2c39903ae05bc5f6880b076e23a43b4907b10022164065883705c621c42bd83e509f2))) (q (q (ReplayFast.packedGroup 6 0x2b54215c6f115a504162698405093e1e9c3d587810e6e10ac34881048f9306c43e481068edf23f44ad89970ede26925ebc45513612f065608455177b1bf437b8ad697271bf44d741d583aa27ea560c70315812e3625780149717410c5564b899f9a0e041c882b107a9252e37b894a8e7f02ec39f45358a6a41ea5c2d0fb1a791db626a85a70f8a1cf43b64ac3815a06c2560c6fd154d15962b2902287b712fc1ed4a9595822a543788ac2952b2e1422a8a94970f06a42d183b7212e02843754b858dfe2b025c0c38b0ead2dfe5bf8b811cf20aa46504b81854a0a9c67a4b7f9a123a341518f648307152c035818296fb0dd45bdc0a30af12de68be847b20d12dd62d1923124e10f9e12183e716df00f48894859846a3a82409c859102623da5b4c295186d2d6e6ba8f0506263bc245ec75d06b60d6448643fb87f63b4c45e828d1cdd2d4e47190b096972d2c5a98297053233ea5a9d12b1e212d2e73f8e59053a329a59cc4f702ee4862410cb3516460a6c4104b3586060c1c875491d98ca24746ac4b23992a391c1508e62963f2c7c86f45418a82434a58fc8b7060a22a258bc5bb04f60c0c1838a2a95fb222c20b86d695e73afc66882911e152bbe7838ccd05223af256fc287053a3b7255acdb51ba60a0c6f14ab387c60f942538014923304941ee491780fa0a7e48b891915660a1414f8e40956739541498e329233245c48c82a5182120ee41d807c950f0b241ea480f8b06203a532ca651cd23b341418efc94cb299475b82971c6d299614582851c91285e2c886a90db1145e28b8a1719f60a1c7714a17853a0a14661430b8616285c6ba430b8616285e50b8317060a3bca50bcd77060235ca41fc83f17262c0c1488b76907f20fc5bf829d15fd20fe1438285161920ee41d8a1714ca0a1c41f4a65942e3b7c14e8cbe942f0a7c15082891969238e00b800b018d22a645488e3142e3562514c4f7249122de51488b694bf3bc472d829b1e5922de45b8e4894b70104021897a92ff154c526490b921625fa233c4c707d2119a529c00114ae294c6f44a578002376a529c2831b7d20b62c6884320491c6e416871a949b1644516cff51459291e1438d731afe0c1c6ba4a4385423ad251fca3f1ad63b541898ec4947f28fc6b883051d9528fe18f83071ad128ee7618cc305423bba51bc2891a2120de41b8287052a35ea41bcc69051231ca41ac837106928b668a90068e371c6c51682a724bd28b6649828f195d25fe4bf8e4c9453461c5144a2b994e0a1c72241438016050c7f74a299c6e0a247374a1791520a246b04a01950a1bdc54049ff8dfa27ca4fcc6f7136527d600b800b017d25fe789828f1d7525e600490e0866f026c19b4971860e2d6a01dc18f007605624a1c2a11719238e13b828311c5247e1508e6e923b0a1c6ab4911864e35d41418d6a9217242c74082831dc9242e1448a5a920317f44e348e784b63f5a471c8b70636359c1478d7a916f25e475b48a99ade359c14d8d5690cf1bc44da4809815a3cc23efc363029615343ef476185c203fc0798c5e838f071c81247279bea2fd412a8e048e4b1bdc45947218de222ca191d0150e420c8c18c8db28e4337fc18a8dc28d831b0451586f7207228ba360d039145906563608f7e82df066c0ca816f03dd1c6e4168e551d820a3466945e7879a40e22dbc1a30675123e93f927a88bf18a47c144438886117c71d82951935117e153828f196d110e67e8e81051a3b921fdc8bd052a0a9c71b427d9efa0cda050c52d014109ee13d827d1df60c0c72c427d863a0c1c723427b9e0a39241888ef082b7311c089cfa3106504361db8c44816f179c01883ea804f1b941e18a78804714e44548867022e14e40898023004e01240ce84f702b500b63738aac804f13dc08d8113004e3f647ea82650885009e15b811702262b7401681170ad2043408d8573091e0ac4043809308b203ac13d827d07f6105459b8051022e046c0758b471666009c11980b684fb00b41588087012611640068873166e01445a38b33004e2d2c1198423016f02dc8ed880884f71164013802d012602dc3908f9d22962d3a011c867022e14e408d810d022613dc85c827b001a008c2db8add168e2ccc22f8b4d056200fc04382b710e6024c59b8b4f046609f22dbc4f72172009a011c1170a72219c27b90b90046009e599828d0562009a011c2b1004509ee27b88e307f5008e0758113022e13dc85c80870236008c0498add16662d3401280b70e4e16dc13d4023812613dc85c87610c5600fc0068023082a0adc43980b70e4a1c8438d8f9d166e452c5778b6900a208cc0374867822e046c29c8867168d22b62de91628eb709043ad48678a7222a4086811b0ae615a42468113087a045c2d7886715ba2d1420f845d150e1c0c55948678a7222a4086811b0ae615a42468113087a045c2d782f715ba2d1420f845d10ce285c5268ab31562129c15982d100022cdc5a6824110e62d2a454c10d022e2bca3adc0250eb5056e27e815a913300046448ddb051a36fa316c5f304ca18b2441c01512c619b243ec1fd03fe0b5a434c007214915762ae8c1490b3054c0a5893290ab00248364819851a0442409c14f13191f4e1b1814f0d4e364a3e3c0ed18290d0e11083428e2f2b4c0ec89ea8abb157475546c7a0ee07a22f0c91b00f9036e2fc80da8bbb) (ReplayFast.packedGroup 6 0x12a61d980e70a6a12a2072c1a9076649840724463a15e06c20e7c04b087d06d6254801481031be4040408f8e6628ba040c08f0f36020481f89f30346155c1e0858d24ba494c25888ef0716118c18680af039e43640da44638f364974258808f22122b4493c8a6a836b2b4426e8abc8103023c4a8808f0f3606d44f9876f11de05340408a6b08c62a143a5913d1f9a1cd456880cb098a0eba264c4c91a251e6e047877f87822ab2089c0af02251dd605988dc88870f0c2214755854e320a399c4c900d2443a089c1130361184623880c4888b18442224081829a02043e684628d9749a408144bb89b2420a256d1510e65118e1c68ac300f906d60d18543071606d2212c5ed12a502062a18080878b06a41d9902c811f0e2c25d808f078a118c1e09043019e12c421281a315d2311c46087451f920b9c1da86eb0cb619ac4178a7c884b0f14821858d0716054c25d808f08c6161445386cb13ca02bc0d887450e963f243cf84ad08491b2e04783c508c612ec45382ed2086274c41488270b1a0e2c0a985851f2a27344f180ad0a7e06c43a487470f621dfc28383cb0d420e4c36a865712c512ee0478f91078b1c0c1e289ef15d2410c54043c58e060e2c0a9808f0d960f0447583c50976131456646cb91d2023a25dc1bb0196299c0569269075d12b632891d908ce11244f191d513cd118e0ec904a884b28f47c389cc836b350c3e68c46811f410c0da815322c213fc0ae808f12562ba44828585084a12ec44941b5a2c213fc0ae83c1029a2c9c04785a10b0a118c3ba902b069a1cec35087470b1a3ffc36a84ad070e24a40d881b500fa363c0d081a3016615e44f2846f0d1e3632231c4ff02ba45840a68d47011e077423188c109770bb41e38d7488c745840478a350d4221c2212c58d03ba072c4e08a3309762bac2d98945127e25043d287a70a7612c4202844907d21e6c3c084250d06118a25dc58d03ba072c4e08a33038e251449f91fb12810f1e38282bf0dd9023e25d86cb011e0e4c1e387a2811f27f425d87550d96023c3d1c70313dd12ee1e084ba8eab1c0c54047179a9238042808e0a8e0b0edc37542db877e0b6a376d097076e14dc83d46cb8e06253225cc3b703520e120c0c4b903011b1e38d807c8ccf1a24784455b8cd600547fd449f9d561a0c756449d89ce1fba1a7c1bf093a2a9c44881bf093a0d3c24f855b0b4a1c5c8bb455b954e156c53f83950346155c81281e311920bb45c0455b8fe62a9a24fc1bf093a1bb4553449d8dfe06fc24f834f037e1f6c8bb81d903c623244ed904314e605ac24e41bb876e06ea24fc6f1155112761da81a30dd6196c3358a9d093a03343338a950eaa3e543d4849f15150e361c6807c895b1b1c7cf434f8d96251c47e87050d961e8c256887b10f20d3c2c6859d0df22b5c84b83bf0a4e14dc29689630dd6497453181a9170e43ec83d85790cae0afc2388834895b1b2c47e87a313d6068c2ad87550f521c142c681bf0df22b5c90683b506aa07a4375852720ee12b432d925d15722b242738fbf152921c60d483b324c216344388b87243e195c36a49478dfe252247ec6cb0f461fcc53f48918df22b5a3f9c6f920862b5a3d1c6ff0d951c1636581bf0ddb2b0437f8ad28d9706fc4998aa70dda29cc3ed858d0de22aa43d18a95170e276c0d18705119207a43658f9f15151c162c6816920ee2a2c38287530f4e43541c984ad0dd647ec54e47058a9a1cf40c446cb8c3a28c439d87150e8e1fcc37486cb070e1c120e8c1dd03a11e8e0df8aa70de22aa43ed86ed14e624cc7ca8a8b02221cc44648a3100ce134c05682e50f451cc627387308fc3196c0e347db837e2a9c37e8aa48ddb06fc55386f120862aa2256c3b509c219ac25685330dd91dbe0ee8ee68e630d5429387ee85d70bac254464b8a9a019c614442f845e39da0c1c18300d61f6c3cb442b88a6192a0dfc42f0dee06fc883842a885f06fc22a9107177a2b520dfc1bf135e1bc45eb42eb81963f2484a41bf8ede405c0df88fc830302bc2c38449215206020dfc3910ede0e74418858d0db61b642fa81bf23ca068454a82ef1192133c1758731137d0bae0df8a951192133c1c8876f073a20c42c686db0db217d48f281a1015e161c0b390d70fc2475444882eb085e28623f0c4cf14461cc603282eb85d6443c0a5905f0e610bbe1c881e705dd04063aa873502011dbe3b78b9313591dbe3b7894708aa252a3d5c38f00f91dbe0df8a950ede10b446480af072201f4062815d071e1f823b7c3910b6207ac8bf45b187220e7480d4419a36213ba1d5c56b0db106fe5e081bf18a61eaa0dfc1bf159616742c58f95146616c42d988c90a4212c426c88fd0832019c1d5839118f61204237807d015a320c5e5808d07ae0f748c9826322050eae4d789970de218744d883ab0edd158e3cb8715215506fe0df8acb08333e5455c86f108aa2aea0dfc1bf0832077c4d24419837e158c2268bc113d206a41cf8391171249ba0dfc563089a2b2c2c581e72212232429285271f6230bc065841902ce019c421807d034206fc3aa873509a648f22b1cacb03be158c4d2c9eb08aa26922b1c56311fb115420c45639596079c464816708aa23f44d78ac915ae12f40d1856291fb0f6c47e4acb97821eae22a87aa93db0ebc03e4419883225224d2c6f113d923f63788aca8f57)) (q (ReplayFast.packedGroup 6 0x1bf4509428f80a20ccc10b87630ef20da40be817f09520a3a4f5d1c10dad27a67548f43047e3d7a4f3cc1f18820a545ea49e5856646d24f1c9cf13a5211e4238ba693a73d943388f66939f19dc3418f6a8073047c01c91b2939b36247a1428f9ada357c1478d9a93973b347a3828f1cd1265e4cb8c3c9383371c5fa82331b69202e269880a937f26fc4e78ea0937f26fc11991cd1cd126fe6048231186126b67578e7d0466310a4d2c9a51ec21a0c7af49a58d121a3c7b2499f933e3d8c3388f60933f19f43448f6a91e33da47c0455d91e215747a282311cf1265e73b82331d51263673e828f1dc125ae7b28edd052a33d24b4c9691eb6108c61d4969883a107c61f49519b6a371c11a8e0492973024620828f183d25264a28e5d060a357a4a2c3030636360a2aec55d11e123164628f60925724ac73c8c0904aa39a2495c92b0492092c61f49418eba07841af893692573d141268c30924f3b5c739828f1ead157611f82351cd10906120855c854f34cc62e82a71a31247e7398f57054e33ba484c12f0c5523f6299908e848323f411a82411811241611f8241186123f673c8c3f04663aaa478ceab1c5a092c75048d1995603c468e48c59db60a3c73b48bd9c5a0a3c74b48978592258a448cf0b1dfa0f5411f82cf1d35177e04880ed0bbd223e1198c248a731a0c7854397872e33220c9c0f51a4506360c9818d0a71221e8ac88870e021bec4db488793661bd44da488583f607fc2ee488192da259c380896a848f091c117823b1cf1091e71682471d5521fe34586951ec121ee34586911ec9074e52481d290f345c41ea4827904e30f407b8be2897712ec292910890e300940374845a3862ab2079c0f317aa03bc5f140f381e603e462e483981f2310a129c25304723aaa02dc05b01d120be11b8c309057093c750482997762ed42808b28848b091460482531cf109161238245187d14362868245045e3052413c0ff01e634ba401c10b07b9086e10d8f0d0ce23c3a10dc68b0cfe3daa01bc5eb006e08cc028841f1f26086a400c04f01ea03423f9c2cf11051a6621b86988fb700e4090915c8f5313543d447cd8bf2267a3d4c4cb0f511a6609684f28bbf177c23086988f53134446847a78bee42723cdc89711e2019c4b447758b1a1b6a3b7d137156e131c55f4755898e23723a9c88d125a01a448447518cba26a23a0c89b019a262a399c01d15322a3c5228aa08d97007445280af13ad1aa60008e068cc70a646da464599c239a41468ecc8c57381c3aa8db48bd3338473482a71e8d145601c888e82db02042a7858920d2423424e8125025e05b2259c2a1190112a642a908a88db0a6448f432b840a0d8419544638c824302221c01d015a02cc46241719cfa33e41468ee082db1d0448d920117c901de05d807702da05c439f40a389ee028a215c4511541103620688ab00d6230a206c06700ca28221e0c0af141508a635f8228834b3bf414c8e6882eb05d40d2902c87733094784841f1e0d0ec6140842a872f30940768d2282c7058c04b818b04d50e360568774803b1bfc00e438b924a0fa44934335a19618ac36a42239f8a487a0f1c4d9089a12a20bbcb3b0a2903062a7858902ee030442a875083c30f0445e41d9854220aa0bcc5e3100102de23080b682c7042432241578b0a17a2072c1bf131902ae01280aa81c721947bd4005812a001206acc630dad018e0318d3881473df48fa408f835606b406a822305b902067fa8a58803b020400e834e80f31be44a8401d8f3641a4258908d0a9e007404780a303b201e407180e502ae1ea41c5816282af1e6c88481e08147023c00e80790f36153c2c4906907823e042ce84f701d642340f481a90af2038c05187a9015e161c22383b3071a01f479c8ce3072e25440a5846323b1028e236846f08e201f452690070a221b6c17180ad07f61aa47bc8cc706da0ab466c8ce3066a32a2047c79b003a423405181e3011d028e3cd9069003a023c03c83c11f021e6c3b784e901c603947c387530e7a1be405140e58df227ca071c6f9150900761c6801d0f36153c03c83b506aa1bac29b866b0cc600547e291a121ba428c422926101ca0bb40d08733104d00763cd908d076a1bac3358015003a078c40184b2803b0ed4375866b002a198c1aa90690a9e3f148d090a31006007427384e9139501e6040834f0f36038c0bc854f00f20ef404785890b5a12c427b8fcd23360bb4065846d071a01f428880ad028a1b2a071c0790f3616242a784f70b3a0f042d6908d093a3e5488484b10f4e07a40ab80e303c307841d840e382e61af41dd840c8147254455e81670296152c0c240798f3601e40bc83b90b12153c27b859d227a06a47e6857901c6031403e8a4d0146115c32084428f531be456343b18df22b42047c6f911dd01e61c590430f360ec41e0908d03d2055c3d381a30b121be44438ac7110a20e417686e923aa1d2c55e873500f2023a0abc6f9208623ba03cd17b0a660bb405784cf0b0e16242a784f70b3a1cd43cf8f89020e032c031807920a2055c0d6857924ca01f21d8c79b0b1241dc929838b0df21e9c0d1904312a22b1c1ad8abd02ce0ec23d3c6f9208627ca221c44307f51e6e1e0879b15591e8e1f183e51719109e2c884268f371c0c1da8081069e220443f91a08eaf0efc8d04733872a1d5a29ac3071bbd) (ReplayFast.packedGroup 6 0x3b841438cf880df009417480eb0c1a001474d8f0f184a01bc66491c3045a453c3b2871d10e210548e8860b0dcd01be174860d0d360a3c784402585d2183455682d9004a0f7408c8108804b025c3068aad05d20b6440180eb1d363c3c6128cc900a2009411d914f0eca1c741ee806f02320ee2174c7170ec61b7c04b862d045a183400285f903f61b9c5f586b70cbe19fc8c18ee119f23d243e3863701260a1c1e482e88fb71b9c29985271fea10f232fce9b1d723c3c6128607229e18f434d91830ece3c2432a877b09de125432f47178ec6025c00280c50e2e120455947178bf207ec373871701891f1e41c8cf88ec71834393c7f1155918b630691c304764942129c25318290b5e30682d687733fd41dc423b905e20aa11bc2370475183630682f50c591c964a7894c8c5b18b44f58aac8c5b025c30682f5000a1f3455686e705e6149c29991151faa0da48e18655211e110427589090cfa27a2306c0970c1a0994178862c8e2f1954483462d800a1f342fc81fb155a1bac37382bb0a4e14cc35b86bb0f460e9c7c5908f1fea18b448988d30435183604b85dda1660012084c69b0c19025e38b85dd0bc2025c16c810904d50e9e48386e685af0ea416b422f874e08ba38bc5dd012e0b640b185e08d331a6434dc67d0d2a3c3a34ccf090c1b19fc7b145dd812e0bcc2ee82bb0dd6025c1788aac81931064316856b0191177616f809700fa0bc455683bf0bba1832316c6590c821062306c1ef046117761788aad0f46001437386b70d76135e8988f8b018910e633b84379cf233d41468edc886339cc76b828d19dd086e7af86771ec5030e2409120812f086c04b80c2831b063445784c5099e134c5128a1f1512286a0c6c4d50e490456701867d1c11030e22a9250812f04542f0850d0186086c08a85e10a1a091c8a987db012d04560c68114846317fc641418d937e04a44f94115822a1572095c15d0e2d04564df800513e608c429c81150cfa273208ac5ed0c1a094421b811502563ff4305818c84632dc45b18231174d10be37e907e874f1bdc37e88ee845f292c47540c3823a43fc6da409785b20b5c1d39153012e1f9c07484390862135c061421b86d2086c2f0850d22a6091c28687db085e1a541178e9a885f3c242178ea8848f091c74d91191e151436447850d1d35086e1b4855d0bba086a128c5ed0c1a09422eec01d0e061be48e189b48437086c2ae45399d5e39f41188f4884a31a6421b846f0e4d09363e38caa84370be410d89ad1cfa3b8408f881919f1086e17c807d0cfa086c8a289c08437265c08f9124825710dc0954005800a0944126821b0a72096c8b5862c849b001412885dd043509161228e4b184a09347854689859e0f52333c2cd07a9177616285dc8c5b0b1441d4193904e064c6124251800a0ab412844a98c1e4412128c005057209444f14397807a2bf2128c25114aa0014307862c84a30944344866684a3001415c89e3000a0ae403e91850ce22632002c005095220ec128869b07a907ae1d381ea81e703cc1cb469b8592086a254c66704a2001448c84a88ccf27dc06244a9800a12a224fc09b031509461288005155a18c436b85fd1076221410d85390c8e18243334251800a127c128812109510946002825104e6001455686d717d622d434d804315f91a6e44285dd0436191c333d1830d360b247f0449f800a14e40028aad0db6164c2c8821b0dae22d4356869b1fc20efc33581ef09de27ba147c10f05b1064e0c98f08800b0a3c24f825105e600122d4cedb223e33ca002c005051e0acc4f14005851e199c12882f104a216a452a8263051e08b44038f651dbe33dc6998c410c0a03b400281bd0ec601f2403c68312d601f2333c2bf13c516a614789a50db611fc062428f84a20a3c2d48ead056619c475745a984ca3ab445e807c851f01f412882f304a209941478a550cce33dc7a3826918820ac413282a701da0bc41328a5505660abc403891f07860ccc37288bf23ae233a147c07d04a2199c1328e7b1e8e0a3c01980410b510a3e333828f0d13048c703428f8cce09441328e7b1e8e1a24178828e8d13026c84585a98636366a147c66704a209a462082651e8e08b414785a91c0d199e03e825104ca199c52a86710566201a333c25104ca19c433382b30136267c73e8f49024e422c18d8d9c8ccf094413282690ce2199c344822d13962314093898d05e20a3e89882bd124e0f0c1478fa5155a22d44b1466792960acc62145a983de0b7c1df8aac895321fc3338f0c84a312a4128853990f614e478642518952086c304910484773aac1288ea0846f08ec11b8f44845f08bc72542398b5208ec11c8c3e90573a6c4158c14905f286411c882e9433309411e8efc845f08c41178efc911f14344478e4a90e301444384a118bfa1b5a38bc717037d24267578f49047a310a254c5e513ee12a2393c4af09e112a603e84a914aa2844393890905620acc6428418942317942548a550566267a4f9cdb51b8e08c46fa49ef9c061a247034727955a211436d856b0b2626944f7812d025e1c9c1b449ef89de19ac8d889eb85761baa4e0c12f13812206422888106d125463758aac9103090409489508ef30abc37546f395362a5c3798a988ec707bc84d44a989520bd425480c50b2631ea254c2f90246047c1b489eb13810da6440801d1422))))) (q (q (q (ReplayFast.packedGroup 6 0x32220fed22d1f01069e1b189de832716fc0d3418d936e268c4cc89a90ea249ca0b1c9390212278208ac2cb182d04260b381a30b0a0534800902a81df0534877902a81cb134c91040d581ee03f45e440c981f63162037cbd316d23072035c34f01c9017e02f806500d224fa02fc8d900d6224a01cd2331219009609784f0800b009400282b70071015e4b482d88073001401282d1059a25440128667000b0014012805705720ad44a84005804a015c15c87a3056a045403782f101de0324012803904ba156400281fd018a121c240843b0c2e017c7c5833d0d3a0352077c00500ae0bc4064916f022a24ac064845500ae0bc401282b9022a01bc002818d018a120410d40c980ae01f4178802505720ab408a800521660b5a02bc115000a0324077916f02120da402b824481df01bc084828f01e6032402bc005155a2dbc02b40c9804a032412c822500de00140848aad0326178407787a305aa1b9a077caad03fa18fc07781630b82135a0c9c2c505821baa084c025022a0f541678108819301bc002822b155a0a3c0c980f3090213bc33580c88457045443c8108822b045400280250c1e3fa208ac22b004a098412f806f000a0934147811501e509361158025000a17b413a422b804a097c1ea82cf05820ea4012825f04b61784130800500de08bc08ac19309020322037c22b00de009415c812702460452037c00500de08ac8b7824d00af1684012845522760b4c8f491d70dce0da44228527048a015c60142d388aa0094002863f059e03bc7f088b506d21af48af8244849b01bc012824d09520422126c005045601bc8b78025059e4674556925107b20474122422b849a009411582d3056a1baa169c2d315590b5e21c817085a70bd4115c005004a093411586eb058217842fc91d700de0b4a115c22b15590b4e2f08211000e4554084422b87aa009416085e107460934115860f021108ae00285f900de009411580070421093612682b9004909360128005049a0b142f085f904eb18fc0778aac849b1a24012406f85e601ba0bccd21051a346209ac24d17a9025e015817881073e3c0f6406f85a600140128083012e1b9c30a81fd0f461adc7c5807d2276475c37591e90b420b0416d813500de178416b807f0a66149c13a91d1216e066c092804104fa44cc21e42d783da2ad2037c06f004904d62fc88b50bea04d2169c455010503be30981fd0cd61fca04bc083012e03ba0b1c5c311a903be0128613000a18fc0fe82210cd60b14167888301de17d403e88b5026b104c4788a64812f009404182cf2071020e5568083026a025c1ee4135804a456c012808300fa01bc48d4097824a1a62041c025059e0f54556406f84b60422012c09705ae01bc17c8005004a020c16b809700de220431f911512f901be04b82d7108a01bc1b44097804a025c15f8005004a020c04b8163026a06d41698669057a3f8416ac6b709ad0b4e1798096826b049c240813485930c6c7a14163812e020c16b8025000a19ac33482f3057e0acc15e828f1fc203bc03e86bd0d6e10c40b1912511a219141e1833309aa29d20b1c01509de3e2c10091290c8a0cbc4204097812e0014012900d05920b740b142c98592020c00280250cae0b4c1da82d485a719ac00a81ff112d0b260028097201a09b40129005000907ae00e86ff0e0626ca09ac66b09dd025e16b8083004a00143358669026a0a3c16484ef03d6025c16980ee859319a4335863f0cae0b24077888303fe1782164c2d3059203cc12985e0851f0a3c37e923a851f232c37f88ea826b0094041866b0cd20b5c002863f072e04d407785e103fe220c45a828e826b0efc169813522ce04ca1cbc025010619a433580050c7e0e5c2f081ff0592220c32b919901b50e5e0128083000a17e4387859309ca2bf4494803d04e50ba649a835714e90b76136826b0c12474a16bc455010507ae2f082cb012d03be31f81fb0bf2220a041c08305ba0b5c556408385d20e5c04182dd04da03ba041c2e905ba2ab40778005004a18248e883d507ba021404181ea85d30b740778025000a09cc06d863f0c1219b48e88f9b0e1d0b7655682f101dd0b5e16b802485b33d7c61e84211eb10a3e14786950d1e3c2a037c06f00090a3e78486911ebd091e558876e80df091c2fc806e849b307c1468c08846f32ac67a8bd50f9e33c2077c005004a467492880ef046e2ab2077caad05ea49448ce822f057e03bc2ae87cd20ae0a3c482824d1a390a3e61f80ed1a6103be8b7855c812f025c077828e80df091c8b2806e85af0b4c1ea4237846e2242134c28719e5094e01e888a836b0f8c1f281b4812f09a462e4025812e009437582c7012e094c00280250f46190c0ff86e7120e22d4084428f9a4603c47844253804a1de404bc09704a60422134ccc901ee33ca129c253155a0bc42ee4253955a0bc404b855d24a109463ac88cb0df223b211dc6f3061a1bd437d8ac4812f1c9c9118aad0fe22ab417a8025000a025c13482b104a249444e6867d0a7103be07e80ef1a5d08e68c982dc82332d8c5c882991615025e04b850d04d6494204bcaad05e226fc928406f847201bc74d40258c1a04240128267012d009630680250213042478786771e15042633f86911ecd01be11c8252804b009416b80970c1a0ba4012823b00de0b641b48beb1f761f6c087807d0cfe) (q (ReplayFast.packedGroup 6 0x56c0d189de82a30e442c6813b003a03641c3818d24a641dc0b1834f211a07740b585870de20b3c49c89e10a9205420b1c58d031a41dc929813b003a03641c3816b0de22a4449c8a451546072c4f082d102c5067e27f801d1025065600e892d204e08aa0c6c13b003a039c166415182960d8c429413b81ce036409d815080f301e449b4151914626dc2c6925320ee23fc0a88c4f0a1226bc0a7818c82a31be44c841478b06053c1f487f91a8504ee1c886ff033d044e2a6814b06c604ea073c39101b20e1c07385570226051c54c885d10b62abc4c880af207e49744ef845103462a840ca84dd14ee2a3c86c8aa702e6103c2ab925d09ba036417e8fc50d72176c36786650761051e0d3811381ce155c06c83870dfe1bc454d899310be218c81f925d13c212c422881a315461ba426e87490e962a443c087b10e6a1e7c3f1861d02262aa42ab925d09ba03ac258858d015e161c06c859d01461ae408886cf05ca19448ec83af0d2e342422380cb0cb6430c25741138c3a1524057858707d2044c823880f08ce11940a88147080e102435286a30c9e112a0d8cf310489069e00e827481cf039c0db893701b22a644c880af0b0e0e1c2c68111029606c43a5879f034e2a3c8ea91dd1541069e057814b03621d2c39a87490e7a152c0338d4f206a06243a78167019629dc7e681a6836f039c11280e701b216741c3811102d602c40cf85870de2052c40487df036201ac4f0874b03521e7c9328a28833f1bc44c9416b8de20c32073c01d0dfe09d206cc0e7003a05ac2c580d918a6494c46680e7003a05ac06c85572212314c55080e7036e00742c580d90aae16b42588c53070e067a0dbc0e7003a05ac2c580d91372314c4ef40e782d60364629899102d6162c06c9253114605ac06c8557221226a41109043036e05ac2c580d90aae16b4258838701ce0bb43be82b5130508860b580d918a626440b58274836f05ac06c858b1372257a0b5c0d90aae44242c58c5324a60e1c0b5801d036e08840d182d5067623247e287fd002a487a16ac1b702d608842c580d90aae16b4258910918a60e1c00e81a3002a04440c388510676088c1a742d3a08622fa110c1b702d603642ab9109002a162c4dc8c5324a60e1c00e8823114a04440568f310446276a0dbc16b003a162c06c85570b5a12c488489b918a6494c1c382d50de2233c551819f8222061e06681a3015a06dc1d7416b8b1603642ab85ad096244244dc8c5324a63e5437f889b12aa261c4c587410de2264c90184050a92166c0b586b30a3e1f92073c1c3211246da06cc0d91466079c073818711fe007449b418781ce036451981dd03ce139c8348387030e00741a785b71205061e07380d91466079c37f88f681cf036424e853b0a52149c51981dd03ce139c834838701ce0b4c0c3801d0b0a05344ef8853033e3e041af8393068208845094187893a149c51981e713221be41aa89b681cf036451981dd03ce139c8348387030e0d3c16b8a3303ba079c1c3904301cd0b5e2c2801d245a04244e886a702d24282073c0e705ab007437889e0830f03642739069093a14ec2948527146607740f38f9500fa0b540358955130e053c35383630b36059c0c386b10d66481216ac355070e0b5416b86f513610b5e35381670b360d9437a899b2412061c3d78d43130a0e4c39d877706560ca44b782fb06850b5637a896081cf039c3e842d3869e26ba168c6c50fa10b3e54886f1151d0b061dd8962856b0e541e5426188de44d20edd23f0dca070a077c59702d21ad40c4873905ce15843dc40e78d8a042206cc3910b16036426c91090b66203429280e71f6103667ca8261003a036406781e90962409429380ef111a24dc496893112060b5420281a321a103be130801d01b207a4846806b1f2a05340ed8261003a03640f4908d00d63e541c380ef24160e4c23a88a513b20b044ea40ef856a0b4416940d984c200747ca80ef126e24b430e82d5077a248c35981fd01b20b3c03542d5803a0896378893881df098400e80151f2a03bc3fe8225119a0b4c16a801d077a22fc3598169118e10142cb854b09990b4e00e82cd8de2233a077c261003a0054166885b15420b4c1de82d5003a29dc1c381fd01dd0b4e00e8f95151e019c2a58aaf0cba0b5c00e8f95151e019c1c382d30e9d0b5e7c0810501963f32166c261003a005416683bd05ae0b6403582db10a21d5a16dc4d3003a192c3cb8715146220f43ab42d9803a0e1c1608a7106ae03ba16bc2cd077a098400e80151f2a0e1c4248a6d06ae03bc16ac75700d503be0b4801d01de0b4e0568110859b098400e8f95056a0b3426980670ac6192a168c01d05820b363788aa28583134c325907d0f210ad600e8fc084c33e5415a898b130e23dc44d899104c212fc32580670de21e5c4c98715077a113c4c042b585820b347ca82b5019e12c40f486ff133226a44af806705da1be424287e1136d0b3616680150dfe206c3ab8274859f153c2c5859d078e020403e8f3921f616ea166c2c1056a01f40ae82e30dfe26bc13a83c706b643ca160c6ff11fd0ad637f88a284eb1be44db41db919a2a3c55081db13bd09864c388f7113626444c583db12a909763de8c4c80b301647d8425996020a345ab424d909a007440a424593b600744ad422b93aa00744ab42259186007444e421b835e) (ReplayFast.packedGroup 6 0x32c21dcc83705120a541d8c30519890ebe210875a875320d41d7830507510e8e1d183b11e5a0c4c7aa43b187460c7c1828f3c875f3bdc66e82871d910ea641b8d6e874736a46c283071b210e8645490ed063e22da1cccb8f16110e5e7498295194d0e565aa8b6705122d621b2c27b0286297c2368ced0622325a1a1ce611d160c1c735427d90ca09f214fd0f51de108ae58b854080eb01d411584c1098a2372115c07511b6135455f418d831a271472c41478002386200cc29f045600640a3422b84560a7e00e86ff103508ae115801910ae033c1da912e84570a7c00c822b0de2216a14fc6f904570064430801d103d08060ec8948803707fc0fd85e080330e4489781fb040200641e783090036175c2e2908d0d59006603e81ff03f6246c14f85d30032006e115881707421bdc40f4019801a006400d4101819a04048dd4013854638fa008c00f0022004a0dac1ef1131006e61980be802b16348ea400f86ca005400785d10baa176400d85cb0b86460c2c683970de20e641ca834309b202fc0da85b28733163400a800f0036142422a80bf068621ba1cbc58d002a003c1f1886d103a0d0c26c8fb1003a16cc86381e710b90e5643686ff109d0d962e185cb0bb217542e891830b1a033c22c85d10b860d4632c86da836b049408581b4868700541f083e524d908a624087ee82e70eb41148fd281730b8405c832e81b31af40b991a301b10cf654b801d13410cd600e899c81b3154c7e280d8856b0ad478c8f1f0ce63c8215ac2b50d0a19e479242b5856a3c6a197cf730d021a347bb40b98cf61a4c7ba406380c631247f680b8865708ac1604329865231541548d1a86530a941518c60862b0c5415282a319110c5663b82a91b7d039e0738d46860309142d283a505810bf663e8c83052e31da17dc4f70b1e02f48f942318bfe440c11842f58b1e0ffa104c2090f521d5446b41d99b02076418b83011ab50bb62c690811f3e13b2174c90f11661e544e142e3819e0f72088c11113e10b76217872485b725b4378896e85b32434378890e85af1c8445842d5920e3f82168c5c105fd0b362a1850685830b044fc89b685831bf443342519b620c146d941b7815a01f2088c6f713fd039e18e8d3e81bb03742d181b701ce06a41db811109ee154c37590971f8a130c2134111869e14f41608251036e169406e88e90376032c00e858109aa169c3e58737075e0442160c6fd036e03744748251003a23320dbc5a504a22ab2009c007002606da15ac66f1e3909460eb80dd8b4a037412281f10aca0ad42a385a501ba00741228581058209443b692408583169406e824503e227ea15ac01d02a209162d28244849b1bdc37e8a84848b0e44115c7ab000904261c78ac281bb042406e86ec83130e3c0024109885a00742d2822b0a8e1bdc0848fb30f8a1cf4817818882131bdc2658108831300740c48a78845710b400e8150822b0f4c08a8d3c820712dc081422586a20ba2111c22d1281069e15081a684430d7491641fda2c207f2104c0eb1015076618a894482db033c0b641d1837e09120e1c4870f4d06e60678ffe836f0e640ac408f90fa023a0c1c54b0305050e1708820802f005c0a140a18b4602820d8c31d1221069e3ee81d8833f033c1044195845a0f9a0c6c7eb1455061e262818682c71bf449b41518dee24e20a3c6fd10b5042654d84d109820424548413b93ba00744ae4109a0422a8a073c20103fe12e206cc2c123e20052067c18d01b20424073858d24a6155c92e81470b1a475400a838701ce033c0b1810902a2494c0d1858701b240fc2ab925d02763f14258801d00fa110c32891f70e961e7c234844910a2487a0b1c109207e033c00e88250b1a494c411855701ce03641c38223027505461c380d901ce033c084903f0b1a494c2ab813b1f8a0074427824d243d04ee1a7815103460cec09d4151803a277c36581b08213033c073801d01b20e1c0b18109208607f40d341098b1a41dc00e834f02ba067c0e88151032a04241f4904303fa0cd46c54109803a04244eb41638b1a033c00e80e701b2410c03e8b8703fa110c06281e91901051e0b584ec8277007454c816b028d042600e892f021211d41ab813a82a300744ef89370ffe04241c989fd1f01051e00e842b1199040e17280b1019a112408187690e5e157c758413b9fe629ba067c0e708aa039c067858d20ee24a49299043027626449168987034e18740ae88131b1d04ee067858d20ee039c0e8904324a6058c06c8151028e069c37f89af11fe04ec4cc41a780fa163406c859d09ee41a4846854f149a2ce4270812f16fa16ea0a3c6ff1345033e03e8391036e228c06c80e70b1a2e1c06784b1036e069c0dc904302d626a44c88983072a051a0dcc58d170e257a0dbc0e708aa06dc37f889a836f0364073858d170e033c25881a701621bfc4aa82e5076a05ac375898b0cb647820d3c0d91346036437f8989031b1154073416b876a41ca0b1c95f0dfe25520adc5870166056a032c0650f3601a447c415b8ca206e20a8c35b068a23d20a3c0cd03861cbc05892288277152c0a3406582fa01943cd40e78722054409d801d01ce03641c388cd15322abc2c69077151e056c5539069211a13840ee8aa113be1fb40d187a50e8e47dc088415b803a41dc5479253126e2a640a6815b14721cca0adc01d03ba))) (q (q (ReplayFast.packedGroup 6 0x15e20c7cb0712862eb20b5c27302b70b142cd40d58ec203520a1c6cf12020dd441a4115876e0452087c35d06960122041c50b0189012653a80dd130100ee46580dd1135009e00e835d06b623fa008c011060e009c52880cf010600ec4fd81fc807729444bd815d019e009c0088307010606a4514885500760f9c0f88049025e43ac2b1810e8093294406781f112f605740138011060e020c0d48a290b22215401d83e70092043c59a8397022e3914159836d20622dea087d01101be3f340fe404994a225ec0b5830700322cd41cb8493022e3914024836d03a5020e0f68dc28077009c4bd83e714a2006452d900b10d205742b690090a16126c17d8471038a0d0a008c02712f601f4008810f0076050c08e8db08077056c0c781fd021e004403e802714a2033c4bd822b06da0ce46d882c3010600ea0c7c027002225ec0c78db0821f009c52883e5004e004408781291b61078611181e0821f00440138a5112f636c4067858e8023009c087801107ca2942008c24f021e009c0088343180a01f44bd825d02d6142c73190e3056619cc732425d94a2033c062825d01f6110c45084cb113d093e087802714a20f94087802700fa093c0b590e3024636c2127c10f004e00441a182b302d639943398e6282b70e44528410f804e004408783428287422c062897910aa026c80482f50386437a087c69504f500460138c05021e345c52883e712f601f4008825d01da056c12781431cc60e442218651113d093e0ad8a5107ce25ec03e8011021e009c1278c051a2e0974076826102d6143a130ca51019e179c117424f94a20f9c4bd807d0022009c1158b2306ea09820adca5107ce25ec03e8011004e093c591839114a225ec0138e67028a0064362815a849f04bc6d8414394a20e440b540118032050c09381250022093c19b80e321bd093e23f847108ea04f42bc4143a11603144bc885508f60bd2087c14314b6043c8634143804e3014201827b049e01f414d83e714a209740a182c306ea38a4135836d0ac6397c19c8333140a02cc4b2440380fa009c158829b8536046c2018a5b218d100e52890e302d60f961e88db0853708ac86f8a5b0902100a013c07d06060c741f38a51004e296c1f2827b05360a0c79e8ecb20d60dd424443e594a20c0c18e83e507a237ca1f2c97b004e05ac02cc6d50a1e16445a9402786060c74528805902e63bec76582af1e660acc15683910dd63cfc19c8e9f0666009a188c311063a0c0c5d2431196da0c1c5ae425d87ca165a0b5c30902d6033c55685ed02fb0064232416b82d63cac36486c506063a3a0b5c30912f6051400c815b819e2ab403e838703d62644232816b1556037432b8aa113be157454c84490346056a044cbb306222d8202cc29907c901562c5841501d605f422684d901ca015412e808880ab015402c459b8b3616947808ef7060a35ea2d2c5a50b4e0c146be866f1af1169e77f866f1e05169677c866f1de9166e2cd86750d0e369479b83051ea1166e8de859b060a368c33d8da68b373cd433d8f3a8b2f32541838ca68b1f063c0f840f781ee03c45e8453981ea14e2064cc5f01fe0322203c0cf0a76101a2b2c43506a9158e23e87f48abf386c6dd831d1bf1130626584c1066a158a2aec5630aba12dc2af45638996130454941c5819e14ec0e245618e1e1b9a2afc0cf0a762a7a2aec0cf0a762a5a187cb33163a0c3c59f4485819e2ab2128c2f300fa000424f807d00020dc412843bf9da23d3c14a8ce681430efc84b84850dd6195c05045419a4a0cfa29dc0cf03d514e63b08c5f01da333a197c5f32446271c41d41d38352074a15aca3b1e4e0a5466b40b9856a02e4343832e8a673fd4245451f819e439c35591968a17422c432850b12f1142603e82ef0a0f0e3c160424d9402093445c44cd899a0a741428bce85af0b6c05682d6899b13345e844d78c663e548d644cd8522306a02fc3910fe100e602f803889870e442f244bf9f2a1962259c8bb00021c646df40d3817a034a1ecc3d91c6a39141838e3682e70a341f2400f801e05ca17dc00f05f50b5600782d48953003c26b43a7801e0e9a0e9c00f03a501de00780768853003c2144485801e29a2047c00f011d11d6007873e88db003c4b14465801e487a228c00f1ff1113e00791a0835b003c0d640d3801e034a225c00f12e510e60078660886b003c4834431801e3e2a217c00f0bb500860078020885b19dc61f42e383ce0b8a215c36d06d62c7a0cec5210a5e0672213c5f91421104e11f8c8e846b092c11a8ca8881f103c1258858881f38b411f8e6886c30e3c11686230c4226620acc15902ba01247d04347868e0d8453b4409854a0aa464b41c5838a2a3425e8a9e87ef07bc073c0e708120c6c1fb44099bfe0c9c6d94251881210d412844099a8a351c1818d3e81cf039c6aa41e18eba07845094407a44a491c46543ff87ce2d7c5d8831117310f9e1f3897116d50f9e181831d17450f861f08afa853f28fc14f83da87cb0f94676831119b10f96181831d19bd0f8e5ca905516490f861438b58853f0c7c189829e87b7291c25a43d987b23b541818eca87b30c741888ec487a7095c5d743cb95fe2d5414c8b7683631c6c2dd86cf031a06c418f891c8793390c1518cc0862b0c5431543bb896637821dcc3131bfd069e1dc83bb060a069c6b343bb9486) (ReplayFast.packedGroup 6 0x1d0c56e8b49168a2ccc5a78037166d079e127829106f906be0d7811883170a7c51f83db03160a1c77d83051e09062e14f827b19d901d61e583e1051a0a0c581405f80be089c0c5807503ce097417884c284bb01f412e88de83b3076414682911abd07666b682a31aad01d602f818b079e40e4160822700fa017c0c583d1071e00140f38075074a1e4c37888de80eb017c03a818b07a201f41c78005079e07620c5c39105ee089c03a832900fa17840c585f91fba002c142835b06ce1a7c0a781bf0102285c153830105fe0c2c1438ec7060a3b321b3c05f03ca00121adcd6d050e35da17bc05f044e01d419481e700fa0e440c58005050b0a741488285062e359a168caef050e0a7476c42a7871a268405888a0850b0a741488eb684f70a7c25a830519bd09865778285197108d665e826119e9089e11a84c305e201f411a82270e1e0e4432c807506520f541538cc904f60b4418c851685a30a9c580883f04f61b3420d82d106ee1c1a153c67f054e3302168c3b118d10a9e33f828519f108d611a82f100fa089c11a805f0e1e0ca403a83d102e219dc4568fe9002508d6194807507221782113c5f50bda17e42df85bd00ea017c194807d072224542f08013079e0b4481c868f0cee44940b8812f0cda0ae425182f1046a49444588a2112da079428f8f9705b206fc2648a1c80eb0d6c1c88074835f2c0414b8af680eb06bc321832900fa44b432c85ed0bea01d41538a8711be01f417b912280eb190c03e86590bea17b4896832905620bec11388df0566106403a8d070cee340a113c22705a20a8c2bd86c50d923a3a153c2a700f906961b381a505460a747244367998e338414b8c9686870d0c14e86930cf63d8a1a1c3370cf23c3c1518e56866f3c241518e50835f0e4422a833680bf06bc1c8805f07ad0cde284800480bf0abc02f42f78cee0a6a134c297193908c676d82691e1105c619b8170835f0e441ee807d046217e438784c307220ca413282f7035e322c33b85f084630e4403e832904610cde1e4829105163292194d11100bd0c2635f922b0c31095644585328497004c495825504960a2c1be425586120a44127825517990c261be825518010a965a68b33054a2d0a127c24f19c10bf6211841f1a0108fe00091be81bf037c2e7845684132d1458e850116a101d625880751f32082211ac40f046a0a8c148837d047e389211ac24f046a104a030c52f0a5613f403042e9918a0ba414982a51c790ba6775828b1d110b8e68282911dd505e60bc82fc857b0a2c599426b84d632f41548eec84d70a4c1488d0884bb0d0c171807d019e09ac12e85e884d709ac17482ef06520af2174d039079e0cda009c43700260a4418442bd86b609ac171807d019e0df41ba82e90cee077c1b382bd07ad0df671b8cb305463b32174c0cf00fa0b8c1ad826b220e0dd433b83670e1e147c17882e9037d0dd621b829119cd0d9e7a4829119d50d6e2c6908520390ba637886c30c3e0ba2135c07d019e09ac1a1c2ef01890bb62fa870e85c70bb41a182e301890d0e176807d019e09ae00d86310bc222b42358643085e17b413543399a1e3dac1518e9085db0bbc1764337857a071a176c2f505da0ca617891ac85fb315c62a828b18b90bb617a80c5019e096c84282ec84b701f412d86c9086d096e03e82fd04b50c261458ca085fb01f41518291231d0bb603e82ed079e40e4062910705a21a7c1b382f105ad0bee32082fa85db0bd406783d7204a0bb415e8525057612bc84782fb875617d432c42f5819e1dd2174c2e905b50b461688d0d0d8a339a168c6c30f1d0a9e5a586c322450a6e67c8ca5052e335213dccb3198e0a14670426b8bea1c4a130c28519a109762048ce9054639ba12dc6c919420a2c65e424f99660a2c64b42279ed23d143618f4a8027004c65e422386520a9a106c20d03f2002c16842218902031210ac833209e119a0ecc37d0371074e360836883830d740e94183870e0762047c2f3011d035625e8182802f13f400b406581d6035400e806482b7056c61341a7951e00744cc418b90763fc448d406180c200820aacf7d031503de06781550612057409f904c81ab10343a940c98192000c07b80d517c1032629c80c882d70a5c742415b852e302a0a1c2971d0502e605c82fd053a198a05cc2fd1bc60a8c6d740958c7a025413f404d97420c145974049809a050c48080cf070e106c35086cf01720ea40ad80490722074c0fe8aab038a26444ef897f03461f6455340b9819e18041c88b8a809b050c20b8901041e033c20d85fd03f619340b581a704461a74300837304b6089c21786d1181a13dc526804d0a46210c2bf842908a613ac05c416b86da050c0ad864d0092105c1b881c1007a083c067841b0bfa07ec1c881fd12fe1abc16a816b03a626444738a77154e0714557815313be0e6c6b2415b86e2083c1b687f680930dc4107841b0092096c0ad41c1842a088c0e0804986e2050c1b6835d0696033c1c3833907220884024898112fe27442db8a72844719340a18901083617f40d3860106d61e245268c0c83830dc40a18215019e0e1c1c8836d067207f44bf81d313222aac53b8aa7038a054c19981c113bd074e00e8345130507164c880dd1555050e0a186cf0da231ea0a1c9010d9e20d41cc818f028617f40fd8485038a19242b241c58da2)) (q (ReplayFast.packedGroup 6 0x24e483489e11552068c3b58fa324d505fe05386a1155a163437f86f1061a1944062815fa0ee0b3c26389c902da01aa0a7c1b9155904e6771828d19f504863578350822719445478aa723220fa429f84670b061e743d087b10ee6141419383250555035629b852721f102de19b8cce807723342628aa0804702dc464803b114a233444d804d0ffa035408980230aa63f1423241198dd63f8431f843481ab1ff40268393089d02de01d88a5119a226c0d187ab067500ee02680d50076226c466903f016d035601088cf076e1ff422740b78046232481388a50076008c0dc86a117e20b4a055c2d104c1029601e81ce812b110c44d80b1131101ee0ff8281074d01be0f3864480db01b41ac835d068a281a036c34714260d2c50140018002086a026c021119d00d61fd83bf106a00d4872806e806b012c026883507f600ac210807b006a0a5405b8e950f1a095c38f920f1ad60adc68f80ed009e177c0a5806c806b32a46598257041e483c6768c6d006a0adc3c282b918b63e7404a8cea80f7012c1f9804d87f6013414a8ff51d9d01361fd8ff519c9012e41a83fb1da633a40fb90e51fea01bc7a684210bc6012c7aa820f083608b412b8d911d4a01443c1875f01561e1c0a4809680973fd47a685e30d42012c9078d91074600d41068785065a084c7ce8bff1d4a0adc15c8d2b012a3d4a025c421045a095c752860500961894353809702721e12025c4210faa1f5c3c3871d17de02c4438403383f617f4236402f8cae017a016c2011b0100960d78119053a0a8c5ab40238046008422a88948047223400e88888043008437c86f11199008637888a3005a017c37886550cae008c01080cf097e224c46c854b005e2324846906903be12c426c88a711ca059c32e840501de2304012921d116100be3788021005e405c453402f80fa00b402f86f1071e008c449859312ee1f42016c6f70de223ac2c68c7a804b0d7c06a4023a20e008636f822e801f13dc01681bf21ca008c02180250246003c067819903e1003e00785690042057c2a8402180460094091807d230a010c425802f00420a4c7d780868043008c4259185001e00b427b80211fb22efc5d68bc515da2cbc210817f127900be01684f700423f645da8ae5108e2ee4210893c804b008c00784f700423f642b9852b0ad21484017848b0b5e00cc012911d048e2d1a019c865004500be0ce802309ee13f409391ff004b008c03e8043001e00b40ce84f704123ebc11f40238ad2008c067800f0db5008e29785210a5614b42b7802109ee3f64007802d0ae615a42488a95004a13cc01184eb095e008427b8fd9004a15cc2b4849109d607ec27d8aad234a10e2012c21d161e2c4c22d8b10801f3fc43e68551005e00942fc81fb0aea14bc8598fdd009600cc0f4800f07660dfa019c5690a4221da017caad0bf207ec27d855b23d100963e685f909ee00847ec81fb0ae613ec2968569019e42cc8068fdd004a012a016c02f005a1f34859900d0bf23f7402583d10a5a033c27b80211fb207ec2b984fb0ad20096556856123d210e4012848c805f15a401686d90bf20972016c4f709fa3e34435802f005a13dc0108fd909f613f4296852f00fa01ec1b8836b05fe021c1a0829504ae2c3c578820f0a022c52017c02d09ee00847ec84fb09fa14b429780a5005e0bfc435854104ae083a016c02d175a2e84026830708362f1a016c02d0066095c156808700fa483c1078295024100ce05290e5005a15cc2b484f700423f6424885510a5a14bc19f84f700423f64911803317522c1c5718b2717561184210814f127500ce01983490416063c582420b860a0cc4590418f89ee00847ec8b9d15c22e7c2308421127500ce27b80211fb200cc0c7814f060a0e2c5ce418f89ee00847ec8b2b165a2b6c230842114f500ce27b80211fb22c3c578814f071500b60fd857500862194872802d00f60e0c156809b00660182016c86521ca15448c284f700423f64296852f177e2eb45978ba1005e2f1457685fd084205fc1e9833f005a2dca0afc41b0db901ee067863921ca09442a883d110e900b6198892480433fd4010807b014a00b401e807d082e222c0c7820b02be2bc418f8b14805b148429584410be613ec27b86ad014a14bc7d5802d04ce09ec5988317176109ee18c8325164d099e27b8829108e0822127c1ed09d207a2016c5210a561104052807b004201f4296852f11ce3eac1c8802d031e15040fe402d8722033c0fd852d10e600b2105c18f165e0c7c5e3415f8c9a0a840c78b25063e2e5a090caf1162a0c4c582407b8a561484872922308810086295852100422fcc2204021804214ac290826708760484062402183f613dc27e852b0a42082c27284e300fa093c021900d120218e44e385f3088201ec87280850042057c04d808704f606fc0f8822684f700bc14483e2849f07ec2b984fb0a5615a42908491111642cc01e84410caa112a105c52b0a4210f4133843a841306fc4a38932809713dc105804b008e093c0df820904bb13dc8d4424f808e067427b8b41163a093c18b8b42849f14ec4094227844e403412742279666089c432830f163a0dc4193800116a21b3c5a642279666097413d8b43010e0a5c1138b3c84f70af45a1425d854a093e24f80011699089e062848109ee100422c85750ae615a404d82b3055a) (ReplayFast.packedGroup 6 0xe603e806f0026092c12d82d705b218d45138039020222c209ec07d03aa00b400c82f109ae017c2a7925d09ee16742b1858908f2144409e81e5005e072c2e384bf05de2cec434808103be033c0bd8c0303b609041b0910c83b700b427b81e50b12153c92e81d500be11e428888690b3a077c2b1813d02f6300c03e801909ae00bc0e585c7097e11541778b3b08b2067406782db071e0b5c11b41d5805a162463d419d805a079417789f5033a0312016c02d039f00bc0fc80cf073a20c2016c1e501ee07940ae802f019e1ab434e802c805f033c213802f019e22d403e80cf039e2dfc0678a550c6201f415986770d060ce20e7c2ef018a162c63d41cb8b12033c50b86db0862017a033c067131d07062d482e305520a4c65d41b7876a0f3424241af8d8e437c45b90f106060e520ccc5f903f62ab432a82d4832308d456f8af2831f063c0c8829d052237320c8d2871bc5063e9428c7c830f01242478371030d030602480c106e2012a0c2c185031e35541828df2831f0c1c18f8d44830f061c0c782a1077631fc1838c8c831f37c471183071bf9061e6f585351bc105d602386c682b3054c1a74155819e07b40ba83c50a52056206fc00f02a9034e4fd801906d62dd417f8c1701a6027406f41859bda0ee46a3417f91ee037449a4113819e1dfc0e28363021e075408941778bde006406784651559057e0f68a52827f04fc0abc36b02a3467c7f0414f8dfa263a0a6c0cf0efe040c08987d30389044e0a88934820f033c1fb4105819e07bc20384f30abd039e06781f101cd009e013899106c623da072c1c113220d2c4c040c1874602bc15080e516b5012e024883500960302057c0af0969022618880888207033c0f680e6811302245cd40ef878222aa072c0e5063e0c1477d40e59afe0c1c6b940c1856a0c7c41b8d66815f02bc66f830519d902be18f831319b1012e024804b018220dc14480af1a210306024804b1476319c057c31f1069012e14382a11dde02bc6b792371dda012c1838ec9027e295c0238ff50dde05840c88fa0815f0c7c76940878bea11b203cc5f508da01ae21a8bfa80cf1bf44c84055810e0964141828715ed01360b88677002500ee62086711885008655680cf0b1a008432686da80430154081801d155e00ec02681b70041013601d8055015e01e45568103003a163483b82cf009a2a840e584e113be41a42d6806b0a4a05340338a99098e20cc28187ad088e0baa033c58d09c216b42929062809b0154057807902060074556858d20ee0b3c2a58aaf0b321014026849d14ba153c4ef806b02ce068c27a81b90d421dac3d68fc90f721b8c7c2404d80aa040c00e8a99016601f201dc055015e01e45568103003a1634557803b069e4234834810700ce0134273907703ba138454c82cf13be2a842c387ed0346436a033caad0206015400e8aaf015e01e401d834f20d2019c55084d90181019e0578103155a015400e8aaf00f200ec1a7908d01d607a408390690962044c0728a991f2a0b3c2a58067020a032c081801d155a3e54167840500aa02bc03c854b211a07a483484b1155e03bc7e68a76820f015405780790296040a060c0af02062ab402a801d155e01e401d834f211a03ac0f49069022616342ce91d5059e019c060817717ba12840d48a2881cb161c22484690f321e743d082e70e7a1d34527849917ee032c28e85190342061483081fc8077163400e814d0a86041c0d391d51f2a41dc550803b1532112407288f2820f05342c2801d042a2a640dc86a10ed61ecc3db8fb70e6a1c543a6814f0042134c0338d4f020e1a4428d414f803a29744ef81a30365044e02a80af00f22ab4081801d0b1a2abc32d865d1542475425d82cf1532044c03583e908ce413c0ab411382060074556858d00aa2abc32e8aa123aa0b3c33e867f015e01e483484e10042019c0a587ab0f9102be5568103003a163402a8aaf019e155c81f925324ba277c01084b1029e2a64057815f1542475403e80c50ca2044c0bf8677030d044e02a8103003a2abc556858d24a6008481f89df0aae4974258814f1532057c55091d500fa0b94057811282ff040c00e8055029e2a64556858d155e494c010807d0ca2031405780cf0a3e0e3c67b870f19f1057e057865d03021a2c8f0414f82060074556855724ba12c402a8aaf0b1a494c010903f13be442455080cd03b61cbc4f6410380aa09d44c880558de21bfc4c986f1155a1bfc02a861d15223e54186858d23aa2a8c2249077119e1b2434786770d0606042c380af13c211a481f87990f3a24e4173873d0932147481940e58d4206e202ac07d0de20154186865101ca053c55680cf0b1a1bfc4c980b302be233c0bf89b913c2040c55191d5030f0e3c67a8cf7032607ca0bfc6f10dfe24e402a830d132602cc0728aad019e0e3c1b18ce082bf1bc437f8993016619443508aad0b1a057a02acaad0dfe1bc44c98055009a44fc2738a5d127241a44f090271551015637886ff13262ab47ca82cf0a92163402a89390aae26e488489e115460e3c0c3405589a60b94056805500ce041c2568aa281cb053c55686ff0de205fc7ca82cf1f2a029c3508993031e27d40cc80e5033b16e45bc4199819e16342ab82290db503964c98aa9119e27d449c851523fe1e54033814d01ca278456d86112335063e89f84e714ba)))) (q (q (ReplayFast.packedGroup 6 0x195c0be40a1800201f405080191242195403c83228143000469e80a103de000403e812320860284037800103120392050c01905ea06e432a807880b301640e3408b80020c84164408990b6007440d408380021432040c0010eea00ca03fc497100101de20f845d228240f203ac0530e5901ae00e899480733f6c85c8039094900160009069000901660008a330b1a06e417686da80ab016402a85a100d603142c9807503de089c92c90f10e86065c1aa4075800227d40dd810d233e1fea035c001170a000402c81ef051e02b41c78c8280b300042c681b90db617d40be405580aa01640de81e9241901660008055003a410c0dc8b850d4207a448189df13a242341ab8169069a074202ac00103e2015408a806b027613542c0801d120641943e1874700b101ae035801d02c624d2035c01d00d601dc0a5807480ef1534555407580d6068c02a801d00ea1d143a48fc90e7a46ec8228a9f23e20894555407582120152035c1670346015405685810a8e052c0d9857d0b2a1d2407a897480b3052c084405580aa0074011405588aa226c00e88a10e02228a024c00100924402025c37b0ac5012600080b7052e0a7464f4041800207bc05c4035800216445148843145a2d92019c0010009009e000832f14a9005e000909a80231b5c000c0c1072201f401a80010022033c024850f219a07ac0138017069e00cc0e2804080670004008804901020e1c3538f31014e00ca020c0cf03d6005c4ef8a991556068c26580b30a7a165201ac01100fa3fc4367888b00164034000808102ae062a019ca3b056a0a1c51b4001872200840088019000217e423240018022010417980f7002201f4821804105e6488c0408019006a07f44bf80010bfa1abc03580328003004404080cf0a1e012c0f780008083004403e92230102033c859863906d200d4556835920860d1a013c0cf015d005e0678066802301f40508081019e0e1c00b839100221b1c2dd805500ea06c436786d3028a08ac0c6836b06e604fc362831d11c215e43bf813d110e08ec5578aab038a277c57a8af9088e161c37090bf0346159a008c017004e1b44020827d0022005c01380a10d9e03141c8805908563f8401040418722033c47d4027802e238c1c88041004e008202cc5270a6e455c85e40278b42038c408815112f5005e00c8391002e009c287865702320082013c0170722028404080cf0d9e22dc363890b0786009c29684f710ca3f848b988a902a6221a013c08101421b3c36388b70b26004400c80270aee0dcc0d590df060a22a40d78fe702aa1c2c03b40278102028436786c7116e005c2c9839100220e1406085a1208604fc7f08f7d00da041c03f80d4802f164c1c88011014202041b5836f002e1b3c45b86c7085621940d780210722410c0368177228d005e0508081020208ac04483ff091100461c880a10102005c45b8011019e057c2d180270ca6020c25c8112804f028400b8081019e057c45b842b1152242c1e18027029605fa020c0a1010201641d0401780220204367801700822194329900b0ada0e14044808a802f1b4c3678011019e144c4bd810301ce168c00b80d302161bb43bf814d22e5004604080a100ea16ec363839103621b3c369815d0022416c0fe91af03c102860958081014204141fd8391019e2ab41de81eb021e0712095c0cf07220204050810507f62e2c0da82f300d9041e1b591391fc20504293819a820b0e440678aad078e410c1c885a101420204067916d020a020c179806d117504160508081096502860ac82f1019e2ab40508159171607f41da86cf0da600647f081190bee195c22f8b8705e60412050c0210b421b3c04080cf02c20a3c050897b07b2020c0b98c97015a033c0f5814f0255028636986cf00320dcc050813f020d05ce4bd808302e505861798159819e0e440ac8aad208601b20acc391019e0da410282f902b20ae48ce8e6d0a8a04b43478e6a82b3033c1c88aad036e1baa0aac081216205d40b0412b8a762642025c0810dda12e484b8705027e43dc15f804a81ef2404806850f0189020603e808106da0acc37580c187220082040c391004202040248019019e0db47f086eb058a1aec35b8647085e17bc121826d03a502be0f5815900cd02061c8812b015e03dc1b880811fe20612040c0f721fa02bc1b68081030e01f2057c0f706da033c0579237241e05540409227058a2542057c12b015e029c07b807d06da04f43758fe121ee0acc060413d819e08ec0598886825703dc1b680cf025502be07b836d019e02bc095c1990a1d02be07b837121fa02ba07bc0f706e20db40678aad0dd601f416282b3020217b40ca826d06d104064bd805906c903de1b68019019e2ab4375864705a9020615986eb004100e629390c4805f466c0f4402da20e073c01c802d211a00bc0ae80f71f86060a01cc02f0072020417881f881030204016908d005e115403e80cf02021abc35682f50b1a420409084bf0b9211bc26c882d0fd219b4026837907ad0406067802d0202017c2c585b308f2314c846812a8203033c016807d062a020601682f500be12042c585b2805b00b401cc0cf0fe100b61e781e5005e006401681cb0b8e075425f845505de16242a7925d00be11e42888b3b09ee16742b181a1221212c40ce808103be033c17884d700720acc15683090279) (q (ReplayFast.packedGroup 6 0xa1c0db4151915a18ba099c00701d204362c6803281f301747fa81f881df01740fc8ff500010176003805d01f2000409982c31fea03ba07ec15f036210840ea40f980ba190c003803309d2139c0368659225a17dc104869101fd03ce2c980e9a0ee00ca02ec5ed0c86001c02e813301b7196404fc4e7006501762f6805b859601ec02f4007804603cc00382cb240e017a003c02301e6043407c808101b603f423e846f0066167427184d903f2063c2d585f90af2027c0e480e900b6001c02e8211239209ca06dc081004603cc0a881f90c860b0c041801501b6196207cc17301f2077a0a8c5f900663fd42c681b914b20482086c2e502190536077810f8186020207fc10d04ba054207ec0fd01fe053407d810e81ff03fc07c814481fb043409d80fd0281099e08284210389098606e81190466040a12ec4210369096e0ce81a30842066a123c115036610840e94001887e0004036412983e23f540948127023e048c21f806d048e093c20f8e0e849f07c409481270246385a123c1f10252047c0918bf8825307c41238bdb0252321a123c24f197a0ab41238cac849f076c03e8fd504ee09ac3e68bdb04b6340c21f824e84b707c40978c86849f0bf4036424d98e20c5c673424799ce08f400a4245884201b2011c0230dfe0082117c70f08c607ca111c2cb057e07e20d3c1a7003a25620ebc9ab003a075a020c555087500b6016804082df00b40b7402f805a00ba10ac02d049d02560168094804700b4011420d805a13020fec02d067907be01681ee83e300b417c41ed805a07c20f4c02d03d107ae0168a9283af00b455141a7805a27620b6c02d153d007e016801e81df1efc13780148157133421080aa81b313340868681033902e62b581ae81473e54036408d80ce022602a805e804300b4010802d01120194033408783fa17ea039c02d0172262a036c02d034e1bfc0168021005a019c4248065876a015617a808703710056033802d002a1b7c0104015805a015400a81d7003a284c8f7863300ca01b40b6807c80db00b45048a0b098e283c1f481b9041a1a847b6807309c22832032c02d03ae007400a8a0900aa282c07788ab00ca283c0dc82f50d4219348c84065805a01540eb801d01de285400a8633142647bc2ce85890a9e019406c80a300da339a032c02d0a9e16240eb801d1156015407780150c66284c8f7859d00ca02340518bda802b00540c0c55509d2497200ac02d03ae007402a8a0b142a22ac2c681b905ea00542fa864d141a09740c082151375015601681d7003a2854398802d00aa01f20ebc96d005a1bfc4b341bf829a043420f81b482cb019c0918127210101ae0169215099613440354111805a07b40c740cd83f607fc0574067805a07ac03387ab0065017e010802d8b62091c02f802d015b092c0bf402d80be091c03e80ad018a083c066802d0562088a016c02d073e075c123805f015a03141078c7b0b2206fc00886a108aa032c83d8fcd02ca0932066c05f005a02b463d856b048e01f4062820f08aa0acc15882c1045e04448d88223048a033212cc5bf15b1093617882dd058209341a9925080bf017c12380af005a01f4019839d22162794283424b815e0312123c4c3073a446a02bc247049500060008056809b0004026418f8002063a128c00113cd05e60008178849700044e942478002273a01dc001007505c60008170832300040c84241800209020ecc00103b100960008024848700041a141a580020692037c00100dd070600081c08463000411840ab800202aa09cc001027104860008120846f000411b40138002004a11fc0010535088e0008222826b000409a423b800217c211ac00105d108ae00082fa844f000491a4225800210b200dc001003503ce00080f2843b0004354421b800217fa10ac0011481083e0008630841b00048e2420b800245a2104c0012245081600091248403000489441fd800222d20fcc0010bc1079e0008caa83cb000471641e180022c320efc0011615076e0008cf483ab00045dc41d380023aaa0e8c00119f5073e00086d88397000467841c5800234b20dec0011e8106ee0008c3a836f000476c41b580023c1a0d9c0011d4d06c60008bb4835f000436d41ab800234ba0d1c0011eb906860008f62833b0004621419b80023d9a0ccc00119f1065e0008d34832b00047a4418d800238220c5c0011d5d06260008e7c830f000471c4185800232620c1c0011ce905fe0008a5482fb0004604417b800231ba0bbc0011b2905d60008cda82e700045c8416980022eda0b3c00117d1058e0008c2c82c300046cb415f80022b920aec00115cd05660008b1882af000461c415580023d7a0a9c001187d05460008f0a829f00047a2414d80023c220a5c0011d5105160008cf2828300045ea413f8002320a09ec0011ced04ee0008c3c825700046cc41198002347208ac0011829044e0008bf4821f0004664410d80023092084c0011a4d041e0008b1a820b0004698410380023462080c00118b903de0008e9681cf000476e40e580023b32071c001183d03760008be281ab000469440d380023382067c001186103360668acd0de22b3a060c0011ebe3ba41458e868173007406e8a9e816f00040d483b3070102be05080af004102ce0008e02815f0004050802d065502b600089f68143115400080a1122e) (ReplayFast.packedGroup 6 0xac0278019006200ec08180ed00460134003404f803200c401d802b006a040c0768023000e0204027864305e60ab400a8241013e07ca027c019006200ec0158035020603b40118005030604f420f810d01d201b201ac053002a00d41798006806b0204027864300760064018802b000e008c0f880fb01da0ab401a8159020e035413881f3021a11bc181857906f60422029c081009e190c01d80190062001401587c1000e08b4119820703e20ab4159824104c206cc0c581f30122116404f80530295013e00c828d0062013c12480e4809f0064018803b005605e40768023051a00140db85eb0f82001c03b8205009b04bc10d403b803200c4015800705620adc1118171009e046c01181f1009a01bc18e813906360c0c0ec803b0401013611680a9030e01340f2404f8056020400382b1003200c40028001040a03ec02e8022803300ac0c280190202088c069831d06360c0c0e8817b02ea00ee63c91d700bd006600281cb005606140408031000e032c01d8061009e01b421081db084a0064069404b815e1c3a00cc5ed03be078418e831b060600640e8817b02ea1a7463c83ad00960b7c31f8609085d012e0258be4809f001c01d80eb03e208b4018804f000a072c01581850bd602043e0841500d217b412f81e701a601c41f583ed08b213fc235831d0d5a0742038c7850f1a084c38f84f9042d01a6003803b01d607c41168031009e00140e5802b030a17ac3e081db00d21e143c5878d04261f5c38f878300e2079c15c819901a6180c1b1862480d3020401880050056072c0c281db00d207442fa8bef012e116427f810d011d01a618e80d28077001c011803b004600140408007000201761798032807704bc09f402b81020014003802b00d201fc000402b800e0b8410180810c9a017415587710f6a00c401d81e700a207d400281cb00560f7c2fc81f1045a09940ed80d3046e1e0c21086050bc611643af87650ece19643c3871d0f7618dc04b807104f2189438885830d460b32034c08100ba00c400281cb0126076c21080f300d9017600380310076020403d9223000a001c0008099048e017408d826680bb0014003802300d202a404e805d020a039c15f825b009b18f4026914e813b00140038421038a0afc33b825a8133026401180b1015202740d9811903a60afc1588bef031603dc3c2863d1f3a09fa04ec1f1045a014404e8105029e0afc0cd914f0eca1c7413c8ff10255027602881f1045a008c05887830f9e1d940de871d04f23fc40bb409981d6046c0e28105075e046203dc03101da01ec0114093800e17e413280f3013e054203fc2650067135c019407b8102001c17990b280e70bcc00a405d804603b415881048077001c12b82ad03e200ec02e812f043901760038005000217cc02e8952807700ec0034053883e298403f403b84ae42ca018c03b026a00c40028007022604bc91180008063050401d80e3012604d400381f1045a099412b8153022a033c302803101ba0afc15d819d02ae18f41998219009b1d7c7f1827e8063001c01d813503e209940a98257022a181400281bb0bc608b40a080230162038c04981f704a20f7c0188fcb00a61d7c3c3870907de3fc40a48166807705040ae815f000e00ec158864301ba02640f9804d004607c40788265027605f406783030096058a026c00700760ac406e80990c860ab408a80530566067430382af02ae07cc22c85ed0282024400281bb006203ac26d804d027604c424b807b01a21cac394870d0e46087c05a801d03ae0e6c0d381dd00e5013602680068133001c15982250339013609781128077001c159803a806b04ec03081aa800b02047fa85f7000a196404e8099006a01341fa806d0326008430e8012809b0134002810d01d20ff2002c479000a0262026c00700be028c02f8023013a00d42fb8ff5014204d40bc870f115a018402684331f8d028e15f89ea813b026401a85f7000e0ac45f2847907e201b4051809d0045028e04c85f717ca0fc400382ad05e63f540514099806a17dc003809900da3f641fc8479015e0ac4156809d00460bcc051c0150c66090204ec4d30276018426981aa813300d42fb805d08f210cc85c8be50e1e0132047c121039d018607a80ed028900d624381c3115a11ac08680e90951001e003808100c201142438401018e41ac04c809d006901860308032810708340fe84b702da00744d3406181f20004077859d01460204003810d01b6173445686090c1e02f405d8477015e020c00a806102160b1c809808f10850186030823881b7036c07cc0a3000e049402cc05900bd03be2ce80a30102001c02185f901de12042748659018e01b4086819301fa3df2077c007010245bc00080db0c4e021e043805e81b70004040925d0aaa4742051c033000e036c06280ef037e028a077c2e50045036e0408221000d03662b8825480bb41e4019400780660bd402e81f901b2001c8ba800700da017406d819101fe05cc21080ee800f0364079800681b7036400380db01e713a401940db800e017406c81f90bf2064c06d40d980ba001c09b80f301b203e40ee803281f307e47ec897f20d2044206cc0f301b2120c074800681e7001c06c805d01f203cc03640f9846206fc0b9841f01df050414380e281b303bc802805d046203e4099806d037e036420f81738396))) (q (q (ReplayFast.packedGroup 6 0x12008c15b0001000e20e84210005003e007802b04d23332007c1cb03060a640da400d800e003410480210d920692006c06703020044033805d000e0034273912d001e0642006c06d000e41a40108fd90c3a0032008c25300b9003e000806d1fb644b4055400d8002003c14e8f19001a30aa007c03105fa2f6a006c41f1e2d002e74382971e31002602c8066800f00a4006800b0026001c05791210469001e00980290012001c01981690002047c00c40078052003400580110012005c009800f00da2f0c00c811f1fea001a019c029001a002c0088009002e003c03682931706006431080728033004c01b80de802f3ba47b8829302a90026009800f0016002409382f509e1004e005800d00520704007800905ea0064278401180160034014861b002600440bf8265009d00468c280af2241003e005800d006607c400782650159003e019800b0012003c00882f509dd004601981f1001a002c01a817f04c6003c27180170ab205bc20d8010802f07b400b4035801e00d4890400f8066002c0068029006e070411a80a5018a02fc00780d91ef900ce005800d005200e401981c08073002c0068127003304bc00b40138382461411a400b801a004c05787cd001e03340149223201a3fd401c806d001611bc8cd8019025e009c0f74019801a004c057900d244600e4036800d003208ea01cc00d002602bc911888b014a00d627180668027003401b80130f9a222c9118ff5044e00d40528a83007202dc10a4039806a42d40334035802617e47fa87cd24464034387800d001200a4036800b09d613b409781c700bd004e00680370052174c4568013006a07c2009c06705e641dc00a806d1ffa18840348012806b0034004802905e6031410284ef004f019402f400d855e07fc046400b80020034018829118410026004800a801b01ac0aa400980120bcc00a8027007600a408f812700860034156804d006a018a006c0270086002409382f3002a00ec0148235115a00e47fe806d0c4201a2005c00905e6005401d800b001a22b401c8ffd00120bcc00a800b001a00a401d803900da18840138013025200f4000806b052204bc6ec403981c2137c029400d8052070426f806d0c42013a005c00905e600540708027007600a415982ad239e01b431080350016093c896803d00020aa47598f4f047a3142005c03b00120bcc07082b3239e00d400a806d0c420ab4014800d025a002a01ac25903e60172006c05702a9002e0978dc88013019c01d81f1004e002c00680090052008401a8039055e022201cc0c503e2002c00680090072114426e8629045e070201cc0c503e200e4132819303e605fa01cc0c503e2004c131804700020e2404a824c806b186c228861d00d9009e01d8029009600e4036802703e2031402a81c102fe00d41328001003209aa02ac03b009600e401380c5005201bc10284f30ba6017c335805503721b9c15d88fd00f101be01c806f00e30064036406f8076012c01c802703e20084062826504c617e43878257045a12540378cbd17b632b46858607229e1d9c3bd86f10c7501be37f809480d7340c1488ee8804f01b401482f3002a188401388ad1ffa01a4889801280d3030c8b780c0804f00a402780a7024e08d40138128809f00a40e0817f006a009c13580008073012c01d80290072038426f80d700a6031c0e04039809600ec01480c50072013c1024039807600e4027c4dd00cd012e01d804f0095015e74382a31a05012e15882b303fe167c01b84af0a5610440d68578807700ec26c80668077019c025805e805300a4036803b09a6008a025c66b137a497201dc05d00ae00a40368037009600ec030c5f50371012e32c86410e1e12c402584c7097a018425584a7022e45e2013d16b004d018619a81ea80af015c02ec037035d015e02b8655019a01e402f4057806e073a029c0371f321c3c028c5f5039d013615882b31f3100e6205859f03e201341318265007214a47d6402980ce12c483c401d898a133c014801d03d5013e11580b8809b07c41318265087d012e258870f0106430401dc06d00d6131c0fe40378b1a019a01ac12d04c607c2019c123028d00c667f8bd91a0610fc122402b853a0a8c7274029899e13144ce40198c3a0082003c8051edd001678a84211e3100060028001000e00a400c918500ad001600c8007000a00a48c280308003001400380190052461400080810bf212043874029800e00a415c8007003200a4159802b006608740918007003200a4159824a806717b4025402b803200140a6800080530064002802b0002053400382ad005100ae00c8029013600ac019817d019e0c6c84581668067001c0158029003200140f8825f0562043c011809b2116020432185ed0cb2116401a80f5020600cc0cb4035827a022c0b04033838a00dc08c402b80320594003402980320014003802b010200cc0ce81a3006a00a4091818c805317ac01481f1018a08b412f8459090206540c581a100a2107c03883ea806b001404080190062001a019c0330032092c00c8007024619f405940338102006406180068057062404080190056001a018c0c3000100ae33e80c30279006600280310056020400c803b006a040c0768091009e013400082050bda014c0f2804b02e201d4116803280a70014026808100023fdc003404d806a) (ReplayFast.packedGroup 3 0x94000846f233600b427180708013000c00385ed0036119402f4003800a0004001809b0e85000e002800304a602ba002c037035e019c0028001006e03142408477045216cc00f85b50a4200ba002c067000e001410781f90c86002403086588013001c002820f001211bc012801b0002466c013802c8013001c002820f03f2000401180c90cae016a002c06703f6009a001c0c50003000401b806720ee021a000c05d00120034092811d0002121c02281cd007e14c401b921880030024006811d024a0174003900d087e01b400080030016001420f8c2b052e303a002c16b1e2d000e21f806d0002000c00884230286)) (q (ReplayFast.packedGroup 2 0x19c00686590bee17d40079197083a01b40cf801c801b00dc00180070036019c032800b0092002410480050002008c00680230042134c30f806d002a414c04281e8801b0124104820b004a06a40f1847309a619e40368041088a090c11f400b806e000c00381f90c86002c02886588017002400180070412) (ReplayFast.packedGroup 0 0x7d00ba00141298009000e000c000802303f20824321800b0092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25300 : (runProg 6 (evenMask 217) (s25300,get4 s25300 0) p25300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5326 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z6780,Z1782,Z1782⟩,⟨Z2575,(R Z7363 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z185,(R Z4700 u124 124),Z185,Z185⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5699 u124 124),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1985,(R (R Z6922 u16 16) u92 92),Z1985,Z1985⟩,⟨(R u56 Z2850 56),Z7464,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4922 u86 86),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1308 26),Z6054,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2175,Z7017,Z2175,Z2175⟩,⟨(R u64 Z3283 64),(R Z7648 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5128 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u93 Z1516 93) u125 125),Z6422,(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u45 Z2333 45),(R Z7238 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4188 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z967 87),(R Z5394 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,Z6812,Z1853,Z1853⟩,⟨(R u56 Z2647 56),(R Z7390 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4763 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R Z5771 u124 124),Z1111,Z1111⟩,⟨Z2025,Z6941,Z2025,Z2025⟩,⟨Z2946,(R Z7522 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z392,(R Z4965 u86 86),Z392,Z392⟩,⟨(R u26 Z1324 26),Z6178,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2226 107),Z7098,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,Z7679,Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z5167 u78 78),Z618,Z618⟩,⟨(R u93 Z1602 93),Z6518,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7270,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z5465 u86 86),Z999,Z999⟩,⟨Z1887,Z6852,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z7419,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4846 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R Z5825 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2057 56),Z6968,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z3047 u124 124),Z7574,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5033 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),(R (R Z6254 u16 16) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2245 43),(R Z7175 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3437,(R Z7734 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z747 u16 16),(R Z5205 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,Z6658,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z7304 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩⟩,⟨⟨⟨Z139,Z4586,Z139,Z139⟩,⟨Z1025,(R Z5494 u86 86),Z1025,Z1025⟩,⟨Z1962,Z6897,Z1962,Z1962⟩,⟨Z2827,Z7438,Z2827,Z2827⟩⟩,⟨⟨(R u87 Z336 87),Z4882,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1201,Z5986,Z1201,Z1201⟩,⟨Z2084,(R Z6992 u92 92),Z2084,Z2084⟩,⟨(R u64 Z3215 64),Z7602,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5072 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1428 26),(R Z6312 u92 92),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2306 45),Z7198,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3501,Z7783,Z3501,Z3501⟩⟩,⟨⟨Z820,Z5276,Z820,Z820⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6736,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7333 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,Z5373,Z906,Z906⟩,⟨(R u43 Z1793 43),Z6784,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R Z7367 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,(R Z4733 u78 78),Z189,Z189⟩,⟨Z1099,Z5754,Z1099,Z1099⟩,⟨Z1989,(R Z6928 u16 16),Z1989,Z1989⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7475,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z380,Z4942,Z380,Z380⟩,⟨(R u26 Z1312 26),(R Z6064 u92 92),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2179,Z7027,Z2179,Z2179⟩,⟨Z3319,Z7654,Z3319,Z3319⟩⟩,⟨⟨(R Z590 u16 16),(R Z5149 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1530 26),Z6438,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2356 109),(R Z7248 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4244 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z980 87),(R Z5405 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1861,Z6823,Z1861,Z1861⟩,⟨Z2670,Z7400,Z2670,Z2670⟩⟩,⟨⟨Z250,(R Z4784 u86 86),Z250,Z250⟩,⟨Z1115,Z5778,Z1115,Z1115⟩,⟨Z2044,(R Z6949 u92 92),Z2044,Z2044⟩,⟨(R u126 Z2978 126),Z7533,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z396,Z4997,Z396,Z396⟩,⟨(R u26 Z1330 26),Z6198,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2230 107),(R Z7128 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3384,(R Z7688 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5175 u78 78) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u87 Z1607 87),(R Z6542 u92 92),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2476,Z7288,Z2476,Z2476⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4554,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R (R Z5470 u86 86) u124 124),Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z6869,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z7424 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4862,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1189 87),(R Z5840 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,Z6973,Z2062,Z2062⟩,⟨(R u64 Z3070 64),Z7584,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u26 Z469 26),(R Z5044 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1416 26),(R Z6272 u16 16),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2250 43),(R Z7179 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3454,(R Z7738 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z752,(R Z5216 u86 86),Z752,Z752⟩,⟨(R u64 Z1643 64),Z6713,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2512 113),(R Z7315 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩⟩,⟨⟨⟨Z160,(R Z4612 u124 124),Z160,Z160⟩,⟨Z1034,(R Z5502 u86 86),Z1034,Z1034⟩,⟨Z1967,Z6905,Z1967,Z1967⟩,⟨(R u87 Z2831 87),(R Z7444 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z348,Z4893,Z348,Z348⟩,⟨(R u56 Z1219 56),Z6006,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2093,(R Z6997 u92 92),Z2093,Z2093⟩,⟨(R (R Z3260 u125 125) u128 128),Z7618,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z5079 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1438,Z6338,Z1438,Z1438⟩,⟨(R u109 Z2314 109),Z7216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3517,Z7789,Z3517,Z3517⟩⟩,⟨⟨(R Z824 u78 78),Z5298,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,Z6755,Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7339 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u86 86),Z5377,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1828 107),Z6794,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R Z7379 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4745,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1103,Z5760,Z1103,Z1103⟩,⟨Z1994,Z6933,Z1994,Z1994⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7483,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z384,(R Z4954 u86 86),Z384,Z384⟩,⟨(R u26 Z1316 26),Z6078,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,Z7032,Z2203,Z2203⟩,⟨Z3327,Z7658,Z3327,Z3327⟩⟩,⟨⟨Z604,(R (R Z5154 u78 78) u124 124),Z604,Z604⟩,⟨(R u126 (R u93 Z1549 93) 126),Z6458,(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7253 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4332 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R Z5444 u86 86),Z991,Z991⟩,⟨Z1873,(R Z6839 u92 92),Z1873,Z1873⟩,⟨(R Z2678 u124 124),Z7406,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z263,(R Z4796 u124 124),Z263,Z263⟩,⟨(R u87 Z1177 87),Z5789,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2049,Z6960,Z2049,Z2049⟩,⟨(R u43 Z3005 43),Z7552,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z401,Z5014,Z401,Z401⟩,⟨Z1362,Z6226,Z1362,Z1362⟩,⟨(R u107 Z2235 107),Z7140,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3393,Z7703,Z3393,Z3393⟩⟩,⟨⟨(R Z692 u16 16),(R Z5182 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1611 93),(R Z6562 u92 92),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2484 u128 128),(R Z7296 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4562,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1007,(R (R Z5478 u86 86) u124 124),Z1007,Z1007⟩,⟨(R u109 Z1925 109),Z6874,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2750 56),Z7428,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z323 u23 23),Z4868,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1193 87),(R Z5851 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2066 56),Z6977,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 Z3203 126),(R Z7592 u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z477,(R Z5055 u124 124),Z477,Z477⟩,⟨Z1420,(R Z6286 u16 16),Z1420,Z1420⟩,⟨(R u107 Z2270 107),(R Z7184 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3462,(R Z7760 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z775,Z5248,Z775,Z775⟩,⟨Z1665,Z6719,Z1665,Z1665⟩,⟨(R u113 Z2516 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3773⟩⟩,⟨⟨⟨Z165,Z4656,Z165,Z165⟩,⟨(R Z1039 u92 92),Z5665,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1973,Z6912,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7451 u92 92),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z357,(R Z4905 u78 78),Z357,Z357⟩,⟨(R u87 Z1232 87),Z6034,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R Z2100 u120 120),Z7002,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7633 u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5090 u78 78) u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1497 93),Z6366,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z7225,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3533,Z7833,Z3533,Z3533⟩⟩,⟨⟨(R Z829 u78 78),Z5306,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1768,(R Z6767 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z7349 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4172 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z958 u23 23),Z5384,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1841,Z6801,Z1841,Z1841⟩,⟨Z2626,(R Z7384 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4753 u78 78) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,(R Z5765 u124 124),Z1107,Z1107⟩,⟨Z2017,Z6937,Z2017,Z2017⟩,⟨(R u49 Z2902 49),(R Z7502 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z388,(R Z4959 u86 86),Z388,Z388⟩,⟨(R u26 Z1320 26),Z6134,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2212 43),Z7073,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3352,Z7673,Z3352,Z3352⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z5162 u78 78) u124 124),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1582,(R Z6494 u92 92),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7260,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4358 u86 86) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z5448 u86 86),Z995,Z995⟩,⟨Z1883,Z6848,Z1883,Z1883⟩,⟨(R u49 Z2682 49),Z7414,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z272,(R Z4807 u86 86),Z272,Z272⟩,⟨(R u87 Z1181 87),(R Z5804 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2053,Z6964,Z2053,Z2053⟩,⟨(R u107 Z3041 107),Z7569,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z406,Z5020,Z406,Z406⟩,⟨(R Z1407 u92 92),(R Z6242 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),Z7155,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3432,Z7725,Z3432,Z3432⟩⟩,⟨⟨Z696,(R Z5193 u86 86),Z696,Z696⟩,⟨(R u87 Z1615 87),Z6582,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2495 49),(R Z7300 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R Z5487 u86 86),Z1018,Z1018⟩,⟨Z1943,Z6889,Z1943,Z1943⟩,⟨(R (R Z2783 u86 86) u120 120),Z7432,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z331,(R Z4873 u124 124),Z331,Z331⟩,⟨(R u87 Z1197 87),(R Z5867 u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,(R Z6982 u92 92),Z2077,Z2077⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7598,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5066 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1424 26),Z6304,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2277 107),Z7190,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3467,Z7776,Z3467,Z3467⟩⟩,⟨⟨Z810,Z5270,Z810,Z810⟩,⟨(R Z1675 u128 128),Z6725,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2520 113),(R Z7327 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3800⟩⟩,⟨⟨⟨Z175,(R Z4682 u124 124),Z175,Z175⟩,⟨(R (R Z1063 u23 23) u29 29),Z5671,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1981,(R Z6918 u16 16),Z1981,Z1981⟩,⟨(R u56 Z2846 56),Z7456,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z365,(R Z4912 u78 78),Z365,Z365⟩,⟨(R (R Z1253 u86 86) u120 120),Z6043,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7006,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7640,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z5096 u78 78) u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1506 93),Z6406,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7233,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5320 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R Z6774 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4038 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5353,Z883,Z883⟩,⟨Z1784,Z6781,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z7364 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z186,Z4708,Z186,Z186⟩,⟨Z1096,Z5701,Z1096,Z1096⟩,⟨Z1986,(R Z6923 u16 16),Z1986,Z1986⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7468,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4927,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1309 26),Z6056,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2176,Z7022,Z2176,Z2176⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7649 u92 92),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5135 u78 78) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u93 Z1517 93) u125 125),Z6428,(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u45 Z2334 45),Z7239,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z4214,Z35,Z35⟩,⟨(R u87 Z968 87),Z5397,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1856,(R Z6819 u92 92),Z1856,Z1856⟩,⟨Z2648,(R Z7393 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4765 u78 78) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1112,Z5773,Z1112,Z1112⟩,⟨Z2032,Z6942,Z2032,Z2032⟩,⟨Z2949,(R Z7526 u92 92),Z2949,Z2949⟩⟩,⟨⟨Z393,Z4992,Z393,Z393⟩,⟨(R u26 Z1325 26),Z6182,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2227 107),Z7109,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3373,Z7680,Z3373,Z3373⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z5169 u78 78) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1603 87),Z6526,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7283,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R Z5466 u86 86),Z1000,Z1000⟩,⟨Z1888,Z6853,Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z7420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4859,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1186 87),Z5827,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,Z6969,Z2058,Z2058⟩,⟨(R u64 Z3063 64),Z7576,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z449 65),Z5036,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z6258 u16 16),Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R Z7176 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3439,(R Z7735 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z748 u16 16),Z5207,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1632 64),Z6660,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2509 113),(R Z7305 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩⟩,⟨⟨⟨Z141,Z4587,Z141,Z141⟩,⟨Z1027,(R (R Z5496 u86 86) u124 124),Z1027,Z1027⟩,⟨Z1964,(R Z6901 u16 16),Z1964,Z1964⟩,⟨(R u87 Z2828 87),Z7440,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),Z4884,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1215,(R Z5990 u92 92),Z1215,Z1215⟩,⟨Z2086,(R Z6993 u92 92),Z2086,Z2086⟩,⟨(R u64 Z3218 64),Z7603,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5073 u78 78) u86 86),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1429 26),Z6314,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u45 Z2308 45),Z7200,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩,⟨⟨Z821,(R Z5282 u124 124),Z821,Z821⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6739,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7334 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z5374,Z925,Z925⟩,⟨(R u107 Z1815 107),Z6786,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z7368 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z190,(R Z4736 u86 86),Z190,Z190⟩,⟨Z1100,Z5755,Z1100,Z1100⟩,⟨Z1990,(R Z6929 u16 16),Z1990,Z1990⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7477,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z381,Z4946,Z381,Z381⟩,⟨(R u26 Z1313 26),Z6066,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2200,Z7028,Z2200,Z2200⟩,⟨Z3320,Z7655,Z3320,Z3320⟩⟩,⟨⟨(R Z591 u16 16),(R Z5150 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1531 26),Z6442,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u109 Z2357 109),(R Z7250 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R Z5409 u124 124),Z986,Z986⟩,⟨Z1862,Z6824,Z1862,Z1862⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7401 u92 92),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z251,Z4789,Z251,Z251⟩,⟨Z1121,(R Z5780 u124 124),Z1121,Z1121⟩,⟨Z2046,Z6950,Z2046,Z2046⟩,⟨(R u126 Z2989 126),Z7534,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z397,(R Z4999 u124 124),Z397,Z397⟩,⟨(R u26 Z1333 26),Z6206,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2232 107),(R Z7133 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3385,(R Z7692 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5177 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1608,(R Z6550 u92 92),Z1608,Z1608⟩,⟨Z2479,(R Z7293 u16 16),Z2479,Z2479⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4556,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R Z5472 u86 86),Z1004,Z1004⟩,⟨(R u45 Z1899 45),Z6870,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2731 u125 125),Z7425,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z300,Z4863,Z300,Z300⟩,⟨(R u87 Z1190 87),Z5842,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2063 56),Z6974,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3076,Z7586,Z3076,Z3076⟩⟩,⟨⟨(R u26 Z471 26),Z5046,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1417 26),(R Z6274 u16 16),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2251 43),(R Z7181 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3455,(R Z7739 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z772,(R Z5217 u86 86),Z772,Z772⟩,⟨(R Z1646 u16 16),(R Z6715 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2513 113),(R Z7316 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩⟩,⟨⟨⟨Z161,Z4632,Z161,Z161⟩,⟨(R Z1036 u92 92),(R (R Z5507 u86 86) u124 124),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1969,Z6906,Z1969,Z1969⟩,⟨(R u87 Z2833 87),(R Z7447 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z353,(R Z4895 u124 124),Z353,Z353⟩,⟨(R u56 Z1220 56),Z6008,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2096 u120 120),(R Z6998 u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7619,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z5083 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1493 93),Z6342,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z7217 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3519,Z7791,Z3519,Z3519⟩⟩,⟨⟨(R Z825 u78 78),(R Z5300 u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1754,Z6758,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z7341 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z5379 u124 124),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1833,(R Z6796 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z7380 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4748 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1104,Z5761,Z1104,Z1104⟩,⟨Z1995,Z6934,Z1995,Z1995⟩,⟨(R u56 Z2859 56),Z7484,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z385,(R Z4956 u86 86),Z385,Z385⟩,⟨(R u26 Z1317 26),Z6086,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,(R Z7053 u16 16),Z2204,Z2204⟩,⟨Z3328,Z7663,Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z5156 u78 78),Z609,Z609⟩,⟨Z1572,Z6460,Z1572,Z1572⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7255 u92 92),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4346 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R Z5445 u86 86),Z992,Z992⟩,⟨Z1875,(R Z6842 u92 92),Z1875,Z1875⟩,⟨(R (R Z2679 u120 120) u124 124),Z7411,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z267,Z4798,Z267,Z267⟩,⟨(R u87 Z1178 87),Z5791,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2050,(R Z6961 u92 92),Z2050,Z2050⟩,⟨(R u43 Z3009 43),Z7557,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z402,Z5015,Z402,Z402⟩,⟨Z1365,(R Z6234 u16 16),Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z7141,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3394,Z7710,Z3394,Z3394⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5184 u78 78) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6564 u92 92),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R Z2485 u128 128),(R (R Z7297 u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1008,(R Z5480 u86 86),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R Z6885 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u62 62),Z7429,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z328,Z4869,Z328,Z328⟩,⟨(R u87 Z1194 87),(R Z5854 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2068 56),Z6978,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 Z3204 126),(R Z7593 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5058 u78 78) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1421,Z6298,Z1421,Z1421⟩,⟨(R u107 Z2272 107),(R Z7185 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3463,(R Z7763 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z776,(R Z5255 u124 124),Z776,Z776⟩,⟨(R Z1672 u92 92),(R Z6721 u92 92),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2517 113),(R Z7323 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3793⟩⟩,⟨⟨⟨Z166,(R Z4664 u124 124),Z166,Z166⟩,⟨(R Z1040 u92 92),Z5666,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1975,Z6913,Z1975,Z1975⟩,⟨(R u56 Z2843 56),Z7453,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z359,(R (R Z4906 u78 78) u86 86),Z359,Z359⟩,⟨(R u87 Z1233 87),(R Z6038 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2101 u120 120),Z7003,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u64 Z3270 64),Z7634,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z5092 u78 78) u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1498 93),Z6386,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z7227,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3534,Z7834,Z3534,Z3534⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5311 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R (R Z6769 u16 16) u92 92),Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z7351 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4178 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z959 u23 23),Z5385,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1847,Z6806,Z1847,Z1847⟩,⟨Z2628,(R Z7386 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R Z4758 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z5767,Z1108,Z1108⟩,⟨Z2018,Z6938,Z2018,Z2018⟩,⟨(R u113 Z2921 113),Z7503,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,(R Z4960 u86 86),Z389,Z389⟩,⟨(R u26 Z1321 26),Z6136,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2214 43),Z7078,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3353,Z7674,Z3353,Z3353⟩⟩,⟨⟨(R Z615 u92 92),(R Z5164 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1591,(R Z6496 u92 92),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7261,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4360 u86 86) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z5449 u86 86),Z996,Z996⟩,⟨Z1884,Z6849,Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z7415,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,(R (R Z4810 u86 86) u124 124),Z277,Z277⟩,⟨(R u87 Z1182 87),Z5806,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2054,Z6965,Z2054,Z2054⟩,⟨(R u107 Z3042 107),Z7570,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z414 1),Z5021,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),(R Z6244 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,Z7160,Z2242,Z2242⟩,⟨Z3433,Z7727,Z3433,Z3433⟩⟩,⟨⟨(R Z697 u16 16),Z5198,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u87 Z1616 87),Z6594,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2505 49),(R Z7301 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4578 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z5488 u86 86),Z1019,Z1019⟩,⟨Z1955,(R Z6891 u92 92),Z1955,Z1955⟩,⟨Z2787,(R Z7434 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z332 87),Z4876,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1198 87),Z5962,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2079,Z6983,Z2079,Z2079⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7599,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z5067 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1425 26),Z6306,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2297 45),Z7191,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3488,Z7777,Z3488,Z3488⟩⟩,⟨⟨Z811,Z5271,Z811,Z811⟩,⟨(R (R Z1676 u92 92) u128 128),Z6726,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z7328 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3813⟩⟩,⟨⟨⟨Z177,(R Z4684 u124 124),Z177,Z177⟩,⟨(R (R Z1064 u23 23) u29 29),Z5672,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1982,(R Z6919 u16 16),Z1982,Z1982⟩,⟨(R u56 Z2847 56),Z7457,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z366,(R Z4913 u78 78),Z366,Z366⟩,⟨Z1254,Z6044,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7007,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3274 64),Z7641,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z559,(R (R Z5097 u78 78) u86 86),Z559,Z559⟩,⟨(R u93 Z1509 93),(R Z6410 u92 92),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2329,Z7234,Z2329,Z2329⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5321 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R Z6775 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4040 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z894 26),Z5355,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),Z6782,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z7365 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z187,(R Z4726 u124 124),Z187,Z187⟩,⟨Z1097,(R Z5706 u124 124),Z1097,Z1097⟩,⟨Z1987,(R Z6925 u16 16),Z1987,Z1987⟩,⟨(R u56 Z2852 56),Z7469,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4934 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1310 26),Z6058,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2177,Z7023,Z2177,Z2177⟩,⟨Z3317,(R Z7650 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u16 16),(R Z5137 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u93 Z1518 93) u125 125),Z6430,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u45 Z2336 45),Z7244,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4216,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z969 87),Z5398,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1858,Z6820,Z1858,Z1858⟩,⟨Z2652,Z7398,Z2652,Z2652⟩⟩,⟨⟨Z244,Z4774,Z244,Z244⟩,⟨Z1113,Z5774,Z1113,Z1113⟩,⟨Z2038,Z6943,Z2038,Z2038⟩,⟨Z2960,(R Z7527 u92 92),Z2960,Z2960⟩⟩,⟨⟨Z394,Z4993,Z394,Z394⟩,⟨(R u26 Z1326 26),Z6186,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2228 107),Z7112,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3375,Z7682,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z657 109),(R Z5172 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1605,Z6528,Z1605,Z1605⟩,⟨Z2435,Z7284,Z2435,Z2435⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4502 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z5467 u86 86),Z1001,Z1001⟩,⟨Z1889,Z6857,Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z7421,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4860,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1187 87),(R Z5829 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),Z6971,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 Z3065 64),(R Z7578 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z459,(R Z5039 u124 124),Z459,Z459⟩,⟨(R u26 Z1414 26),(R Z6266 u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2247 43),(R Z7177 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3451,(R Z7736 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z749 u16 16),(R Z5210 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 Z1634 64),Z6674,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2510 113),(R Z7307 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760⟩⟩,⟨⟨⟨Z158,Z4588,Z158,Z158⟩,⟨Z1028,(R Z5498 u86 86),Z1028,Z1028⟩,⟨Z1965,Z6902,Z1965,Z1965⟩,⟨(R u87 Z2829 87),Z7441,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4886 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1217 56),Z5994,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2088,(R Z6994 u92 92),Z2088,Z2088⟩,⟨(R u64 Z3220 64),Z7608,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z512,(R Z5076 u78 78),Z512,Z512⟩,⟨Z1432,Z6316,Z1432,Z1432⟩,⟨(R u45 Z2310 45),Z7207,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3505,Z7787,Z3505,Z3505⟩⟩,⟨⟨Z822,(R Z5289 u124 124),Z822,Z822⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7336 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z5375,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u107 Z1819 107),Z6787,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z7377 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z192,Z4741,Z192,Z192⟩,⟨Z1101,Z5756,Z1101,Z1101⟩,⟨Z1991,(R Z6930 u16 16),Z1991,Z1991⟩,⟨(R u56 Z2856 56),Z7479,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z382,(R Z4949 u124 124),Z382,Z382⟩,⟨(R u26 Z1314 26),Z6068,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,Z7029,Z2201,Z2201⟩,⟨Z3322,Z7656,Z3322,Z3322⟩⟩,⟨⟨Z596,(R Z5151 u78 78),Z596,Z596⟩,⟨Z1533,(R Z6454 u92 92),Z1533,Z1533⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7251 u92 92),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4304 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5411,Z989,Z989⟩,⟨Z1863,Z6830,Z1863,Z1863⟩,⟨(R (R Z2676 u120 120) u124 124),Z7402,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z261,Z4793,Z261,Z261⟩,⟨(R u87 Z1175 87),Z5782,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2047,Z6954,Z2047,Z2047⟩,⟨(R (R Z2996 u90 90) u124 124),Z7535,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z398,Z5012,Z398,Z398⟩,⟨Z1360,Z6214,Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z7138,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,(R Z7693 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5178 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u87 Z1609 87) 93),(R Z6554 u92 92),(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R Z2482 u128 128),(R Z7294 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3707⟩⟩,⟨⟨⟨Z87,Z4558,Z87,Z87⟩,⟨Z1005,(R Z5473 u86 86),Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z6871,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z7426,Z2734,Z2734⟩⟩,⟨⟨Z309,(R Z4865 u124 124),Z309,Z309⟩,⟨(R u87 Z1191 87),(R Z5844 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,Z6975,Z2064,Z2064⟩,⟨(R u126 Z3201 126),(R Z7588 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,(R Z5048 u124 124),Z472,Z472⟩,⟨Z1418,(R Z6278 u16 16),Z1418,Z1418⟩,⟨(R u43 Z2252 43),(R Z7182 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3458,(R Z7750 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z773,(R (R Z5219 u86 86) u124 124),Z773,Z773⟩,⟨Z1653,Z6716,Z1653,Z1653⟩,⟨(R u113 Z2514 113),(R Z7320 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3765⟩⟩,⟨⟨⟨Z163,(R Z4640 u124 124),Z163,Z163⟩,⟨(R Z1037 u92 92),Z5663,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1970,(R Z6907 u92 92),Z1970,Z1970⟩,⟨(R Z2834 u120 120),(R Z7448 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z354,Z4897,Z354,Z354⟩,⟨(R u56 Z1221 56),Z6014,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2098 u120 120),(R Z6999 u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3262 u128 128),Z7623,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5085 u78 78) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1494 93),Z6344,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z7218,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3521,Z7818,Z3521,Z3521⟩⟩,⟨⟨(R Z826 u78 78),Z5302,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1755,(R Z6764 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4158 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5381,Z936,Z936⟩,⟨Z1837,Z6797,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7381 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4750,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,Z5762,Z1105,Z1105⟩,⟨Z1996,Z6935,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7491 u92 92),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z386,(R Z4957 u86 86),Z386,Z386⟩,⟨(R u26 Z1318 26),Z6094,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2206,(R Z7055 u16 16),Z2206,Z2206⟩,⟨Z3339,Z7667,Z3339,Z3339⟩⟩,⟨⟨(R Z612 u92 92),(R Z5157 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1578,Z6466,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7258,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4348 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R Z5446 u86 86),Z993,Z993⟩,⟨Z1880,(R Z6843 u92 92),Z1880,Z1880⟩,⟨(R (R Z2680 u120 120) u124 124),Z7412,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z269,(R Z4801 u86 86),Z269,Z269⟩,⟨(R u87 Z1179 87),(R Z5793 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2051,Z6962,Z2051,Z2051⟩,⟨(R u43 Z3018 43),Z7567,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z403,Z5016,Z403,Z403⟩,⟨Z1371,(R Z6236 u16 16),Z1371,Z1371⟩,⟨(R u107 Z2239 107),Z7142,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3395,Z7723,Z3395,Z3395⟩⟩,⟨⟨(R Z694 u16 16),(R Z5186 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6574,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R Z2486 u128 128),(R Z7298 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4568,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,(R Z5482 u86 86),Z1009,Z1009⟩,⟨(R u109 Z1931 109),Z6886,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2768 126),Z7430,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z329 87),Z4870,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1195 87),Z5856,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2069 56),Z6979,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7595 u92 92),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z489,(R Z5063 u78 78),Z489,Z489⟩,⟨Z1422,Z6300,Z1422,Z1422⟩,⟨(R u107 Z2273 107),(R Z7186 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3464,(R Z7764 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z808,Z5268,Z808,Z808⟩,⟨(R (R Z1673 u92 92) u128 128),Z6722,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7325 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3794⟩⟩,⟨⟨⟨Z167,Z4672,Z167,Z167⟩,⟨(R Z1041 u92 92),Z5667,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1976,Z6915,Z1976,Z1976⟩,⟨(R u56 Z2844 56),Z7454,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z360,(R Z4909 u78 78),Z360,Z360⟩,⟨(R u87 Z1235 87),Z6041,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7004,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3271 64),Z7638,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5093 u78 78) u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1500 93),Z6402,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2324 109),(R Z7228 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3546,Z7837,Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R Z6770 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4180 u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R Z5387 u124 124),Z960,Z960⟩,⟨Z1849,(R Z6808 u92 92),Z1849,Z1849⟩,⟨(R u56 Z2645 56),(R Z7388 u16 16),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4759 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1109,Z5768,Z1109,Z1109⟩,⟨Z2020,Z6939,Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7507,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z390,(R Z4961 u86 86),Z390,Z390⟩,⟨(R u26 Z1322 26),(R Z6170 u16 16),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2223 43),Z7086,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3357,Z7675,Z3357,Z3357⟩⟩,⟨⟨(R Z616 u92 92),(R Z5165 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z6506,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7262,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4474,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z5451 u86 86) u124 124),Z997,Z997⟩,⟨Z1885,Z6850,Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7417,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z286,(R Z4812 u86 86),Z286,Z286⟩,⟨(R u87 Z1183 87),(R Z5815 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u56 Z2055 56),Z6966,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3044 107),Z7571,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z437 65),Z5023,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1409 u92 92),(R Z6246 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),Z7164,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3434,Z7728,Z3434,Z3434⟩⟩,⟨⟨Z724,Z5199,Z724,Z724⟩,⟨Z1617,Z6630,Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R Z7302 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4580 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,(R (R Z5491 u86 86) u124 124),Z1021,Z1021⟩,⟨Z1956,Z6892,Z1956,Z1956⟩,⟨(R u56 Z2795 56),Z7435,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4878,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),(R Z5966 u16 16),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2080,Z6988,Z2080,Z2080⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7600,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5068 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),Z6308,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2299 45),(R Z7192 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3498,Z7779,Z3498,Z3498⟩⟩,⟨⟨Z812,Z5272,Z812,Z812⟩,⟨(R (R Z1677 u92 92) u128 128),Z6728,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2522,(R Z7330 u16 16),Z2522,Z2522⟩,Z3817⟩⟩,⟨⟨⟨Z178,Z4692,Z178,Z178⟩,⟨(R Z1065 u23 23),(R Z5690 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1983,(R Z6920 u16 16),Z1983,Z1983⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7458,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z369,(R Z4915 u78 78),Z369,Z369⟩,⟨(R u93 Z1293 93),Z6050,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7012,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7643 u92 92),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z565,(R (R (R Z5099 u78 78) u86 86) u124 124),Z565,Z565⟩,⟨(R (R u93 Z1514 93) u125 125),Z6414,(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u45 Z2330 45),Z7235,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5322 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R Z6776 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z896,(R Z5360 u124 124),Z896,Z896⟩,⟨(R u43 Z1792 43),(R Z6783 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z7366 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z188,(R Z4728 u124 124),Z188,Z188⟩,⟨Z1098,Z5753,Z1098,Z1098⟩,⟨Z1988,(R Z6927 u16 16),Z1988,Z1988⟩,⟨(R u56 Z2853 56),Z7474,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4937 u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1311 26),(R Z6062 u92 92),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2178,Z7024,Z2178,Z2178⟩,⟨Z3318,Z7653,Z3318,Z3318⟩⟩,⟨⟨Z589,(R Z5148 u78 78),Z589,Z589⟩,⟨Z1519,Z6434,Z1519,Z1519⟩,⟨(R u45 Z2338 45),Z7246,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4242 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5400 u124 124),Z971,Z971⟩,⟨Z1859,Z6822,Z1859,Z1859⟩,⟨Z2664,Z7399,Z2664,Z2664⟩⟩,⟨⟨Z247,(R Z4781 u124 124),Z247,Z247⟩,⟨Z1114,(R Z5776 u124 124),Z1114,Z1114⟩,⟨Z2043,Z6944,Z2043,Z2043⟩,⟨(R u26 Z2962 26),Z7532,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z395,Z4994,Z395,Z395⟩,⟨(R u26 Z1327 26),(R Z6194 u92 92),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2229 107),Z7119,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3380,Z7683,Z3380,Z3380⟩⟩,⟨⟨(R u109 Z659 109),(R Z5173 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1606 87),(R Z6534 u92 92),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2457 u16 16),Z7287,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4504 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5468 u86 86),Z1002,Z1002⟩,⟨Z1890,Z6863,Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z7423,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4861,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1188 87),(R Z5836 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u56 Z2061 56),(R Z6972 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3067,Z7579,Z3067,Z3067⟩⟩,⟨⟨Z466,Z5042,Z466,Z466⟩,⟨(R u26 Z1415 26),(R Z6270 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2249 43),(R (R Z7178 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3452,(R Z7737 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z750,(R Z5212 u86 86),Z750,Z750⟩,⟨(R u64 Z1638 64),Z6694,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2511 113),(R Z7311 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761⟩⟩,⟨⟨⟨Z159,Z4590,Z159,Z159⟩,⟨Z1031,(R (R Z5500 u86 86) u124 124),Z1031,Z1031⟩,⟨Z1966,Z6904,Z1966,Z1966⟩,⟨Z2830,Z7442,Z2830,Z2830⟩⟩,⟨⟨(R u87 Z346 87),(R Z4891 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,Z5996,Z1218,Z1218⟩,⟨Z2090,(R Z6996 u92 92),Z2090,Z2090⟩,⟨(R (R Z3258 u125 125) u128 128),Z7612,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z5078 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1433,Z6336,Z1433,Z1433⟩,⟨(R u45 Z2312 45),Z7215,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3506,Z7788,Z3506,Z3506⟩⟩,⟨⟨Z823,(R Z5295 u124 124),Z823,Z823⟩,⟨Z1731,Z6745,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z7338 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z5376,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u107 Z1827 107),Z6788,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z7378 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z193,Z4743,Z193,Z193⟩,⟨Z1102,(R Z5758 u124 124),Z1102,Z1102⟩,⟨Z1993,Z6932,Z1993,Z1993⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7481,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z383,Z4951,Z383,Z383⟩,⟨(R u26 Z1315 26),Z6074,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,Z7031,Z2202,Z2202⟩,⟨Z3325,Z7657,Z3325,Z3325⟩⟩,⟨⟨Z602,(R Z5152 u78 78),Z602,Z602⟩,⟨(R u26 Z1536 26),(R Z6456 u92 92),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2360 109),(R Z7252 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4330 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z5416 u124 124),Z990,Z990⟩,⟨Z1869,Z6833,Z1869,Z1869⟩,⟨(R Z2677 u120 120),Z7405,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z262,Z4794,Z262,Z262⟩,⟨(R u87 Z1176 87),(R Z5787 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2048,Z6959,Z2048,Z2048⟩,⟨Z2999,Z7536,Z2999,Z2999⟩⟩,⟨⟨Z399,Z5013,Z399,Z399⟩,⟨Z1361,Z6218,Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z7139,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3392,(R Z7695 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z688,(R (R Z5180 u78 78) u124 124),Z688,Z688⟩,⟨(R u93 Z1610 93),(R Z6556 u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2483,(R Z7295 u16 16),Z2483,Z2483⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4560,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R Z5475 u86 86),Z1006,Z1006⟩,⟨(R u109 Z1924 109),Z6872,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2737 56),Z7427,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z321 u23 23),Z4867,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1192 87),Z5846,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2065 56),Z6976,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z3202 126),(R Z7590 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u26 Z475 26),Z5050,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1419,(R Z6282 u16 16),Z1419,Z1419⟩,⟨(R u107 Z2269 107),(R Z7183 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3460,(R Z7759 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z774,(R Z5221 u86 86),Z774,Z774⟩,⟨Z1659,Z6718,Z1659,Z1659⟩,⟨(R u113 Z2515 113),(R Z7321 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3767⟩⟩,⟨⟨⟨Z164,Z4648,Z164,Z164⟩,⟨Z1038,Z5664,Z1038,Z1038⟩,⟨Z1972,Z6908,Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R Z7449 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z356,(R Z4902 u124 124),Z356,Z356⟩,⟨(R Z1222 u23 23),Z6018,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2099 u120 120),Z7001,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z3263 u125 125),Z7628,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u107 Z545 107),(R Z5087 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z7223,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3524,Z7819,Z3524,Z3524⟩⟩,⟨⟨(R Z827 u78 78),(R Z5304 u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1756,(R Z6766 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7348 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4170 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z957 u23 23),Z5382,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1840,Z6800,Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R Z7383 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4752 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,Z5763,Z1106,Z1106⟩,⟨Z2006,(R Z6936 u92 92),Z2006,Z2006⟩,⟨(R u56 Z2863 56),Z7492,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z387,(R Z4958 u86 86),Z387,Z387⟩,⟨(R u26 Z1319 26),Z6118,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2211 43),Z7071,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3351,Z7668,Z3351,Z3351⟩⟩,⟨⟨Z613,(R Z5159 u78 78),Z613,Z613⟩,⟨Z1579,Z6486,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7259,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4352 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,(R Z5447 u86 86),Z994,Z994⟩,⟨Z1882,(R Z6844 u92 92),Z1882,Z1882⟩,⟨Z2681,(R Z7413 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z270,(R Z4803 u86 86),Z270,Z270⟩,⟨(R u87 Z1180 87),Z5797,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2052 56),Z6963,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 Z3037 107),(R Z7568 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z405,(R Z5018 u124 124),Z405,Z405⟩,⟨Z1401,(R Z6238 u16 16),Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z7146,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3399,Z7724,Z3399,Z3399⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5191 u78 78) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1614 93),Z6580,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2490 49),(R Z7299 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R (R Z5485 u86 86) u124 124),Z1016,Z1016⟩,⟨Z1939,Z6888,Z1939,Z1939⟩,⟨(R u126 Z2777 126),Z7431,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z330,Z4871,Z330,Z330⟩,⟨(R u87 Z1196 87),(R Z5861 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2076,Z6980,Z2076,Z2076⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7597,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z500,(R Z5064 u78 78),Z500,Z500⟩,⟨Z1423,Z6302,Z1423,Z1423⟩,⟨(R u107 Z2275 107),Z7189,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3465,Z7772,Z3465,Z3465⟩⟩,⟨⟨Z809,Z5269,Z809,Z809⟩,⟨(R (R Z1674 u92 92) u128 128),Z6724,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7326 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3799⟩⟩,⟨⟨⟨Z172,Z4676,Z172,Z172⟩,⟨Z1042,(R Z5669 u124 124),Z1042,Z1042⟩,⟨Z1979,(R Z6917 u16 16),Z1979,Z1979⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7455,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z363,(R Z4911 u78 78),Z363,Z363⟩,⟨Z1244,Z6042,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7005,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7639,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z5094 u78 78) u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1504 93),Z6404,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2326 109),Z7229,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3564,Z7843,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R Z6773 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4186 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z962 u23 23),Z5392,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1850,Z6809,Z1850,Z1850⟩,⟨(R u56 Z2646 56),(R Z7389 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4760 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1110,Z5769,Z1110,Z1110⟩,⟨Z2021,Z6940,Z2021,Z2021⟩,⟨(R Z2942 u125 125),Z7520,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z391,(R (R Z4963 u86 86) u124 124),Z391,Z391⟩,⟨(R u26 Z1323 26),Z6174,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2225 43),(R Z7097 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3359,Z7678,Z3359,Z3359⟩⟩,⟨⟨(R Z617 u92 92),(R Z5166 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1601 93),Z6514,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7263,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4476,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z5464 u86 86),Z998,Z998⟩,⟨Z1886,Z6851,Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7418,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4839,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1184 87),Z5818,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2056,Z6967,Z2056,Z2056⟩,⟨(R u107 Z3045 107),Z7573,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5026 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),(R Z6250 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z7173 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3436,Z7730,Z3436,Z3436⟩⟩,⟨⟨(R Z746 u16 16),Z5202,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1618 87),Z6638,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2507 113),(R Z7303 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,(R Z5493 u86 86),Z1022,Z1022⟩,⟨Z1959,Z6895,Z1959,Z1959⟩,⟨(R Z2813 u23 23),Z7436,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z335,(R Z4880 u124 124),Z335,Z335⟩,⟨(R u87 Z1200 87),Z5978,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2082,Z6990,Z2082,Z2082⟩,⟨Z3211,Z7601,Z3211,Z3211⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5070 u78 78) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1427 26),(R Z6310 u92 92),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2301 45),Z7193,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨Z813,(R Z5274 u124 124),Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6732 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7332 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3823⟩⟩,⟨⟨⟨Z184,(R Z4698 u124 124),Z184,Z184⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5695 u124 124),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1984,(R Z6921 u16 16),Z1984,Z1984⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7459,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z372,(R (R Z4918 u78 78) u124 124),Z372,Z372⟩,⟨(R Z1304 u90 90),Z6052,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,Z7016,Z2155,Z2155⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z7647 u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z579,(R (R Z5101 u78 78) u86 86),Z579,Z579⟩,⟨(R (R u93 Z1515 93) u125 125),Z6416,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u45 Z2331 45),Z7236,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5324 u86 86) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z6779,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25300 ok25300)
