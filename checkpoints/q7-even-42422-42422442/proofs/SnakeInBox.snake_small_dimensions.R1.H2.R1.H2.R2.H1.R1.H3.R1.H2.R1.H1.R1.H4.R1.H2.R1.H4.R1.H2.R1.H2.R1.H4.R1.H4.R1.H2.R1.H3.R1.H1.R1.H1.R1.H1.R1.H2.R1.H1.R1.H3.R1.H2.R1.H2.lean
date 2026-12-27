import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 9002803831672416895012) (lf 57349)) (node (lf 11342766245) (lf 1117009268907638868) (lf 11342766245) (lf 11342766245)) (node (lf 12101532535098123534344) (lf 131952938975276) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150666052579047833768) (lf 9372081013107238862932) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 110512261177481) (lf 3228003) (lf 130857453863016) (lf 110512261177481)) (node (lf 8707709976289488486564) (lf 7600878292670588829712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 131953878499386) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138928) (lf 7231754255613330292744) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88520417992845) (lf 837756396002107422) (lf 88520417992845) (lf 88520417992845)) (node (lf 16577388723) (lf 105563719991326) (lf 16577388723) (lf 16577388723)) (node (lf 679963) (lf 8265042165009354391606) (lf 679963) (lf 679963)) (node (lf 13872496543863466164312) (lf 8707655913298387664908) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 156136825372684) (lf 16643981379) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115691372703) (lf 9371954882630858309662) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925315) (lf 9150485886046581620800) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 15838904428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3522881) (lf 129753513033766) (lf 1335443)) (node (lf 15637815465) (lf 6198817656675055681552) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 8264979109117012951084) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1004393985764278284) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 11215908654132547092496) (lf 8265006115321614434320) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 778329) (lf 138551887888456) (lf 778329) (lf 778329)) (node (lf 16846315699) (lf 10738532360) (lf 16846315699) (lf 16846315699))) (node (node (lf 11879587985) (lf 1134993975837745182) (lf 11879587985) (lf 11879587985)) (node (lf 16644571304) (lf 8264961087021922041886) (lf 16644571304) (lf 16644571304)) (node (lf 2056395) (lf 9371954895824997842998) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 1071944681774759950) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 1008906383028650038) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028272) (lf 136350717116456) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 8855392024062220468288) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 792727003643379754) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 855787295105073200) (lf 11074183301)) (node (lf 1417261) (lf 8264898028930557345808) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 9150512896649229615148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 116009483894820) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446778294416) (lf 9298167898639304491024) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777815) (lf 136353669906516) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 846754804666581004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 188435) (lf 837764099630121004) (lf 188435) (lf 188435)) (node (lf 138001528610987) (lf 7600923336363444011038) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980386013) (lf 9150485882748046737466) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756252) (lf 134151157219444) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1368227) (lf 1080971125435793466) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 864783492532666408) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1144024264971223112) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 1062947379332612146) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 1044939579771912254) (lf 13356032135)) (node (lf 95119232770189) (lf 100065222246416) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174932113) (lf 102266795671606) (lf 16174932113) (lf 16174932113)) (node (lf 140203907735759) (lf 116011094638640) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7600770206283894702214) (lf 819734301515366416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 9150341752166807830558) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967257) (lf 7600896327959819272246) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 1062937482385784844) (lf 8523800631) (lf 8523800631))) (node (node (lf 18791202824) (lf 12482797626) (lf 18791202824) (lf 18791202824)) (node (lf 1564735) (lf 1008893184392658974) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 9150539925943575281722) (lf 15101304993) (lf 15101304993)) (node (lf 1139544861982818492) (lf 1062946279015678000) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1035927981128999074) (lf 109964249628744) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302198343) (lf 8855446054063609479208) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803303) (lf 1144046255204073548) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 16375873652) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 855787294299766820) (lf 1106053)) (node (lf 97318121824393) (lf 1117015860944044067) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638012103) (lf 6863008545114027376684) (lf 15638012103) (lf 15638012103)) (node (lf 7315742763) (lf 9298276029010826690656) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812293645844612) (lf 3211625) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488437388) (lf 9371765723749927010320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262711230546) (lf 109964048269376) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175194345) (lf 846754804398145544) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 878307491057238046) (lf 9731956873) (lf 9731956873)) (node (lf 12282290327) (lf 116558836432926) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608356753915930) (lf 1008906378532192310) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130805) (lf 1062952875548573708) (lf 16712130805) (lf 16712130805))) (node (node (lf 10551960965571011592206) (lf 16913031292) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 9298275992726942973982) (lf 140200551866551) (lf 140200551866551)) (node (lf 8929278100447367282850) (lf 954868679756578880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 765702107344224292) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 8707655929791062081578) (lf 2483101701)) (node (lf 10994520700901422022666) (lf 6862900443329807499280) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 42336231399437) (lf 9371783753541599313964) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1004410478438940684) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333628944) (lf 9371810759746200797200) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 680007) (lf 16107044940) (lf 680007) (lf 680007)) (node (lf 68727329415253) (lf 90169080578056) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094675) (lf 1144021518340046878) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 7084387480700872769566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 864793388137316410) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 107761669537806) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954577) (lf 1135007172595253302) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421873) (lf 8264961092519480180776) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 8855446067257749012544) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 1062942981286101034) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 8707718983484380266544) (lf 1006706695)) (node (lf 24741897609229) (lf 9371702673355143708688) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165199) (lf 9150539918246993887276) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399415980) (lf 14161510560) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 94567664820362) (lf 3359103) (lf 94567664820362) (lf 94567664820362)) (node (lf 1080969475564830864) (lf 9298275985030361579536) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1827015) (lf 136354475212896) (lf 1827015) (lf 1827015)) (node (lf 9298276040563618513108) (lf 801722106928054284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691241495) (lf 954870334929666092) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 9150449838557864919070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 1008908577555447866) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 103365100077092) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3020234789) (lf 105558217064483) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9298113886230101524552) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 130854501482606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751537159) (lf 3490139) (lf 15570796648) (lf 2751537159)) (node (lf 130303739125901) (lf 9664299024) (lf 130303739125901) (lf 130303739125901)) (node (lf 16175079569) (lf 116560447045686) (lf 16175079569) (lf 16175079569)) (node (lf 1144046262788374758) (lf 14966718512) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394254614662) (lf 900827137522073616) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 20670480420) (lf 6715389548831227346974) (lf 20670480420) (lf 20670480420)) (node (lf 991321) (lf 9297996782744185028662) (lf 991321) (lf 991321)) (node (lf 16712130791) (lf 846766899294666764) (lf 16712130791) (lf 16712130791))) (node (node (lf 221195) (lf 13423370312) (lf 221195) (lf 221195)) (node (lf 35738356211743) (lf 1144001175227039774) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 9150593969139103825978) (lf 876645) (lf 876645)) (node (lf 14093884496544365527102) (lf 855781795667886130) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1384489) (lf 1117002671837872200) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9150666016837537234984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 9298113889528636407886) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195179) (lf 6494019616045590200356) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3211583) (lf 9003074047650059616292) (lf 1597573)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495625) (lf 8264961094718503436332) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 9372063014101892137072) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672361) (lf 8264979093723850162192) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206549) (lf 123158187999296) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177905) (lf 103364026236936) (lf 16175177905) (lf 16175177905))) (node (node (lf 88520417976457) (lf 954849988058832926) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711688375) (lf 138549069316126) (lf 16711688375) (lf 16711688375)) (node (lf 2056413) (lf 9150512902146787754038) (lf 2056413) (lf 2056413)) (node (lf 16712016089) (lf 127552744914956) (lf 16712016089) (lf 16712016089))) (node (node (lf 86441664369572064459407374) (lf 864791188308672547) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1144019871287689398) (lf 100066832859176) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7047258149) (lf 1135012667535753280) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 882795697656070180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 8707664936990316838954) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 9150296708473952649232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249052438445024641036) (lf 9150485875051465343020) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 9395920908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957189) (lf 3473785) (lf 1140957189) (lf 1140957189)) (node (lf 132503030833321) (lf 9371846788543219826704) (lf 132503030833321) (lf 132503030833321)) (node (lf 974919) (lf 116562057658446) (lf 974919) (lf 974919)) (node (lf 8389599349) (lf 846773496096096264) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 1080956280485314600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 7822257243650597011486) (lf 105016045559963) (lf 105016045559963)) (node (lf 794717) (lf 8855301948771138011194) (lf 794717) (lf 794717)) (node (lf 17114816699) (lf 93469226991658) (lf 17114816699) (lf 17114816699))) (node (node (lf 123156108132496) (lf 900827140340645946) (lf 123156108132496) (lf 123156108132496)) (node (lf 12953559217) (lf 7600896320263237877800) (lf 12953559217) (lf 12953559217)) (node (lf 9003074085041038983332) (lf 9150666030031676768320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 103365905481776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9003074054247129382960) (lf 9597689991)) (node (lf 59926672416805) (lf 7379472327789397770256) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717199) (lf 9298167914032467279916) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 122608164306980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43431850270731) (lf 3473791) (lf 43431850270731) (lf 43431850270731)) (node (lf 3691405331) (lf 6715371534432717832222) (lf 3691405331) (lf 3691405331)) (node (lf 2023575) (lf 138554572243056) (lf 2023575) (lf 2023575)) (node (lf 1135041812513980628) (lf 9933258764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282224791) (lf 1144008874291871788) (lf 12282224791) (lf 12282224791)) (node (lf 106115557187757) (lf 7600959365160463040542) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827023) (lf 1144016568389828666) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 1044926382948024358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 774711505958748292) (lf 927847087293972544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 9298059825442386935848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 9298276015816687157320) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1098982773421408318) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 127556100358206) (lf 2751602697)) (node (lf 103915728511117) (lf 131951059927056) (lf 103915728511117) (lf 103915728511117)) (node (lf 131956429406352) (lf 138550679928886) (lf 131956429406352) (lf 131956429406352)) (node (lf 1144045712696983758) (lf 1540191) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854089) (lf 1116999919636250640) (lf 26939175854089) (lf 26939175854089)) (node (lf 65425170161715) (lf 7600833264370896437278) (lf 65425170161715) (lf 65425170161715)) (node (lf 15101272265) (lf 7600923349557583544374) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 91268860657676) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 14228676692) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705591) (lf 9371873817837565493278) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 9372026955618059157562) (lf 1925349) (lf 1925349)) (node (lf 140204578889919) (lf 127555966500968) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26940786663433) (lf 116561319460940) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 100067101294636) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 8855446078252865290324) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 8707628904894762926116) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 846774597621006374) (lf 1597575)) (node (lf 11342749833) (lf 1144046259834699888) (lf 11342749833) (lf 11342749833)) (node (lf 14564270217) (lf 7379535393577343860780) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 855758701561626632) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 9371783738148436525072) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406036) (lf 139650862661696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 738678308946083848) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715085) (lf 1080950779503992862) (lf 10805715085) (lf 10805715085)) (node (lf 136352328237224) (lf 7379517371482252951582) (lf 136352328237224) (lf 136352328237224)) (node (lf 1826971) (lf 9298113876334496874550) (lf 1826971) (lf 1826971)) (node (lf 8389615731) (lf 9933275150) (lf 8389615731) (lf 8389615731))) (node (node (lf 105014032031895) (lf 900827140072210486) (lf 105014032031895) (lf 105014032031895)) (node (lf 1581121) (lf 113260972589096) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9150512907644345892928) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 792724804620124198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 9003074050948594499626) (lf 13221568645)) (node (lf 1053944578930204834) (lf 6862945479326081286160) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322920488879339946054) (lf 1080958476085723180) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127639725) (lf 14161281172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167489029) (lf 3219847) (lf 5167489029) (lf 5167489029)) (node (lf 106114751733905) (lf 1143993478645645328) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777875) (lf 138552290541646) (lf 1777875) (lf 1777875)) (node (lf 7852564565) (lf 12617580552) (lf 7852564565) (lf 7852564565))) (node (node (lf 116558232961156) (lf 11544059948) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 9297996769550045495326) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 900822185156345914) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 107762878152772) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1008908582051905594) (lf 319523) (lf 319523)) (node (lf 869299194305052832) (lf 9150422822457658785832) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449927719) (lf 9372062987713613070400) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 1098975076840013872) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 1044938479589195826) (lf 10134610055)) (node (lf 103915728511147) (lf 8855211853688846254096) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174932169) (lf 9372026947921477763116) (lf 16174932169) (lf 16174932169)) (node (lf 13503521126143666995278) (lf 14966636582) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 87420906365067) (lf 136352529055779) (lf 87420906365067) (lf 87420906365067)) (node (lf 837769598262853778) (lf 7600815249972386922526) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385289) (lf 139654889193596) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 792721504743063564) (lf 8121147447) (lf 8121147447))) (node (node (lf 153937533648904) (lf 12214362166) (lf 153937533648904) (lf 153937533648904)) (node (lf 105565801365676) (lf 9298059819944828796958) (lf 105565801365676) (lf 105565801365676)) (node (lf 1585320401457348696) (lf 9150512904345811009594) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703804) (lf 1062942980480794666) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026915284114751620) (lf 1135012670153392192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 1144006672785178664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 1008922871206674508) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 15570567272) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 8781713136357328388164) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 6863008529720864587792) (lf 130304812884133) (lf 130304812884133)) (node (lf 679955) (lf 12482871354) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 15839518828) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225005488064806924) (lf 1144021517400522768) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11437512784544503480342) (lf 9297933719155262193694) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761931) (lf 9371810780636921724982) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 8707628891700623392780) (lf 2039929) (lf 2039929))) (node (node (lf 837756402512576650) (lf 16107044931) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732696719070832541726) (lf 9371900839435329765406) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1925351) (lf 900825483691229248) (lf 1925351) (lf 1925351)) (node (lf 1148555359906676926) (lf 1062957274131955780) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57727649128485) (lf 138551552344140) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 11543347244) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 9150666041026793046100) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424565) (lf 846773497975144484) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 96768029491236) (lf 90117)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098123517960) (lf 136350985551916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150666052578913616040) (lf 9150666047623862812768) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 756683911430455428) (lf 3309923) (lf 130857722298476) (lf 756683911430455428)) (node (lf 8707655931444491223180) (lf 8264961079325340647440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 136351925076026) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 8559919828922833928200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97316511015053) (lf 837759151492251678) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292327) (lf 109961766567966) (lf 12819292327) (lf 12819292327)) (node (lf 1007691) (lf 9150485880549023481910) (lf 1007691) (lf 1007691)) (node (lf 1693419988264484952) (lf 96766418878476) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 156136825372684) (lf 16644595832) (lf 156136825372684) (lf 156136825372684)) (node (lf 140200686117047) (lf 9150666011339979096094) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925283) (lf 9298059838636526469184) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 15973122158) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3547567) (lf 6567833617236861780010) (lf 1597587)) (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 8855274919476792344620) (lf 15772278987) (lf 15772278987)) (node (lf 62129722712141) (lf 122608164110348) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 8855301925681393827856) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729159) (lf 139651399532616) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6493974569610265067656) (lf 1134996726899245086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 9150404802561591132190) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 9298276005921082507318) (lf 1663131) (lf 1663131)) (node (lf 8255332411) (lf 10738581518) (lf 8255332411) (lf 8255332411))) (node (node (lf 8191210140627843072142) (lf 1008913531129298998) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223028272) (lf 138549740404776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 9150539929242110165056) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 103365502828586) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1062952877964492848) (lf 13221666949)) (node (lf 26941055131685) (lf 8855193839290336739344) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 9298086849239174463532) (lf 16040714443) (lf 16040714443)) (node (lf 1135039063399416036) (lf 122606553661476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 774698310208405636) (lf 3473789) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564863656) (lf 9371954874934276915216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728711) (lf 138552693194836) (lf 1728711) (lf 1728711)) (node (lf 139104933028053) (lf 78074720927756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 253975) (lf 878304193461829676) (lf 253975) (lf 253975)) (node (lf 138001260109995) (lf 7822284265248361283614) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 9298059835337991585850) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065690716) (lf 1310868) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8265069196502723313736) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 11946688562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 12752224318) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 102264245534736) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079625) (lf 105565330604086) (lf 16175079625) (lf 16175079625)) (node (lf 140203773485263) (lf 122608164405296) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927820697673220230) (lf 878301992559493136) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852154917) (lf 9297915704756752678942) (lf 7852154917) (lf 7852154917)) (node (lf 794713) (lf 7822257256844736544822) (lf 794713) (lf 794713)) (node (lf 7986798647) (lf 10738565132) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1080950779504328734) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272225) (lf 9298113878533520130106) (lf 15101272225) (lf 15101272225)) (node (lf 2089087) (lf 1071953478270435376) (lf 2089087) (lf 2089087))) (node (node (lf 1035920284480454790) (lf 954873085252239432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6912811079) (lf 9150593959243499175976) (lf 6912811079) (lf 6912811079)) (node (lf 132506789404841) (lf 1135043453861691468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 6494001601647080685604) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1062952877159186468) (lf 1138821)) (node (lf 128104984289447) (lf 1117015860944044099) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512009) (lf 7379517379178834346028) (lf 13490512009) (lf 13490512009)) (node (lf 8255299691) (lf 9372063005305799114848) (lf 8255299691) (lf 8255299691))) (node (node (lf 900812294115631238) (lf 3228009) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1450033) (lf 7084387473004291375120) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 12885524544) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194289) (lf 738671711876317192) (lf 16175194289) (lf 16175194289))) (node (node (lf 97317584773263) (lf 900827138461597726) (lf 97317584773263) (lf 97317584773263)) (node (lf 16577388711) (lf 123155906297886) (lf 16577388711) (lf 16577388711)) (node (lf 1827037) (lf 1135007169977614390) (lf 1827037) (lf 1827037)) (node (lf 16712130793) (lf 12617613324) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960982613777399830) (lf 17047249022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 9372062969021915398174) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 1008911876090331200) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 792723705108496420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 9002803834970951778346) (lf 4630585349)) (node (lf 10994736881380184383522) (lf 7084261372214724771856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928551710733) (lf 7600959372857044434988) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 1044951121422778380) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91882494649641645356941328) (lf 900799095412162576) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 974931) (lf 16643981388) (lf 974931) (lf 974931)) (node (lf 8389566579) (lf 6494001586253917896712) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 7379535385880762466334) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 7600923351756606799930) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 129751902421006) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454623) (lf 1135014320695902262) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 7084387486198430908456) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 9150593972437638709312) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1098971778305130538) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 8781505959779352690736) (lf 2617319431)) (node (lf 59926403964965) (lf 94567664025616) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714383) (lf 9371900847131911159852) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930598572) (lf 104464342736958) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94567463469188) (lf 3383707) (lf 94567463469188) (lf 94567463469188)) (node (lf 8855301943827363070096) (lf 9372062961325334003728) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023647) (lf 138553498501216) (lf 2023647) (lf 2023647)) (node (lf 1135043461982863588) (lf 103364026269708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10671546515) (lf 1008900885470511148) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 9298023791147809767454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1040479) (lf 1080966172667117626) (lf 1040479) (lf 1040479)) (node (lf 139105067245757) (lf 1062939681945911332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88255274378863047984037892) (lf 105564055633984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 9298023796645367906344) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9371900862525073948744) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 134153036365940) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899020807) (lf 3539291) (lf 15839232108) (lf 4899020807)) (node (lf 103915728511141) (lf 113259361976336) (lf 103915728511141) (lf 103915728511141)) (node (lf 131956429406408) (lf 123157516910646) (lf 131956429406408) (lf 131956429406408)) (node (lf 1080995317913796814) (lf 127557510332520) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187857) (lf 107212048007184) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 6862963501421172195358) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 9371783759039157452854) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 7010501415318493364236) (lf 16712130743) (lf 16712130743))) (node (node (lf 483355) (lf 1597516) (lf 483355) (lf 483355)) (node (lf 69823350956087) (lf 7822347315643144585246) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 9298167921729048674362) (lf 876647) (lf 876647)) (node (lf 14093884494345342271550) (lf 1098976175546335282) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 9298239969427482083368) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388457) (lf 9371900865823608832078) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244331) (lf 6567806592340562624548) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3244351) (lf 129753378816036) (lf 1138823)) (node (lf 11879653541) (lf 1117024662070427760) (lf 11879653541) (lf 11879653541)) (node (lf 128107668906181) (lf 9150404810258172526636) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 9372081028500401651824) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3195245) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 8855274904083629555728) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 131954281152576) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175145137) (lf 882786899952435208) (lf 16175145137) (lf 16175145137))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711606441) (lf 139648580960286) (lf 16711606441) (lf 16711606441)) (node (lf 1810587) (lf 9298086854736732602422) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 129751768203276) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282395) (lf 864791194952532022) (lf 105014166282395) (lf 105014166282395)) (node (lf 9371810785588751548574) (lf 102265856147496) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852630117) (lf 1144019866924712000) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1062939682751217700) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 1062952877561839658) (lf 9463472261)) (node (lf 102815948431499) (lf 9297870661063897497616) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285601153036) (lf 9298059827641410191404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824881924623630630956) (lf 14161117196) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3020038157) (lf 3506553) (lf 3020038157) (lf 3020038157)) (node (lf 106114751766673) (lf 927820693310636048) (lf 106114751766673) (lf 106114751766673)) (node (lf 581655) (lf 123159127523406) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 8560081958509419560968) (lf 8121131093) (lf 8121131093))) (node (node (lf 10000416900) (lf 1080956277062393896) (lf 10000416900) (lf 10000416900)) (node (lf 103916399648939) (lf 8264979101420431556638) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820749) (lf 9150449853951027707962) (lf 6241820749) (lf 6241820749)) (node (lf 16846315707) (lf 97867273502770) (lf 16846315707) (lf 16846315707))) (node (node (lf 123158188531870) (lf 107214866579514) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953559201) (lf 7822257249148155150376) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 9298239982621621616704) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 882802294725836848) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 129754184122416) (lf 10134560903)) (node (lf 59926672416781) (lf 774698305845559312) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532684431) (lf 9371954890327439704108) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 950363985986175012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619585683) (lf 6862945487022662680606) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002143725928598) (lf 139654083887216) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982748884) (lf 738678309214519308) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12282159239) (lf 1144021519279570988) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472891) (lf 7822320294045380313118) (lf 139101174472891) (lf 139101174472891)) (node (lf 2089183) (lf 7822347331036307374138) (lf 2089183) (lf 2089183)) (node (lf 139104664395965) (lf 1062940781457539110) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1026915284316102818) (lf 954870336271843392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377215173) (lf 9371846801737359360040) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 9372081006510169096264) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 12751994942) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899086345) (lf 3440993) (lf 129755123646526) (lf 4899086345)) (node (lf 130304812916909) (lf 136349106503696) (lf 130304812916909) (lf 130304812916909)) (node (lf 131956429357200) (lf 139650191573046) (lf 131956429357200) (lf 131956429357200)) (node (lf 1974385) (lf 1827004) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 1135014318145765392) (lf 26939175837705) (lf 26939175837705)) (node (lf 30239992635415) (lf 8264916051025648255006) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 7822284278442500816950) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 6494019602851450667020) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 15033720928) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 8265096195010743402526) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 9298276008120105762874) (lf 1990885) (lf 1990885)) (node (lf 140204578824383) (lf 134153036267636) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128487) (lf 123158389325900) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503777927) (lf 102266124582956) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803241) (lf 9150593983432754987092) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 9002776810074652622884) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 97867675353126) (lf 1204363)) (node (lf 15637749925) (lf 1135043458626453624) (lf 15637749925) (lf 15637749925)) (node (lf 15638012041) (lf 837764093791649836) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 14966390792) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3342703) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 7379562399781945344016) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 13422395464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846332147) (lf 765699906710355976) (lf 16846332147) (lf 16846332147))) (node (node (lf 11879456909) (lf 1080950779504255006) (lf 11879456909) (lf 11879456909)) (node (lf 16644571318) (lf 819741998700740638) (lf 16644571318) (lf 16644571318)) (node (lf 1728715) (lf 9371900852629469298742) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 738678309348737038) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014031999119) (lf 107214598144054) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028272) (lf 116559507521576) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 9298086860234290741312) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 103365234393126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 129753781469226) (lf 10000375941)) (node (lf 1053936882281627786) (lf 7084306408210998558736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322848423038629232654) (lf 1116987273641558060) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091621) (lf 14161510548) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 132504104607913) (lf 9371873810140984098832) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827033) (lf 139651802185806) (lf 1827033) (lf 1827033)) (node (lf 139104933028083) (lf 127552476479496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558232961156) (lf 13087637548) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 9371783745845017919518) (lf 138001394393259) (lf 138001394393259)) (node (lf 761933) (lf 7822320309438543102010) (lf 761933) (lf 761933)) (node (lf 68727732084845) (lf 127554087452776) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 9297996775047603634216) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 9372081002112122585152) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 11812470832) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1098981675117740082) (lf 11208351879)) (node (lf 97318390292621) (lf 9150359758868735950864) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893181585) (lf 9298276000423524368428) (lf 13893181585) (lf 13893181585)) (node (lf 140203907735787) (lf 122608164356138) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376620322978) (lf 7822176178857304195102) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120901717) (lf 7084387493895012302902) (lf 8120901717) (lf 8120901717)) (node (lf 8523800691) (lf 103364831576076) (lf 8523800691) (lf 8523800691))) (node (node (lf 18791202838) (lf 13087719478) (lf 18791202838) (lf 18791202838)) (node (lf 138551351550138) (lf 9371846796239801221150) (lf 138551351550138) (lf 138551351550138)) (node (lf 1585320401457348696) (lf 9298086856935755857978) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054572732) (lf 1098971777499824170) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10847144904496058220550) (lf 1135014321366990912) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 8265096200508301541416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 1135023662652096588) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 15839002732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 129755526299716) (lf 92918464454791)) (node (lf 130303739076749) (lf 7084369458605781860368) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 113262180548666) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 720652915320127496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225005488064806920) (lf 10940039198) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12819292339) (lf 9371720695450234617886) (lf 12819292339) (lf 12819292339)) (node (lf 1007709) (lf 900819986133090358) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 93467883945996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19059130380) (lf 16107724912) (lf 19059130380) (lf 19059130380)) (node (lf 106115691405495) (lf 8855446048566051340318) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 7600959383852160712768) (lf 1990887) (lf 1990887)) (node (lf 1148553160883421374) (lf 13154549828) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 57727112224777) (lf 139651063988300) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 113261241024556) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 9298239993616737894484) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506485) (lf 7010555471708161441828) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 846774597486788644) (lf 90119)) (node (lf 128104447402149) (lf 1144030866671910996) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512069) (lf 138550008840236) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 9298240000213807661152) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 3342691) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 9150404794865009737744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 138550948364346) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194349) (lf 76974940848136) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 837756396606275614) (lf 9731956877) (lf 9731956877)) (node (lf 12819292311) (lf 10603823134) (lf 12819292311) (lf 12819292311)) (node (lf 614427) (lf 9298059833138968330294) (lf 614427) (lf 614427)) (node (lf 1693419988130267224) (lf 846774595876175884) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 19059671052) (lf 16912449571) (lf 19059671052) (lf 19059671052)) (node (lf 140200686117023) (lf 9298239963929923944478) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 9371846814931498893376) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 16375775348) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 846773498377797674) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 86871082516496) (lf 15637749897) (lf 15637749897)) (node (lf 1053955576127045770) (lf 9150422824656682041388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792478797) (lf 882782498349154316) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 9150449830861283524624) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 974937) (lf 14227767372) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 6493992579054663139336) (lf 2007157) (lf 2007157))) (node (node (lf 10109185075051814371347) (lf 1134993975838007326) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 34638576115755) (lf 9297978755151535980574) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 9372080996614564446262) (lf 2056347) (lf 2056347)) (node (lf 17114833147) (lf 846773496498749454) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140077751713934) (lf 1080971125167358006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 21475369008) (lf 139649252048936) (lf 21475369008) (lf 21475369008)) (node (lf 16443613413) (lf 9298113881832055013440) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 882798996190953514) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 12617908272) (lf 13221798021)) (node (lf 26941055131661) (lf 9150341744470226436112) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197967) (lf 9371873825534146887724) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007368016167084) (lf 122606956314666) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79174300680324) (lf 3506557) (lf 79174300680324) (lf 79174300680324)) (node (lf 1080961228892078224) (lf 9298239956233342550032) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 2023635) (lf 139652204838996) (lf 2023635) (lf 2023635)) (node (lf 136905641205973) (lf 87970863480844) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 188423) (lf 107213927055404) (lf 188423) (lf 188423)) (node (lf 7010609527555859234970) (lf 8265006123018195828766) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553499295956) (lf 9371846811632964010042) (lf 138553499295956) (lf 138553499295956)) (node (lf 14020088513050675347548) (lf 765702106538917924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 1144021520219095098) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 9371873840927309676616) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 107764757299268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1062957276816310340) (lf 1122313)) (node (lf 103915460059277) (lf 105562780467216) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101141137) (lf 12214435894) (lf 15101141137) (lf 15101141137)) (node (lf 140203773452495) (lf 950363986791481392) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394321764490) (lf 878304191582781456) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 20669939748) (lf 9371702681051725103134) (lf 20669939748) (lf 20669939748)) (node (lf 8120901705) (lf 8264979114614571089974) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 6272631652368769122316) (lf 16712130803) (lf 16712130803))) (node (node (lf 253979) (lf 12886237248) (lf 253979) (lf 253979)) (node (lf 35738356244511) (lf 1116979577060163614) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764448) (lf 9371900854828492554298) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902529118) (lf 11812372528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528711) (lf 9298167911833444024360) (lf 4899528711) (lf 4899528711)) (node (lf 136904835915977) (lf 1144050653250650188) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 8560036937906308562980) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 12617809956) (lf 1204357)) (node (lf 11342766217) (lf 1117015865977405536) (lf 11342766217) (lf 11342766217)) (node (lf 128106595147913) (lf 819749695282135084) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 9372081019704308629600) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812294115631236) (lf 3309929) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 35737416605737) (lf 7379535378184181071888) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771093) (lf 113262583201856) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175177961) (lf 765693309640589320) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715087) (lf 107212987531294) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 131951999451166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1144014369366573110) (lf 1810643) (lf 1810643)) (node (lf 16712114409) (lf 104463000387596) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613777399822) (lf 837769597188259894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 9372080983420424912926) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315726437) (lf 1080969471202000960) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 103365100175396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 96768432144426) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 7379409277394614468624) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928551661581) (lf 7822320301741961707564) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1044957718492545036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 7822320286348798918672) (lf 106114751766697) (lf 106114751766697)) (node (lf 679959) (lf 16912449612) (lf 679959) (lf 679959)) (node (lf 7852679253) (lf 8560036922513145774088) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559987) (lf 837756397210255390) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321741) (lf 7822284280641524072506) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 130851414065166) (lf 17114816755) (lf 17114816755))) (node (node (lf 123708011454609) (lf 1144021519950659638) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575601) (lf 7379535391378320605224) (lf 12953575601) (lf 12953575601)) (node (lf 16443547813) (lf 9298167925027583557696) (lf 16443547813) (lf 16443547813)) (node (lf 3358995) (lf 11409817642) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 104465416306736) (lf 2617368583)) (node (lf 59926403964941) (lf 6715389541134645952528) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717255) (lf 8855446056262632734764) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399366828) (lf 122608298491966) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 94567664820356) (lf 3408255) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466419) (lf 9372080975723843518480) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 139653010145376) (lf 1826967) (lf 1826967)) (node (lf 1135043461982863572) (lf 882786900220870668) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12282159251) (lf 1008913530458210348) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 9371810767442782191646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778271) (lf 1116994970222952506) (lf 778271) (lf 778271)) (node (lf 139105067180221) (lf 11007066148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 95119098552453) (lf 105558217089088) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412128261) (lf 900812289551695912) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 9371954905720602493000) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 1540256) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1140924421) (lf 3318163) (lf 15973449838) (lf 1140924421)) (node (lf 97318390243469) (lf 116557896908816) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159128375440) (lf 131953610063926) (lf 123159128375440) (lf 123159128375440)) (node (lf 1144046262788374734) (lf 1540179) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 7379472335485979164702) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 7379562420672666271798) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 8707601870102859120652) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 13826023502) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 8855364983772758523934) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 9371954898024021098554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 11946590258) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 9372062974519473537064) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899593) (lf 9372026966613175435342) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 846770199440212004) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8560081975002093977638) (lf 1204359)) (node (lf 97318121808009) (lf 1135039060579942512) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 9297978762848117375020) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 9372081032898448162936) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 3244397) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446957) (lf 9150422809263519252496) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406084) (lf 136352327729216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 1062930885047582728) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9731940489) (lf 1008895937332641822) (lf 9731940489) (lf 9731940489)) (node (lf 16711688361) (lf 6863008537417445982238) (lf 16711688361) (lf 16711688361)) (node (lf 1827019) (lf 9371873831031705026614) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 130851279847436) (lf 2056315) (lf 2056315))) (node (node (lf 88521357582479) (lf 864791188510081078) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019871287689374) (lf 105564391079976) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693637) (lf 7822347334334842257472) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 11007164452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 12617859114) (lf 10000343173)) (node (lf 129205167038635) (lf 9371657637358869921808) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 9371846803936382615596) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 14966423564) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167521805) (lf 3539321) (lf 5167521805) (lf 5167521805)) (node (lf 132504104607917) (lf 1008885487811264528) (lf 132504104607917) (lf 132504104607917)) (node (lf 974871) (lf 131955220676686) (lf 974871) (lf 974871)) (node (lf 8389566565) (lf 96766150443016) (lf 8389566565) (lf 8389566565))) (node (node (lf 116558232961156) (lf 1080971124227833896) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 8855274911780210950174) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369941) (lf 9298023806540972556346) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 12617777300) (lf 16846250171) (lf 16846250171))) (node (node (lf 123158188531856) (lf 954865386523361338) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115557105825) (lf 8264979106917989695528) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449944167) (lf 9372026958916594040896) (lf 7449944167) (lf 7449944167)) (node (lf 3473689) (lf 1044931881311469616) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 130853695766576) (lf 11208302727)) (node (lf 59926403915789) (lf 7600833256674315042832) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 9150666019036560490540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 14966620196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 133603213631667) (lf 7084306415907579953182) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 138555109113976) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 747685508469276684) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 12214255651) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 139100906021037) (lf 8855337962174994251806) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826975) (lf 8265069188806141919290) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 792727002838073386) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 1008898681950797864) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 1135020364117164108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 1062957274937262148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 130854635290686) (lf 40134926016521)) (node (lf 130304007577741) (lf 138548129792016) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 105565599039546) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 15571083368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035244958226898321416) (lf 1143993478645309456) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11437512784544503578646) (lf 8855211861385427648542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 8265006136212335362102) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 846770197829599244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 15033983072) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672799) (lf 9150539910550412492830) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 9372062984415078187066) (lf 1876163) (lf 1876163)) (node (lf 1148555360443678942) (lf 1540244) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57727112241161) (lf 131954482479180) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 9298167936022699835476) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309873) (lf 93469494558756) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 855787294433984550) (lf 1335435)) (node (lf 128104447385737) (lf 1144050657881211000) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 7600896322462261133356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 116008409989132) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 864770298393133072) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 131954818023496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 792721504474628104) (lf 16443662515) (lf 16443662515))) (node (node (lf 97317584773257) (lf 1080971123556745246) (lf 97317584773257) (lf 97317584773257)) (node (lf 16644489384) (lf 7600878300367170224158) (lf 16644489384) (lf 16644489384)) (node (lf 2056403) (lf 9150593966940080570422) (lf 2056403) (lf 2056403)) (node (lf 8389615675) (lf 792721504877281294) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 954863187500105782) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028272) (lf 123156577386536) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 9371873836529263165504) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 1062940782262845478) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 134151828045866) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 756683907336044560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339945998) (lf 1135001672419475500) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823917) (lf 1728660) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030800529) (lf 8855446040869469945872) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777863) (lf 123159530176596) (lf 1777863) (lf 1777863)) (node (lf 136905641320661) (lf 129751499767816) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14228299908) (lf 819749701120606252) (lf 14228299908) (lf 14228299908)) (node (lf 105015911276715) (lf 7379562407478526738462) (lf 105015911276715) (lf 105015911276715)) (node (lf 1024093) (lf 8265042167208377647162) (lf 1024093) (lf 1024093)) (node (lf 14020088513050675347548) (lf 129753110708332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 1080966172666970147) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9371783751342576058408) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1008916274136842312) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 103366039699506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 12617924658) (lf 13355835527)) (node (lf 130304007577771) (lf 9297933711458680799248) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079631) (lf 9372062976718496792620) (lf 16175079631) (lf 16175079631)) (node (lf 140203907735783) (lf 14161362986) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089971177395601554) (lf 8264898036627138740254) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729173) (lf 7379535399074901999670) (lf 729173) (lf 729173)) (node (lf 7986896951) (lf 882793497290637324) (lf 7986896951) (lf 7986896951))) (node (node (lf 153937533648904) (lf 12482723875) (lf 153937533648904) (lf 153937533648904)) (node (lf 138551150198956) (lf 927828389892030494) (lf 138551150198956) (lf 138551150198956)) (node (lf 1585320401457348696) (lf 9371873833230728282170) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548160517701820) (lf 11409719338) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88859811120682653817520134) (lf 1144019869408149568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 8855392010868080934952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 1135030259721961548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 1099009161700474990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 130855037943876) (lf 110510650499207)) (node (lf 130304812884109) (lf 7379517363785671557136) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728707) (lf 116560715481146) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171752) (lf 6493884492663606050824) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225005488064790536) (lf 13087522846) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12282388647) (lf 100066161770526) (lf 12282388647) (lf 12282388647)) (node (lf 761883) (lf 7600959378354602573878) (lf 761883) (lf 761883)) (node (lf 1693419988264583272) (lf 846773496364531724) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825372684) (lf 16643981347) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115691405471) (lf 9150593953745941037086) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892547) (lf 8265042170506912530496) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 1062977065341255784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128457) (lf 1008922877850550356) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098123534404) (lf 116559775957036) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8855486620552901755048) (lf 9372026969911710318676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522869) (lf 8560081973902582349860) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 8707664933691781955620) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1080987068958376032) (lf 11879653543) (lf 11879653543)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 9372026976508780085344) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379454313395251101828) (lf 3178857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709974640019669132) (lf 9297978747454954586128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544200349672429731908) (lf 139650460008506) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 132507192107185) (lf 720654014831771656) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520417992841) (lf 878304192522305566) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577454263) (lf 113260301500446) (lf 16577454263) (lf 16577454263)) (node (lf 1007643) (lf 9371846809433940754486) (lf 1007643) (lf 1007643)) (node (lf 136905775554793) (lf 97865930522636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 9372026940224896368670) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 927847081589702720) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 747687708834709540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7010555475006696325162) (lf 872488965)) (node (lf 8560081976655523119240) (lf 6715326490739862650896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 9297996777246626889772) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662989) (lf 950367282910494732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 11216124835161333661712) (lf 9298023783451228373008) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 729111) (lf 15033172044) (lf 729111) (lf 729111)) (node (lf 68727597867123) (lf 8560027915313891016712) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 9371765731446508404766) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956932425629850) (lf 7379562422871689527354) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599027) (lf 12617629710) (lf 16980599027) (lf 16980599027))) (node (node (lf 106113677910161) (lf 1116999922186387510) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575613) (lf 7822239234749645635624) (lf 12953575613) (lf 12953575613)) (node (lf 15906676933) (lf 9371900858127027437632) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 1044928582776586282) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7231862348606289805445) (lf 3440975) (lf 8560145030894435418160) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 9297915697060171284496) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 8265096202707324796972) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218402152620) (lf 122607358967856) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564863632) (lf 9372026932528314974224) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728663) (lf 131956428636256) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 792714907673296908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 450583) (lf 954857689941966892) (lf 450583) (lf 450583)) (node (lf 9224227824150620029098) (lf 8855301933377975222302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 927843783054819386) (lf 794719) (lf 794719)) (node (lf 1711436585663037532) (lf 792723704303190052) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8265096218100487585864) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 129754989854828) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1140924423) (lf 3440987) (lf 13154877508) (lf 1140924423)) (node (lf 130304812884139) (lf 109960827043856) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174882961) (lf 113261912113206) (lf 16174882961) (lf 16174882961)) (node (lf 9372026984762366017742) (lf 14161412144) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927828394321764486) (lf 878307490117713936) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 20670480434) (lf 94568603549726) (lf 20670480434) (lf 20670480434)) (node (lf 729161) (lf 9150422830154240180278) (lf 729161) (lf 729161)) (node (lf 17114800375) (lf 6493992581253686394892) (lf 17114800375) (lf 17114800375))) (node (node (lf 221203) (lf 13087801408) (lf 221203) (lf 221203)) (node (lf 69823350956091) (lf 1134993975838081054) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 8855446063959214129210) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 103366039601202) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1035927981061849222) (lf 1080973874818842696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6912860231) (lf 9371954888128416448552) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915945) (lf 1144052852273938508) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 91270471270436) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 104464611000356) (lf 1335429)) (node (lf 15637749927) (lf 1135030264486920288) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 7600878308063751618604) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 9298276037806919712880) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 837748700628860944) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330671253) (lf 116561118134336) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 792714907404861448) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456911) (lf 954849988058570782) (lf 11879456911) (lf 11879456911)) (node (lf 12953510057) (lf 136350046027806) (lf 12953510057) (lf 12953510057)) (node (lf 1810635) (lf 8265069186607118663734) (lf 1810635) (lf 1810635)) (node (lf 16712114393) (lf 107761535320076) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613777367054) (lf 878304194132918326) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 864796144299327646) (lf 94569274638376) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 1116998268757835840) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 855774099891798052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 846774597889441834) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 711647911062257680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124504285601153092) (lf 8265042159511796252716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792429645) (lf 1062926485121818636) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140957195) (lf 3449251) (lf 1140957195) (lf 1140957195)) (node (lf 97318390276241) (lf 9298059812248247402512) (lf 97318390276241) (lf 97318390276241)) (node (lf 778263) (lf 17046683724) (lf 778263) (lf 778263)) (node (lf 68727597867093) (lf 91268592222216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 1008913530189774888) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 7600896314765679738910) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402717) (lf 8265006138411358617658) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 90170692108324) (lf 17114816747) (lf 17114816747))) (node (node (lf 105563922088080) (lf 878307492936286266) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953575585) (lf 837761894768394280) (lf 12953575585) (lf 12953575585)) (node (lf 15369543845) (lf 9371954901322555981888) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 801737501433020464) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 127555160834096) (lf 4765048839)) (node (lf 26941055082509) (lf 6862963493724590800912) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 9150593961442522431532) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1826976) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 92369580261406) (lf 3959873587) (lf 3959873587)) (node (lf 2023623) (lf 136355548954736) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498644) (lf 1062930885316018188) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671546503) (lf 1116987276527599660) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 900806791993557022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1135009369000869946) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 103365234294822) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692598437) (lf 107215269232704) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 7822320299542938452008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 9372026963314640552008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 1062953976402378814) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899020805) (lf 3375457) (lf 16376103028) (lf 4899020805)) (node (lf 130304007577765) (lf 123154966773776) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955221397648) (lf 136351656640566) (lf 131955221397648) (lf 131955221397648)) (node (lf 1144046262788341966) (lf 1728700) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 26939175854093) (lf 1080971122617221136) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680279) (lf 774706002426953758) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 864791189114060854) (lf 16711885013) (lf 16711885013)) (node (lf 16577880247) (lf 90169349013516) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 14228414548) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 9298086841542593069086) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 9298239979323086733370) (lf 1892581) (lf 1892581)) (node (lf 140204578889967) (lf 104466222317630) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112241189) (lf 116559171977292) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 9372080988917983051816) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899561) (lf 9298276019115222040654) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178801) (lf 7010528450110397169700) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 96768163708966) (lf 1335431)) (node (lf 128104984289445) (lf 1144046257687216240) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638143177) (lf 9371765739143089799212) (lf 15638143177) (lf 15638143177)) (node (lf 16846282987) (lf 630578720192692232) (lf 16846282987) (lf 16846282987))) (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 62125695672337) (lf 9297996761853464100880) (lf 62125695672337) (lf 62125695672337)) (node (lf 8117540287063797563540) (lf 138551351017536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 9933225992) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773261) (lf 1008913529518686238) (lf 97317584773261) (lf 97317584773261)) (node (lf 12886393000) (lf 7084369466302363254814) (lf 12886393000) (lf 12886393000)) (node (lf 2056415) (lf 8265096208204882935862) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 134149814779916) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282391) (lf 878307492667850806) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019321196298398) (lf 109962437656616) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7315693605) (lf 8855365002464456196160) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 765703206855852070) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 104465013653546) (lf 11074084997)) (node (lf 837764100167843978) (lf 92368640737296) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61028197556295) (lf 1008900880974053420) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 1098994317085540366) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030833297) (lf 1134986279256686608) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038938879508502) (lf 136353267253326) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566549) (lf 855787292420718600) (lf 8389566549) (lf 8389566549))) (node (node (lf 14228299922) (lf 1144021519011135528) (lf 14228299922) (lf 14228299922)) (node (lf 138001394393267) (lf 9150422816960100646942) (lf 138001394393267) (lf 138001394393267)) (node (lf 761941) (lf 9371810782835944980538) (lf 761941) (lf 761941)) (node (lf 9372081034555501134010) (lf 104464343269438) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 303139) (lf 954870335869190202) (lf 303139) (lf 303139)) (node (lf 12953460897) (lf 8855274917277769089064) (lf 12953460897) (lf 12953460897)) (node (lf 7047274535) (lf 9298276011418640646208) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 1062946279820984368) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 855787295239290930) (lf 13355786375)) (node (lf 97318390292645) (lf 8264916043329066860560) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101190345) (lf 9298239971626505338924) (lf 15101190345) (lf 15101190345)) (node (lf 13503584177088541573222) (lf 116011094556710) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9961593089371192508422) (lf 1597475) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133602945163411) (lf 7379454321087469649950) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288981) (lf 139654620758136) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 765699906978791436) (lf 8523817079) (lf 8523817079))) (node (node (lf 18790662152) (lf 12215148598) (lf 18790662152) (lf 18790662152)) (node (lf 139101174472877) (lf 9150485867354883948574) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 8855364999165921312826) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 103365502730282) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026913085091496068) (lf 1080971125838446656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026937276696404162) (lf 1134999473396219944) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642281) (lf 1144027563506122828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 13154648132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3490145) (lf 127556503011396) (lf 4899282953)) (node (lf 103915460010125) (lf 139647641436176) (lf 103915460010125) (lf 103915460010125)) (node (lf 942163) (lf 109963645616186) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 1099008065611399276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1224988445433233416) (lf 1143993478645571600) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512780695877238806) (lf 9150359766565317345310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761939) (lf 9298023804341949300790) (lf 761939) (lf 761939)) (node (lf 9372063017957968363702) (lf 7010528436916257636364) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12550627467) (lf 16107044899) (lf 12550627467) (lf 12550627467)) (node (lf 11732417495893935570974) (lf 9298113863140357341214) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1876131) (lf 9372080998813587701818) (lf 1876131) (lf 1876131)) (node (lf 1148555360443547838) (lf 1098982772616101950) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 26940786647049) (lf 136352529055820) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 9371954912317672259668) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391797) (lf 6567833613938326896676) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 12617826342) (lf 1597579)) (node (lf 11879653513) (lf 1144052856904466556) (lf 11879653513) (lf 11879653513)) (node (lf 1663051) (lf 7822257251347178405932) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 950350790235832332) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 7600923328666862616592) (lf 62126769446929) (lf 62126769446929)) (node (lf 729171) (lf 136352864600136) (lf 729171) (lf 729171)) (node (lf 16577880243) (lf 103364831543304) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 1116999920575774750) (lf 10805715081) (lf 10805715081)) (node (lf 136352328237224) (lf 7822239229252087496734) (lf 136352328237224) (lf 136352328237224)) (node (lf 1728667) (lf 9298167919530025418806) (lf 1728667) (lf 1728667)) (node (lf 8523833459) (lf 103364831592462) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140627843104918) (lf 954870335600754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 21475369022) (lf 131952670539816) (lf 21475369022) (lf 21475369022)) (node (lf 16443580645) (lf 8265096213702441074752) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 11141382182) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 8707664940288851722288) (lf 13221601413)) (node (lf 1053944578863022218) (lf 7822176171160722800656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339913230) (lf 1144008871808434220) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091565) (lf 1826964) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 132504104607889) (lf 9150593946049359642640) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023641) (lf 131955623329876) (lf 2023641) (lf 2023641)) (node (lf 139104664576213) (lf 720654015100207116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 878301994438541356) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 864777994974527518) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 8855337977568157040698) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065756268) (lf 130852622336110) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1351843) (lf 1080966172667043898) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 7379562412976084877352) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1135017065582264392) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 855781796473192498) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 129754318340146) (lf 11208417415)) (node (lf 103915460059301) (lf 9371720687753653223440) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190289) (lf 9372080991117006307372) (lf 15101190289) (lf 15101190289)) (node (lf 132507192058063) (lf 14966669354) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 711647915559436422) (lf 819734300642795536) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1089973376418857106) (lf 8855193846986918133790) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288969) (lf 837769591349788726) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 1044923083876270092) (lf 8523800679) (lf 8523800679))) (node (node (lf 153937533648904) (lf 12483584058) (lf 153937533648904) (lf 153937533648904)) (node (lf 138551351550124) (lf 954849988058906654) (lf 138551351550124) (lf 138551351550124)) (node (lf 193520556818520) (lf 8265096210403906191418) (lf 193520556818520) (lf 193520556818520)) (node (lf 9335178535360133824700) (lf 103365905383472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819747502366670982) (lf 1144021520621748288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 9371900844932887904296) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1144037459110920268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 15973220462) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454789) (lf 3195235) (lf 129757942218856) (lf 92918464454789)) (node (lf 6936768500368374268044) (lf 819734302119346192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1990867) (lf 123157785346106) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171696) (lf 846753704886501384) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388631) (lf 102265185058846) (lf 12282388631) (lf 12282388631)) (node (lf 1007699) (lf 7822320307239519846454) (lf 1007699) (lf 1007699)) (node (lf 1693419988264583256) (lf 7010555458514021908492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 19059671066) (lf 16644333688) (lf 19059671066) (lf 19059671066)) (node (lf 140200686117051) (lf 9298167906335885885470) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990891) (lf 8855337980866691924032) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 15570468968) (lf 3162371) (lf 3162371))) (node (node (lf 97318121824421) (lf 1080980471888609364) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460469257547055112) (lf 123156845821996) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150634525732254580904) (lf 9298276022413756923988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359031) (lf 8707655926492527198244) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p36639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ec0ad408d82864742045c08b00120232903c5410eb5469e2f491a6a26f16f42ce9136a40b0324901c0b51e154806253855ca3ff01cc1ff51f98dce154c35d86c10e4a47e28d7c475235d47f638e8740a3f70b3c82b51f98eea47de32d865d0b1146de2a591b6a3eb15541c091f382a2067a8dbc55d10de232c3e388c9236d46e629e91b8a3bf153c8ef51bd89ba11d48de51f1873e21dc8f7c879103d47b623a84dd0286056c3d787b1119622fc3e38851031613f424451eb90de47a646588c8a3cf03b40be51e58a961b841b58766a3c7152c37083750ecd47861c38151214546e61b691b8a397472c3e151df89de14fc2b251dd8ece476e46488cb23b3205c1cf51d782da1c742a68149059e0dbc1938809117e1f240c551bf8dc20dac8df51d58a9e46c28e9c8bf117947462a6836502da062a8e7c8c110a612228e6c857239721e44628740a39302d40398e7aa38f100c8e2c851238722fc4184853915e214a8e0c53708ea135c24490d5212d46fe2a5871723161d9c45e88bf119946f6244815b2377214445f87b0a373152c38b918b117a22fc3e488cd236f062c25a8766a36b1cc437391b38aa60dfc3bb51b189e6466a8d7c48910a622bc8d6c7bf02fd46ae2de8774a3531d042ae90c5a18a22f28d3c6e70aa617842c4872f0cb61dd28d2c47b0d8a185c2c451a38d761b042c451a190f21f3a8cfd0c702fd467645f87bca33715042b251998dfe465e43b8879116546561b49193a14e46461cf918f8f8e46364658816a3171c5c3a0518982ca429c8c3c17f230b1f1c8c1c8cb0f75072e01881caa30313a40af517f813a43ca3eec0790fba22dc3c845cd8b9a172c269517d8c3619a28bdc731229b1bcc3bb5135a2921a740118588a26707042e691348633070418c830b09a617348a643198382078418c86e9226504be2bf8583025e0b7a8bcc5830af201540f1517783860d1c873823aa2eb00ec0655173916645c643c87b6a2df0274061516d8b3a17ea8b5c59d0c8d448e08180c284fb09f489151698c2a0274134823ca2cf0a84448c8910fa945963a885a50c95458e2e48668a2c3029c29340cd8b4a1d6a064c0c9001603328afc4f509a543fe2e4861b21fe079a8aec6150471456e1b28ae6a2a707148a951598b561b2a8abc5c30416225a8aac5bd0cd1454e09590faa2a3024c116514f8a7e12628a6c06103c5452e051823aa24700ec065912306bd45260e2869d05b920a64368828a28f43c43e951458ea20d7a8a1c12b228300ec099513f84b6027411b513d875a0b2289dc7d511220a8a89cc4ed09a544de34185fca26b01840f251338b9a134a86bc04321ad222e453888aa26305dc0ba8024a25f232c454512d8fd61e14877477f8efe001a895c0ef054144a60ba8348a24f1f7445b91258fde0a820cdc19b01bd448e3aa874d013d422e88882a88f1f06fc84547618f1e1ee23acc7590a221d821eec3c307b9448603084d2a23f16f42fe46338c660a8c88ec891112543f60df803d04ee07423c0c60903761e0244bc05b03c5224645c87f08f03024421687808c9b06fc32647818c6a22443c090fc8f171e2c44b50f1916e1f72117c091085a43c4117511b837e01142d781d68fc3224431a47858f0a1f82442c56d0f16221288cc3c500ba114c2e383f4a22f190c88ac6110c26149a889c2a322231f7445b87eea21f006c11982dea21b06fc2d6869d03b2003416e510b8fbe1fa645c87e8a20307fc0df910b03aa15bc2b89100a217002400581e30af208ea884c6150475441e5fa82bb171d44161e180450b5e0f623f3c8b70fcd440e30a8646a203078c87fc0130475209e4538826a1fb1f9c11650fb8d3a0b7a87cc1bf008a16bc0ea4895912a1f5e45387d6a1ef187c054823ca1eb04ac34e833305bd22063c288810ad943ce30d823aa1e318d43f388b71121193616c82db001a15cc0ec46498c9215c432650ef837601340ed50ed91961f1a073c5a70ead0396072801301cd43ae34e86cea1d3012c2db81daa1cf02a429350e5915a22bc40d46038c062b5c5ab85d716a9057620084b302b920d645088348c07180c57085d515bd180e2ec85db17051806301856f0c01438e2a7847b09d6134a753c1f303d63a9a870c54f09e61592209c09d04b6030a203c413080e134a86fc61b0cd5437630b8666a1b71cd4399858882e305c401250d987da0fbc0f350d78786124c2d583dc8c2f186430b8526a1ab21c4869c8bf10a1434629b8487219f05f4866c853219722bc3df50c98a6205f42ad90c78f7a431645f88709f6710842184f919f22084c7d9484b9da6084c76c47718aa6134c3b885268f1b1e3442544af896a12bc3b350c38e621de2860c72b0ebd42fe39886a105bd19be30d823e8cdb19bc2bc866ca17b057c85dc7c711961eba85cc767216f1f3c43c88d2a16b05ac19350b38c3e149a1a3c339014e08f21a2c3470a4a0d12858c5b50c1a1962857c14b02de0692856c59f0bf142ae14f90a9816a03e2853c54d02ca4262852c6390c821622851c173033d42861b1909f859e0bd284ec2cf05cd426e27486fea1330da484950978a8e135c295855ca12b067c0b78132a12705240c550918a5a10c2847c5470abf138c2af455989c6156204fc09b013e149a846c5830ae2422e02081d8a11304ac16e5087836e072a842c03b0189) (ReplayFast.packedGroup 6 0x4c1c9418c5ca60f200c9808843030e15045fa8165256e4c6498e84f10a9e0b0c983531d8a9e2e3c2b281af0242047c2328601260e30c462a80770bb23aca983c601171e4c1c9418c58a6334b145c752b7971e0db495b931185364c6295bd29b18a9200e5c78bf510864c042a0854f030e118c98b84bf09aa13ac9888803256d4a0e941831ea56f1cac95b931b82ca4c662a6839b102e232c3e3930d8286062a401c72b10064ade1b0877718ba312c8f6c1430a6e426635991bc90074c340b2854d10064adc9418c4b0d6647b2401c1650a9a42640a486d90f8e1f2c46588af0f5e200c17c81f123014c469808843030e150498893178a9e159498ac469035d4c4698084eb10864c445fa53138a6e46f2988cb8f06da4a6c986c54d189214dc9054a5394a614ec986839a8f9f15343e7530f896a1c0a986c17f2617467440c53098c1e49c2983c5d7209d4c0e88487a2a53f14ec94f5301908605945fa930102864c0c3e388cb0f7630dc982c53b02fd4c0e0b2854d214e062c608836d25da314a24cc4ef09314c0697f8842a56f1534605807702864adc0af52ff89c614c497ec16525f7050c90852f98a6e46ba95dc53102ca15341b69201073d4a6e1b686d70a9a050c27492bb25351e1e003886d0f0d492629881650a9a492297bc34502ee43ce0e190f2a5eb050c0ad52f38d8e1622978ca5f016a30fa977ca4d016a3032849c54d06ea424a976c55325054b0e8ce87a4a2f720d43da4843a586210c5734a558a764b5242bc87910ad294606480b51e051eae41187aa90870c842a791b103522fd40b9872b062e0e1c951815122f6210a3d3c15724821e9a421cb8f0a8213cc37588430532033c03880fb0f52228440e83a49087033c2a78b8f14be152c52882cb14b20a6c73383a50a4e134c40b841f088a0f7c4658a55108610ea528c46308ba294452a8a5300ee0f84210815708761ebc884c8cb108505860e1910882af05842538156a5874b0c57352eb8dce47e496cc713244a469a961d2c325b14ba628384fb02fd4b0e5ff92c325cf0e1c95191e125cb04340da52c397ea1cac97292c92586151c9668c16a5cb4b0c1c58c06a5c7056c970d2411035126623d8498a5b32fd45c792d917fd4b7e23a84db0d6614dc24452dd87c2100296cd2d918054b6e41083a4a5b3151c270855d10ee21cc43c88af103e22cc3d983a5248a058425a81fd0e054ae62a392b8a5af0a64525489f9142227a96ac0b503094b4e293925108494b4637485e10e254b3e26987130be20fd2966c14724894b2e1e98494a593154c3738776a58f058c0bf44998d861262962c29b18014b0e5f892c186d6485a95fc4dd02b54af643b8879103e0e9295dc8cb102e22a43d783a30e0607f40af52b9a3e2157295bd0bb031546462a69190a5271bfc45ed2931179463e1b28143073e463c8e852b5a3a62062959c53d24214ac6906815aa55f1c84956c3732173152c85c52ab8d624a662749298a197056429d80b50f66432c0be52a989d214f423a86af09124a9e93d86fea3bb152c8ee52a58e2e4a82951c55502a205cc0d252a18d6246a294fc0b502f94a7635f8588a333138484b86b3233147ae2a3852f0e2e47aa94dc7c71192062c283876690a314d4428529982b645cc37f52978a6e1acc8d7529586f6153c8bd5293917e22aa948c7c310f22312428c7170dae11d426d86af10a14a3e29b814323794a3638e928b8d621d0285cd0b903154a2637992678aa6499a943c5110a260d22942c4750d5e12228f0c55523c14a0e1c4917aa50314f427486af235d49fe36b836723b91f3e3e7818aa4fb112c072518da31a0e828f9c5130a1647ca428c48910a2215c45f88791156233446286fb0eca19d439e527ba1a622aa8d4c54709c214bc8d4527985ea49de1938809900222fc40447ff91961ffa93ac8ab0dfd44be89787fea4e747a4454485b9196216c25b52718dda1bc42c4526f8a0e478a410c823104149b6468884991422122935c6af2379424684892698a0a0602933c7250eed4996267841ca4c702d4771523d8a9a0dd491e5261816a3b8292fc6b10dfd497636c909e8abb1384298855ca3d71d9c8f5855ca4b70d8c1cf5259859e42d292bc5550716428a92ac4e50baa1c0a91bc353246d494e0398158a4a318dc3948756a49f168c0e9524d82fe460e8c188c8a4971554925523d8e2e48f4849455b89be156a925c37d214512662a18498a403205c40f88cb10f21f1c43b92010315453e23d914ea49315640a1887b03161f4641187d0a48f22bc40152458a62138c2ac815b248721cc920c8af0f6548fe35b91bc8dcb1ba43728588a47b42dc8f15191a322062a91dc8bf117a1d0a91cc71723b548de395875aa46b02d4273807307c2385c0af9233896e1ebc465885aa463205c40f88cb10f21f1c43b818b09fa15728edc36b23b647928c6d18d11910e7640b839ca42f152c2989216a45f0b8c7ca522d8aa60e140cf85250eed48ae271854702da48240c552298e5e1cb42c45227807604cc00d80caa44b11fc39686a2a3df151c2ad47cf8f9e47bc1d052238aa61cc41c5877ca44311ec24c521f830202b4091521d88f6125290dc87910ed45ae307868322d5486609582d8a42f138c90ad1f10ab9484e0b5817ea423056c907c17f241b46743d8520b82ca050c8c3818aa413)) (q (ReplayFast.packedGroup 6 0x43660e090d8a663172486f50c38aa6430a85fc1c5217d19be0e1866e83b306fc0ec41d7837e075a1ebc3c307ad0f6e1e183da8d4711fc351434783860d1a098c4810261074e0df81d283ab06fc0ea41d1837e07420f2c1c103c9079e0e081e6846f070c11b45658a9e15920f1c1c103c507860e081e083bf07040ef449d88f6127224bc47b092d126e23d849a884b0f1c21243d987860f621fac3c507e908fe0e1823e8473070c11c423d838608f211dc1c3047511562a884548efb154c3be47758aa61dd23bcc5530ef10b7e0e282de85c3071417042dd838a0b7216cc1c505b10b6e0e282daa113071484441a38aaa068a0cec5550339428e2aa90a2833f15540cf41a18aaa06823bbc5530eed1dee2a9877aa5470e1c951532b8e4a4b22992c383251148963769224a2d3070c8b451578382455a87bc1c321ed440612b9100a15f155485741a58aaa069298fc3ed09a54c660c4850508754c3632486291fb5490e0a384e30ab3151c0af92430ab148ae0a1922aa5d713d496bc5f10e254b3693986fea59700cc041529b823e022a942c38d23e5493e23d86c7259546ae37891aaa42b1b1c35f91f6a39f1c948a651c58c6e49c28e1c55107d6134a8d7c40d09a5307635b8c1ca2b7151c9664e838a7a484a60cc6b718313926462883f90f220fa60ec4750a7a3072625c857118931261f08fb307fe470c41d4c2f8b4617f260ed1cf0e8121de8e283fc8f67151c2ac887710e621e445788b30f663072616d27b0e0130ae06c80db0049307e274853d2509307627480770bb64cd260cc53d235d25269078156928f057c8b9870292871b5c38b853d0d624a4c3a048378a9a4c32401c53724251f1e0df924e863f0c7c1618bf5171e200c1ac87c7053641123e3c31f18011ee6205808a8abf1ca43938588863f2e3c4018bf50f8e135418f84ef09ea13cc4a1855f0e4a12fc25d87750cc24b241b087b9062e453441b4833915e20ca243c475242643342434943985e308499e8c468abf151c2af932d18951f1e18f88030f8e1c9437392c9183217c438986a50d86250c18b816b05f64ccc29884e3235e25244a392ea98331f1c3928c19062e453494d8bfe9833155c3e3831f0e4a1b9c2a987750cc219749648803062e45340d983591c920c1417d84d3078a0fd400b92ea92871c94964894112864bac17d83168f8f2fd440187c726662fcc9968c0694a718ec99847c797ea200c5c787c71832294c61a8c5300ee11a404580c925e20d6473f4a5397ea2e3c1b38c1d17ea05ac5c7880308d2022c1ac92d714a601c41608eb0983b0d9c617807702ae306e3d988af10360e7a60ccbf5171e200c99b87c78f8e14c49968c3500ee4cba3e3c5470abf306403b855f0f6f4c64439431f97ea200c5c787c70f6e0c7c8ad9332863f2e3c4018bf50f8e1edc39284bf09761dd4330877706c213549928bff09d61ee418f8837983601dc41b4c1b985a30ac57685370a92482a41bd33917f91ee63308c19183e307403b83e11836055c1e587b907fe208c41b482f905e0ff23dbc4d50f6e13c42768c491d064cec6294e838a8e14c490a8e8318b91f1641187c49893308460f909710e622bc3d9815700e2119c52747b7a63e1edc99584eb189649fc618933d1891312e61a8c4b267b01dc99cc537265f055c614d20d24251ede26a8c251852306436b80770bb61c0c45988790f6e055a3e3cbf510061f1c999933922b7300c392915b229a4cba99cc4632672314c610933ba4fe313a99ccbf32672474629885471d07157473ec8710f7b22fc3de92128f8f2e3c5fa88031cfa3a0c3e3929b185e308457984e700ee050c0af90bb23a11f1e392915b0f8e30c2741d31f1d064cac94dc541262d3a0e6128c2925362baa73ece7d063f1c948a6831e9cfb2e3c4018bf5263e4cec9958469011603247418a5b18760a6403880b5058239f2741c0c924fe30d452f92f100ee176c14c8e830d2639f2995d32b185d4cee5c7931f266f3064610807708d2022c52780c9260e306a98fd31f266e4ce69968c5ca66f151c270855d242a21dc4398c3510f222bc03b85db11661ecc99ad30f02bd4c7e98f8c18a667118c5ff53318c6e16228adc5470aba21dc43c881f17e6456c1cf532f8a8e157443b8879103e2fcc1cf836317e14cb63908367242a12948ee527f8a961c8493f532b989e314c2ed84e50dae1c841b393298e0622a4464c8cb0a9623243b353278a9e466a992c72517ee1f1e2a384df264a1b543e3855d0bb64c723e3c7c7264a1bcc609836326454c962a9877706c24c8e8f8932189be46c629891ee8f8f137c2a98547184a15742ed886f10ee232c43c87c711661c0c8d886d5096a30243bb914d06c22bac0b2818aa42b14c42a3836724294c7e26f8547184a30a42ae85db0dae4c768cb8702a6371efc98cd24102ad4c4646588c926014c1e05a8e84a6031c842a583710dc21d9a962c5310e4205ac1b991b7a36e129c25290b8a56f1c841b89258a42313843908373236d46c636c8702a29b15541c6914c905f4424417484388ea121a401cb8f0e56210c0c381652602153c2a08bf5100646c427981af262e119495b92c502864c6c1b092c9187e30d429d84e724214ade5c7816506da4c442a68c390a76482a24ac49507a6191a941d2e30749200e4018bf510864c042a78165256e) (q (ReplayFast.packedGroup 6 0x4ee2a2ec143062a2e3c038815f0f5e43b499d93b9184d516e3529236a8b30ebc99554578d6e47f2a2ad33b17e5514e2de9228a8a313440d2544f8c3e02a411d544d8dae4e1aa25c03d03b1512636b86fea88f15c411d5445a78e3022a21c5a50d9d510636b86e1189e0c44608543f8b4a50f63078588a877465c999543980e22e3aa1bc72f0cd550d62eb8704a7bf034c9ef843ca867034c07b4c4581a63112a18c0d303114f1e0b693c6a85f051c0a18a4d034e2ba2623c4dd09c6311a921c071248550b641587da8ccb01c429792428cc719943318588a857169c1ec54298db21c02a13c165212550960b2818aa8470fd4269536581a64d92a10c0b507963b72a0fc6b71ee550763dd90ed22124f8e9f18188a83742a433b8432a83301741fa54178b3e42b4a0ac57b0d95504e2d583d6a82318a4789540f86c2428aa06d0c723dd502e4599409a43647ba34dc69b0d95501e31d83d8a80b1cc43be540390e24d768ce91d326b950062818432a7ff05940bf53fd918a4fee90d9336a38b18ec8e253f9884220529fbc3e124154d8e29584d707964d8a753c05b03cd1f861f08ea68adb15b43f053f58c0e20529f9c72527e31b9c3ba53ef8c421d5a9f6c16303494fae16a86a2a7d317bc2c453e78b5e0f729f2c84910e94f8e259843aa7c30f2420e533b86de05b499d53df8a0a06229eec3eb08e14f6e1b08776a7b3183c32353d7816a0f2c62453d587921a9490e53d3a7221ec29e8d19d02f9133e2678454a72302d49c853cf828e4afa9e6c38d033d4f2e42488d10ed54f262de866aa38f0f2c29991c710854a9e9538488a78f0dcc41b53c58d4a12229e1c03f07b11e262a581470dc21e244698764a78310e49368764a6e349049b853bf8ec2231a9dec099018d4eee268819ea6334c6424453b9a6324ede29a86b709114ed627686c507a648729d9c7870fe94ec621993af907a1f029d6c5f70bde0f629d5c05101094ea638b93958dae4e52753c0d31d4d4e7e314939ea74f0e2c9d053a5810a4e8e00a8132a7431cc43bb539f816a3c4a9cec8490f994e6e38b8764a733056c9cbc4b50dfd4e563288764a727174420e53918a76467441d817d0a0a10c29c7c03b01854e3696f938ba376055a9c4c5030ec949be87691e924de424a9c3c6b32531250e2748942a70b18142c685df0c6a21b444453838dae1d929c0c17303494dfe00d8132a6fb028c87953718f96211c75351e386ea4dc48f1537b8dae1d9a228c61708a210929bcd2d10abe1d6a9bbc14702bd4dd61f0843aa6e717744318888a193054c864537191a646840c75367a6ce213a867c53d219e307a9b7c14302ca06229b6c74d0a4d4dae29891ef02ca4da64379367a1da06229b2c17d230b46140c448558796210c217883d10a94d8e42190d310e247ba43bc533079621dc421478d887219f43c688a2a6c3052c012535f8e2e1d9a9aed2e90e814d6e314867ea6b323043a046d38b560f62242d27b09091b3636985730d994d5e26e92758d5e14d424491bd21a612d493a4891a10e22441555355884210ea9a9c50508754d468f790d509114d3e2e481e6a69b1c943bc51518a764afc1e59150a6971e1c43253498de61dda9a3c5a107b14d1633a8438a61f490442e84e9261e4afa9a1c53d23f94d062748c1f263346ec0ac5245808a48c62d781d8a42b1c943ba5211a42a1dd2905c421087148068ce889aa34b442421c515d80860f62887d10f017945468dd8842a26b194421c510f8f061e7287fc08921d300d401c8496a1a3054c02bc05709a543260a68024a12b1af48d24ea78a924c6224ac47b092908be2ca822e9197151c92248bf8a8e48c245cc54d241522de2a39200915f11d486848ad8a8e4322453c555212922860b69210913714f40bf4899838a44d23c0c24d0f01072e2cd81ca912714f48c5455d8a8e1572447c1c322b9220e0dc915090ff070c87f487d83e23a9a43cc01d221d208e0fa90e8831b15340c641db8372076a116c1bb045908a60dd8228845706ec1154231837608c21e7c3bd079d0f461de83d08877152421d448988ea1222242c47509091d9e2a58766832315340c841898a9a06220c7c54d031d1da62a587688ecb152c3b2476d8a961db2220c549088110fe2a4843e8873152421c443d8a9210f23fec8230ff9217e43c885e8f1321e43c447c390f21f0a3c1c8a70f051e56453879490c722e44314825917220923eac8b90fa921b645c8892907b228441e47a991421ea23d6c8af0f59217645788ac8ff322bc3fc482d917e20b241dc8bf10751fde45f87f6902b232c42e412591960492403c8cb100d0fa640a83e890d7205444d4869902a223a415c81510551e8643687a08f2f21b43cb456d916e15b23bfc8b70efd219e45b8898901f22dc407479f916e1e7a2b6c87d0ad92196441856c90c721fc2b6450990d61422430c8670a11217e434850890bb218c284482d90ca142225bc861096d1eb642e84b68f13217c25b43e9905a0fa2092c7ad0249001e3c480068f071e0c00352ad8e4205b4956533f8b6e07760dc81dc8ab7151c2ad533b8292062e2a6818aa66f138c8f753358d3a04b417f82dc8ed7152c3b553338db2426a927c543249d46ae2a991aaa433071490c519b8aa6466a8a5c1c32295225e0e08896a2ff070c8bf50eb8b5a43aa87dc1c521f5) (ReplayFast.packedGroup 6 0x29766118a5d15f22bec60f929510b230c45754a5d82ca4d9c52e4c23a73e300c29b8c23186b2be46068ae8984714dc0a19411277248fc62f4c13835606b429b8a5915ea059486786a515e6315c2a092371846304c9e387c9233a05f405a8c38982706ac57a8af318ae31649928c3e95e7059452bc4dd18312036464886e8a8f1f0c406413d988e2fd42a3813d18251ede0388156827b1edc1888c4f027a069c6288a56827b1edc1888c4f23da2bca09bc13d001a04da3dbcc35034e0c3c5c78a4b00e21edc84b4c3586221d8ca364c17891221643fe82e698272fd46098c1121762bcc0d38a57028e14dc95f87b1233a4b5461b4c1397ea305c46584b5028e46646094c27a872055a60bc537062a2e3c61a942f00e2297e61381568a8f151c6238bf5182e30f49928c5d189a069c52f8c51861e2e3c038938c989b314ca358afa987b14dc61e8c11189e310e0a39098987b30d40a38bf0986b14dc61a4c1797ea151c61e8311182d30f6a2c8c52982f2fd46238c170a8d30eea2c8afa982f14dc1d7932b182e051c61ad2bf184f490443991ee8a8f151c6028c4728f1303e3c387d9210d30360a3923e8a8f311c29b881117ea30341888c0f186a314462f85470de64bb41c187770ef6309c38a866102d6310c8f7853708ea21bc40a8421187930d6a378c4f18a6307c976947b10b130c63e28e82981b311c6068bf4982b059497c4c0d986251dca378c5b181a3052607cc0f18a930c6a388c5118a651cc8da8c2090cb19544324c0f989a303c62b4c0d828e3032607d09721aa307a606d35711963142408c81117f9214646287c3113520465fa881110a230340d681ab181e30c4a408ae69867194478a4c31a49a309626e85410a6e050c52590cf0d4a48dc1888c2518764f1c6188c330f9530366079325035606b452f8afb219e30d43598c5c90a32fd44088c0f035606b4606854b23ce2be4428924d86222bda8f3c143289a059426e8c0f0622306462d50cf8286059426e853726321224427885921da1f148f38188981b13745fa8c0d15f22bec94a947315d530ce9209252981b2fd40a181650a9a137429b8c0d14ba433c62f86f307061ddc3bd87150c9e493461980730baa05643d787b10f6a43b48ce889f031205f40778680a49b14dc23a8c3d08ae02d4621817d0842311640a87ba94bb4a0452e4c0d828613745fa8c0d0622316c6128c2da5623a0a607cc0f1859310629b920f28fd303e0d581ad187e293457485410a6e303c9268aea981f051ca3a9236949b13742a0853702ca050c52690bb181e302c039931902b21a9492092370f965112526ca4d0dc2424c95787c9149e434c9e29236987f13742a08537035630fc5748afb28b22bdc36c92f1254e05ac352923715d530fe0d68143188231140a1816509ba14dc9788c0f181601cc3599318981f050c0b292ef08ae05f461f8c0ea5e314dc8c2d20f279d31169c38a4c9883050c26e85410a6e296c61a8c13187630c4039931902b21a943d7923721da4cec6124c3b82ca30ec22b80b526ca310261fc0d3230930d60a1816509ba14dc0d6945925e230fc0be88af07961eec61a90ed08ae31140c44a5b835a296ca2c8a5ea77313748da93b8a823293452f91b528ca293a616c1ab035a30b49cfd39f26ce504285dd3cf2176509aa08d35715f14d9e60290cf828605948678c1f268203b49b3539fa6ae2972616c1ab035a30b491e8a2315f219cc32480c9273e2bba91ec4dd0a6e05940a1923d256205f291ec165282202d4977923d1879504652e923d149930b629b81ab035a30346168af7230f304ca328c24985b06ac0d68c2d076e0ecc18a8b8f230e0a74822518789ba4edc52e4c2d909e216487687c5185a3a0c57c933b182930b65759455181130363398c0d18b6296c32480c9273e30ea606c673236a317c32492f10192504461f481190222ff2057c0b5015e0f3c41580069023311c5fa9187181a20449929483034e0c3c5c79485189e314c2eb944125be1acc6165485a12e232c43984b52482055c038919914b5520e5fa8811181a4c948c3946da8da2bcc6278c532903050ca26546da12e232c438814321a64b7c57b4c0da30e2044623946d17ea30345ff547fa79e2932606d0970a6e21c486984890d4a21cc920883b034e056c0a392ef181a22b2a36cbf5036203aca368c11189e50bc9c3c6d9270d51b6075946d17e94c062ce8758a30f20445fa83110a6e461c0d3947f1822051c98094758d4a46f2980cc1128fa314c29b867328ea3084926c16b249a4c02a3aca570e560d4c0b9837d28ea0d242b98c37019202d48448ed0a8ff456c5f84c0d8a0a05ac60483530eb218849778433181951f61c2932aa8eb1cac1a9817306fa0d2c8818758a30f14dc0d8947515e630440b291872676424c61091b518a551d6075946c9023311ca3a881117f949d64428067000d20464088c5124ea313aa3dc7c51d063082408d09710e2434c40892df18b551de6289357189d51d65fe947728e951e638b8c1ca8ef0c445fa5475988e51c45ff547382d63062a38d46f22b63052a37d08f10e2204686993b686ef20441bb546da85e232aa35c53702ca467c84754699d06519e863908ea8cb0dbc45c5463a73a10faa30d325180d517e04e823aa5970154965545d878e149a9dcc143062a51745c78c1500e2)))) (q (q (ReplayFast.packedGroup 6 0x403c8398c5d1e19545630d8238a45f48bca8582cf24ce12fc993835318fd54362a1872524e21b1ca868756a45f48bc99593250639520e2988fbb23de3e54438824f290548be29894a509c2542c93386d51fa647bc17688731f3e2174100922f0dfd544e1a983572a262fca7f1c1f51fc5544e1ab932524ce12fc993950b059e543c608551189c2175c98ed31d23dd543e2989467a8ce484aa52d32526560d4ca858c6f26560b3c641548d99ce30ec7fb503f842a0742818d4a51645408e6b482cf1a39401e0a38ff789c652327f5cfeb1fee40fc12190069fef091c1258ff69fd740c481182511fd554262988948aa0b12fc753950924e20064a82549d92ae257ca4e89729297252c49e8941293b1384a4e550d897e531c90e85a72a11542e1a993250d3e3f0aa84c021004649c2a83c5a903a53a9e007801124e106162e48ea682f705ec27e8184aa0b04cc01283c3092d540e27091eeaa03150c31d86c70ead53fe21e84f923dd53f63bc877b0de248a2a7dc38502e153e629691eea9ef00fca7ac0990189424605a908f10e220ec8ce8531212153ce04e80c4a9e311b4a77c44b0d2953b60e081bf044d53ae020849ca9d30e9c7e654e78082011424b54e58afa160433554e38aee003c2c381330d964882a70c5710cd5537e0f386f10b921df28e2c75d238a1d6aa6ed24129ad0bde0dc81bd05ed536e29791eea2f702d429d8fb2880713a42ea807302be45ec20153d18f9202d429d93d0a9b313ac29f8564a9af13a40ad54d58a0610e2a69c85d24a9532e275853f29921a7484494caa9a3169436554c7a43a531c91054cf87661592350d0a50eb91a7e16d86a10d3e1ddaa66c1730361532e36585ab092d5326910921d0256531e0218132a98b1444289834aa4e71bfc93987648d37157c34d54c380120312a60c5cd03cd4dde05a80f69c3315240a386d909d20f8403993771c3248caa5fc613084952f601d803f092d4d162ea908082e352a40b85211a68a06728e2c725238a4842615c59d044d05c661594a9034606840a78170a97749c43bd407b80fe01ec0124c5d807a3172a5cc09901c546ce39891b2a96f177ca5ac8690fb552ce0f38226a963069c1be83b8a66705cc0d05197a666465c84754afa28e076aa56c57f0d9d52ae36c8c12a3d71b848f554a982de052c0cf54a78d6e47029a8c52b26a152961678b36a9470df40d054a18296492aa4fc6ff117a1d1a057c0b1015d52760a3948ca937177c03c94998f2e2232a4bd48b292b04dca49c3b31e85524696f90d3291f21c4847548d8a624ac69589212a91704dc7ba5489889611c2a43c03301895216210843ca90746740c2548185ba0d22a3fd2df21a622ac42c87610d6651ee2749398a4d349a42195477816a0f2c7664c4d89d21acc29b8c4ca8eb1a9494c54738c7e1d72a08c4db252d2016a088805267551c63958348a8df14843bc546d82ea0b7261dc1471875510e93387250dda1d6ca21875ca6c31a8416e5345829e4d8289ac42107c244d242ac421268a215293bc2cf06de49dca0854658d9a3e12a31d3bb0aca48b625f84c12459308e61182e6a777144c2888385277651861c28776a8ab04dc7a1544d8baa3f62a23c537028e46f2a22c165106d510631f8758a87318a4a17c71d0e854dde274807326ed50460a49410a34310942934805a34220120c8d463032150461b7925ca81b14bc60953d790be23129e2c53523794ee6074845f01bd4e7e26e9472a71b18c43a1485790ae4272609c6b118254e1e31f8288a6034c049c6938720494e36121824f1de94e1e1248efca6033fe49808feca6cf090c1289032a6cb092c8215301848a3ba2978c12702a94b5602092cd8b5a076295bd2b715fa0dcc63052b786e20dd457f52af98de320c1b78b0ea55b002c00d8138a49b18fc14052098286482441b523f80860f7291ed2730e05479e27d91eea39b14cc2444409882e102426945c18b8216fc269518789ba435627484e31be542ee2d686cea133167c9804fcb8376090c0e54c5fa0de4174171900c986f30dc7e5480d901a47ba62ec5a904f6076262dc14702b531661e5884298af312c8c54c5586ea31a2628c6b1189f1c5c9668766989b1b5c9534c478dae1b646904c4189d221749208703096a056a61fc00b047530f6395875d186a0d3261dc1431645303629a8c0c9873024c1144c379f7a0b8c7c64c3584d20582618c09d288d3096156828898471ff445a485790ae1fea60ac4f10ac9304e949928c95f3051c404c2cf06e21b8495b880905e91fa63f487f095e305ac29e818094bb3afc74380f31e39288e29884e12819254629893fe917f0da40a488bf073d04f609e8bfc90230dd4924413d97ea04f40d581ad0a6e204426e8c1314ba118c4a8831115e22bdc5118aed00e61acc9c5848895e31374a308c250d66305252dc6d7149b050c9564953a4824afa4a8c46309ba06ac0d6853708ba25445118aed15de2bc403993d692a325440d68a4c92a3118c2a084dd035606b44a8895315d22bb40a3915115dd254e29b81651882433c35292370d66461a4a8c54103561be42798c3b14b6433c35292d1075e0ecc99587590eb625444a9863b0abd29765fa853714ba308c1888c3115f22bdc60f87170d5e4732618c4dd182a300c3578c04984714dc91e8c3494bb308c52e83111805) (ReplayFast.packedGroup 6 0x493aad8c72106ce4deaad7d0e3089244642e384630cd549ae29e926aa8b351648ea55ad8ca253543b451b78e2e0db48db55ab8de21bb491491f70ef144e623d9138889b438c2e3844d0cd5114629380a508a156a660c85071839569e2109374ab4b0d8c4ad55a389c613744fe55a18d661ac4501559f89d614fc90e559d817623aa39bc7370a4d3f9633484549d6714943ae4ead92f63a8e328898a90fb3a8c759887d1fca07dc756559b86e61d9c0c5c4b503155666008801f01950cfe19f8526ab2f105414055958e561d7280ac31503ad3b3605a8ecc9ffb1cac2934eb39d463acc7fe81ed202940462959011212d564e10b957aab2305ac3a3558f89de125aac6c0bb02f5562e12e8646ab1314dc8c45587939e0f2c4e9558593f627b41e58a04a3331b5c8cc4877aa3a190c30887748e8b46748e992e90e8921561f0853b09ce0f2c4218877109e442442a53e98a7e125a731c0b3016a2bba72dc5e727d11d1e26e92f88e7f1cfc27d87469ca3398c7288e5aab0719446cc55818012002c0744987930e26242c44e45846e08e40058e44aaff07140e1834c986b027461a556f8d461622415c04d1055208e0dc88229ceb01540414e598af208ea61ec34d013a30f270dcb8f1cb239a40f581f103e6395470d956f1ce939461218e509d4f00f47534e458ae20752721ce451c8555f604e82369c8b391c1218e44aaf7168cabcc03d03a955d62e181e09c47388caba8e50aaef07e41278b8eaaeb093c73155738b860c0c0f0557184aa39e272fce691c6a091472f556f8b46087401b81d4aacf0844ab3556d8af2191aa91c2452a4555ae20d8086aad3170c0f247818b2a1e02ab3c5c300aa0792ab2c6090459251e0a18946aac7194465c55618b920782aafc05b03bd55763028634aab70db41ba8c62aab301540f1555780aa077aaaac0552aa7170c0f1450b8a2e142ca3950b7a16e1db2aa8c36d06d60d9c58a55438096550aaa7c0930459077602581dcaa9b1834116554b8cf255262da85deaa8f0134aa1554597262e941b98aceaa8716e40ed55418aa2154c341866caa7f1834a98553d809a16dc0ed55378c3654daa9dc0a30cdd54e62f8846caa6f172433855358bbe54ce43487e4aa63024ca90d521054154be2e48896aa5b13d4044552b848654a60149086aa4f185412e914a912b225431a54b78b6a52daa91c0912a4552de2c894b7005b00b4843552588224412a91c60d054a54863f4822ca22301342db882b854a44440ed479990561e62a8fc091045927be4f889ef004953d601980ff29e954763078642aa3713bc2a186c32439543624490cd253d54162ce85a50e254c2626f94daa4e7016ca6f502f82a20e040d381a291a719444688765094a12c48f793e50871234646888d31092486c21c84a323dd401629891f123dd253e77e8ff904aa410a20ac239047e027414440398072168420a83d8927b18542d482630c8d24e6130892b807a032a44cc6d724e50d1ea89892b205e499c39283470eb616042ba86f1264a226449e834720b924ae49c894f068e499c378932b055a0ad4a8b892a929f253c0e18347037e003c00e9004929f070c1a381c5068a4cac99282b3077206b44a749399272070c1a381c5037e24f47829059801e00740655005818a09fa755c5430266125a495c347127a07140df892b200a3aac0e081c503de4062755c1c520b13a962d385ab0eb13a8e75281f903e607f47514ea59d4a07ec0f78eaa9fc74c248224ea59fc63a92984d00d049e3c2a817d4970a864c22654ca71016a32a2782d005205e0924782549daa364032a21c1211f994bde3ac85430d9d48be91792f71dea092c77452f7849a5432917cf09201609248194ea78b5207524bfc3252069252e3d5887a927b544c49e4941816a03f249ec3470e4a1de499594430eba183c49e81c3245e499a49ec34724ce1c943bc875d0c1e4caca21922f068e4caca219267097e1c943bc875d0c1e039c753932525ee0b341a2893d037e00744a580c504fe0ab418e493d927a0b3c4a0494b859a0d1c1a292670e4a1de43ae860f2656510c97b932512960acc1dc81ad245e253ea4e897e9297499c3928779068e1d7430784bf2656510c07395210e4a1de41a3875d0c1e4caca219267264a0ee40d6922f1296253a97bc2cd068e499c26284bf0e4a1de4995855304824bdca8994430eba039c30795051d4e5474a8f95218d0e191aa8fc2412602027c065551d8e4a1de41a3875d0c1e070c11e801f2611546e7858249206954662d681d2aa2f42642fd55138a86525aa86c2551fd9542e01e81d0a6130d1c93384bf0e4a1de499594430eba039c98452f7868e1c943bc92f70691541630785a91d4e0762917c4bf0e4a150c073922e868f0ecc1a340e78a861b1c073921ca94b1ec4a41d19d02f548bea86801f2a0940f60b592f8a023431c0c0498d931a263c8fb500190b21ff41744ff39fe6404412390009f0b0b8c7c25037a0063bbc1299012a01f3f6c1268fac9e1b0c947d64347876248bca8994a52a16499c25f932706a60d5c26287250ef24c942a994970a8640dc1a38f0d19ca13a48074347a1ee186c1a385269e1b3c34192902d1fea0b8c128903d0ea240ea81bc543097e06fca7381d90ae215d4a86500f931a263ca868f430ae21e3ca414f0da06e41341218247048a)) (q (ReplayFast.packedGroup 6 0x467498256e7a5fe5934b72c1432dc705948c856e18d7e4faab6fc1f12a855b7627091b109c221cc92092f4adb707140e18344a43f0a2c90f56d9a31e31dab6bc36125115b562888776ada721c48ce8950ada3169c2d2921c909b21343e88188ad9f483497a5291a5221d0a628d69d18a2325ab66c2af17e95b2e2ea85db178d5b262bc8644a17b050c85e8188ad8f0144012537b87424c2c0c051e7a3ce4deab3ad67514e95b1627c8180ad874654638429b85362e8ab60c53b01760602b5fccb901a629d2b5ed19518d55aee1b29004ad730a7c1d056b7a5c20e9214ac29507495ab6a5e80c48e7b10bcb32873cabab18a429e80b503021f043e2883d118e57529d7c42108634ebc2184e0185320e92628d6ad18a25a740a191d911963832628d6ad29b23804b5694d909d231440a193c5198938068ec91ed1c0131461b68c50ad6b14d48fe56b3843243f2b58c4fd23dd5ab6b5696af87325a9ab56c3990df24b6e976831a914b4b6c45256aba5b622d29cbc4a7272d59de1fe829f2ced5aa622384d2a2b3125c8ac9220ad4f0d6c7e656a58a721d0c281842ead474a440c056a19f763a840fb8f94a83b034c210941d03014f861ef93e0ad3f0a7c530569d82ca050cb4dc4e925655a669768c70ad2f14ec05a829f03024c2c1d256958f8a21321fec5d509ca21741fe84b124a95a4e1458694ad2301ac9a5568f85360e92b46c0b527624a7a1d1c29907455a2e36b9510917f138445f4bad975a175c69f40b7884202dab44c6f5263d5a1e14f8cc6abb7034c21095daa2df09848b7568585322e72b41c6f307125012b40c6d9293d4e3629c938cacff21f45c755dbabb6063ab3ec61f084959ee14f83a4acf3034c21085390a9a05b41b2871d031a599c3e484ad105959de40d83a4a29f13ac8a753d587f21eb28e1c4eb297a58a2382d0c92c5e470a1fec85d10661c149ea83fcaceb0a7c668567390360e8ab38c625269559be1b68c86816f02dc3168432accf1534b33566d895220b2b35d1f70ee959a63798774accf108406995dd031212a441687c8accb0f24b31c6a52b3d598627480730baa057c8b986fcacbf090c80645f98b3a17e2b2ec36d06d234823eec82300961f72b2dccc7052a2ffab2cccc705362e72b2bc36d19991bc6378877cacab0da463556538f0e1f8ab28c42122122054254920a9a5f5944697836d1ad959461b283731b5d593e2258122ac9b3244b25c36518fd59262b8863d047e0a0ab23c63d0b5a0a0ab22c03d2bf550562b79414ac8715d42c286caac831ac43598dfaac7f17340f256198ade586237bc57d0b0a1bdc81c47378b0a16041e38736a54f15d42be85f89fcb15f41e28581078e3f9226dc4db254d58f604c805101bd4f9e02293e6ac771a143ba563980e63a82b1bc04103ad251e0388946ac6b106c3005633808257fab18c12b05bd58be37a86ef214958b6882959eac57077c0f0805f0b9958a6275914f0da64fa261ec72b1879589e054823e87df0fbc89c56258c2a08f2b11c37518d5588668f830f17c9587eb0f837306de3482b0fcd6d06ea33929a3c40f268d58762d481d6ac37185432156198af2190ab0bc143253158562b8857f0d955816069843aa9a35814a68561382861b5c94c561180a2020a9a4c3832691583e213881487bb16ac01f83dcac1b1c7438b8d70ac171bcc3bd44bb8976149ab04c69d2bc5581e2d285a7093958162b9857f0c85371e26d84e51b8d580e468876aac031ac49cc55ff8b520762afec233069557ee2d681d6abf333341b98c7e98a31b5c62855f7875e3f32afac7250eb957ce2a883eb227157c61bf90c2abdf34140398a86abdb33740398a78abd743148fe55e983924032af3c2431f29579631880b708654e6627091ef10e621749209398a7bb4f7420e523f8b4e48faaf1c5ad0d95578622a83eb08e5439e2a9873121ce0d2aa56c1c91f2949762b894aca25f44bc92e449589da1252aefc52d266d2af60398abc917b22f437e55b986d20d946755551aaa256e459d55dd8842034c0c495dba73a10eaaecc29b052a2e3a8ecc36d23b2189e87691e90c4d575e0b683650f9d57563a1940189f65002ae9c2df0619574637a83f121c5218e358873f8c521cfa313c36d26f6141c41b46238c4e188c43155cf86ce57368c695b0ab9713a4381494789d2251aae4c42107c256f22f5c5e30bd648a28e6c6b10d663692828c23d0ae2076281cc3c508fa134a2adc52d0ab540ae05f80c10049011e10d840f008d3c5e78b82e31e0d3fce7f9902b04a2090c81c502ba0a2092c8155001a0024732ae3c5710af217faae2d50703a616b43ab55c39d6e07f483055b986ca56e2ae0c0510066021aadfc4750a6620b237ec6fd094a1c12242c53309b617541e584850e09248e4918927004956f636b87210ca24f02addc6290baa10841f0878c98b314cc62c55b986c60d9c593511183e644429e2c6b7278950e629c9438a4ef05b493b543589d250d28f1c14923c5471e26c91c6ab6f13a4a14558b8c2a562aa8fc2452a3d54ae01a8082a6cb07dca9543e984864d92092c47902490efe1df83e8a37305948dc55b58e2e4792ad9c05325e124e604e8938a07f00dc81f53cd814608da9dbc1512799072e26e93b6836f06dc0e5513f838644fa87ac1c521e94fa627593e8a8c706aca31524f89da) (q (ReplayFast.packedGroup 6 0x48a2bbfc6790cf6420abbcc00b2ef15df60948178aef71944bae536982ca4da499b577981463ba2bbbc53b0a7a377298ec4e126395dd66888d5923ae37baa06c6d916162c44a068afe9297252c07c428d973a0a345ff561dac3a0a140e85773806e5dc62d181d6aedf120423d813aa6db1d549b6529d8a86540494e8756aedb48bc1438b8eaed7012401380ed00f15da62c78823079e20943ef5767843e020abb2c0a3047d5d8e96f976190b251463e2817a979f0144042800b01c5253e4a78bce894f1144a284401894e12cc20051cb8e2e14f48e5889aaebf2ffc97f8ae68c3b187411e48c983923e323e7c71706da05943e783a1096a2322baed10923d210f2badc53511715d668ce8e82aeaf1eec74157558cc24fcaba9c6d12b1e1b2aba8c25f03a15d3e0fc802cae9b01541018088929f5d344a7824f1e115d3612a82511df92f3e8058bcf129d5d2e2e69422ae931c9490342f98dc20be2ba3c61d04714f8e88490ed27c5228e44e88a32212486c99b91b109f2128c21c572d8a9214b49fc5303a60642a2b8cc5430e4a1d5ab58c1290265589e23d847f0da112a61cc8c50886f12a421b882ca7131bcc3be443d887e10f42589388a4db4f7c437972d2c4d06360c7818d096612d42828507088249b43b654ffae3253fc43796b0a8371084069853b016a05940c4884d0f921f3441d87a928355d1639887748bff1c342cf94150bfd5d0e006800b0666097c11e857f05bd5d0619e866eae7f098caff55c989de0c6a8c6c5430d8648da8c0c36b231a56d2417c46914962fe40649262890b30042428c0717f211945fb882f08be2fea417c4e50dae152cae483e10f5a2fcc8c0813f02860d848518ae6890b30045fc8485180a466c39294d908ca13a425f8bfd17ee1dd422f85d50796193c5fd93f707c220ba242cc01090a53645fe448597f21abc242846517ed5cf639c930ca57b0a7c95e9336ae7718548a5540d89c25032b95c36d2e555cbe2f685e524515cae8f490ed2e555ac60c7818d094e5ac29efd10921da4f7aa7fc7cd29fe2124251843eac4f4cdc8d884f92e5d221606990ed22125c641b088850ef513f6b8c886f09f9255e1888956ab73525c18d5551ab7255429f5c6ef27d5371e2708dc698b3136462c55c181fe570230fc61f2c4d4b3e96892cea5a75174969415d89ce0572a86c5372a19538e01094e28e8b14f43a251b78a5e46dab9cc1472565454626e9150a633137498c422f837608ba267c4cf0ef55cde2f28712ae6b1a74368559b82da47a487687212b355cce35b8d60ae630db43289724ae53034c65b571b8b9245f2b02c1492e354e761b68cc489fb034cb9491b109fa13e4251818d273a5812b97c4a710995cb627e9336909b034c426843c910b193c442572b831a063c28384aeae534cdcb8c886eae4f140442d48c99192205ab92d0ed23d21da43b5850703153ba6142961d04fd2f3e1298ee8947f28fc0398bceae474b54b19875eae4301cc5e9571f8e2e1d0aad6c76b096256b2b8ec6e70e2617cc18b571b8dc242e2b8cd10921da034c0c7818d26a712cc9a9571789c6536a8f3c4e123cd5c5601e916eae270a7c640545d88fa5172aebc1432bad5c461b28c7cae1f1f5c016570d8b8e19aab85c5d50cf95c267fa9013049a3bba8c5c52f2315431629794db218a1d0ab6cc3652db15c1e3158742ae0b0a4c14c8b8ea7bf034c442d3df096610fa353c6a711095c0e37983830ef55c0621093e381a64f8aa7fc7cd21da212443794fea4f71d743ad863b0d9d1bf635992df24f61bf29e5c3f109a5460632893cb241545ce2e8867c9b13003c010813298a35c046288469230236246ca8d931b1a1b5c274917325e9365629d84e925f93626b80846523023222628c14318a211940b291810e4a466cb7394d9097e0d8422f8775106e193c3e487cb0f9a434c92088491b2a4afc6c44d9589d232249fb8c591b295c068c092ff19215bfe35294488f5b44d4328842107c2211c9e084ff0f595bf6910849d09da4412ad5d5ab0eed5bee7ca81eb1f3d5bb68ee9655adda0e7ab26c04102754ae61e589f2a303460495c96552c9a59be0b284e524115936234966f0baa0594272814325060a2c97a8c410f6a1d843e587bf106a22d40c4817b2c9a4952b37c36d19a5460695c91812cae5b9290fc143232146062ae887b104221cc9208871233a21bc876853102ca050c8c0921f031142b68d585f9215a1d5ab26c0cf015a12c4091806508014ae6b3792b918a24bb4b2696e4a5734ae4b37c6f906354ae63798c510e4a1ddc1b092b8ac9b59bcb2656f984aa3eda8b9d17324a9479e45491e711655bde4379320a81721ac3f25409856e4e1a369c4970da6488290fc0cf00ca487a9ead409103d4ca636b93290e0613eca0553298dae4ca2313c04103a115360a184e50a9a1b5c313836d217222a43d7883709fe1c0c8c093d50f954fbe35293eea43f487c1d256f582920da40c751e7a3d2486c8f356f3838a070418656f18246033c21d56ef873e1b5c8ee96ed90325bae8ce92e8916f22dc1cf56d986d23182adcc36d2b715956b2a84650df25b6496d91d92dd55b66b2a84652db159be1b083652dce59bab75c4e902ca4bd43d8919d02fe14ec6e056e7a33612fc9335655adce4bfc27496552dd305949045655acaa4bb4b2b5305994e) (ReplayFast.packedGroup 6 0x3e9c7d2882900560fec1e884830276006c8ba4829905222347cb582b8b46512a7cbc1e90402086c7cb8fa70b6e0fec33d85deb05360747c498278432608ac12c0ff2779608e1209821806e0742c0fc21f0581014e0298082ad9316dc02696c8a2470264891581d84963eb2c0dc82510d20f3c31685deb03316dcb64500f843e0c827e3cfc71f5a09247ca412f866a04ba7d1cfa304923e327e3d00f1f8e60441209818a26716b489958198426541ac0bc7512c2a192ac0ac21321f1403ec08900f0b5244cac09c2410082084c0e84fc79f8e09347d14ed7b0263b5c1218ed2b027093c1228f88b023602cc07cee31f7609147d6580d8afe192a245c78f259a1b44ba9848b29cd602e12080c8b0136024129824d1f4160267d482451f6d5b1676c8ee1048e3b5a9f1c0d302ca02cc14980f90f461e949f1919d2d89375e21d8dd6b00f375c077937488031004929580585322f62c01d0f9093560062779220afff06a48f054dd828e5372bfed67302ad5c961b69724887b1f4446a87cd1092034c328843ca85b166c1e8942d036d5fee02d80e2a4eb01b493a57f3afe63162a75c04529d55fe61ab9472afef14dc1b288b8abcb1084af252d98dce4b62a81c019003e038a627c6af0dae313aa1dd43b2a055fd62a184990d86546c3ab804328555fce427910927ed5fc637393a0afdf06b487057ed828605941b690b89c9339243a157eb821a06929c6d6c10a0e4e32b00c53d2c015fa63898e5b062d5f9e29b8488a6b3214c2839358afcb0e94a37d2e102ad22d645588b3116a46748b8882128dd5c061e483fea8df05ecbe68156a6374c6c0bd44cfa8de133aa86c4dd2a1950ce05a97010f4650cabf1c6bf0e5642241a457e180260312befc3c9272105f629b817cafbb0d543ad57dba58605eabecc1ab264d5f5e37393a6988b152c29b847502d6200c3908c44afab150c29351b782ca46dabe9c4a523dd5f460b2836d03021eec87691e9284a12d49af56b58b8217f24a5c94b266d217e38e84750d5e217c46296b4a83b059405a941caf9f5c043dd57cd81e60e92be5c6171cb5186630c8424ace74904b3957c98b421c4abccc56f0b7a1b44389573d889619b2b1bc5ad2c6d5b5637396d521c15cce0b9873107160d2ab86c5b90c1a5e62441d0f10fce43bc2b58882ad93076ca9985dcac830db40a195daa6071084981843aa63b1b5c98e46f183c2558437853678c7e5ed298cc38b26554c36980827f17e94b7603b938a847b43dc30a9161047947368f8908ea3131ac4a3d515f81360312865d7331ae5412e0e281c3069d412614f8a72a08f0294071500ba0162e2435b8b74a0171ac43598b769ff33b640768e9c9fd35b6457e836315fd383e823904b0cea4122603cc071f1537e61268fe89b6f15bcb644c079f42092476c4bffa39a36dc35b8da297fb590470786b71bf12fee19282ed18c12fe626986172e192fde30b844308492fc61b681650e2e477425a9190928f02d4761482f890a2ffa2dfc5d7128d12164178bf5090a16fc0d48ae717f246245fb8bf097f314ec5fc4bf791725e541b28c0725da2fca2dfc82f149616fc5fb807302ae1ec48ce817b016a2fe2528c3e10a92139c23a85372632056435287af0f6a216c41a86d525ba174438945bf88c616fa417c485035a06ac5258ae7028620bc24281ab15ce05940a181ad1496139c03990cb17f120be5fb846308ae30045fd941b17f113de0a38c5b0f5e1ec442d919d0a0213dc0bf45bf97f230045fa8a4b058e0a7c5284485905e2fe460085bf180612145258ff9180a1504a6c8c1517fa2fdc2ea8073238d3fe6600973d17f116fe6008bf923aa4c346024407a5da5d1ca8a877487b716fc2e0840707b613bc3004fed8bfa17ec375915e87d33fb49b383e920493fb67fc900b048e3fb2625c0dd205d307e35793431896307a10bc2170f8d5f1ea938758abfb0dfc1a35131804a44c4afe57c58aa60e0c37984d30a3a1dda0c8c3e101a606428a3c53702fd077601481dd228e421a899c21322655f0e135903e86330c64b15563b8b2e095401654a38356528a934c5412c7520fe29e80b52e3e23143e1883f24d15f0688491e9241612c43b257078a7a5c1abdfc035027542d638e90b4af7b0d9c1cf57bb8dc20dacb7657b980c2078abdbd695242558ee39286e72c7647e43ab53d58a5e138c9ea925aaf6b1cac1aa875caf6714fc8749628ae5b53e4b96886eaf630a8c3f987852a8d44b68968882af5f1b9c3bd5607ac0e127491084ed27852ab62e18896947f28fc03b80711559553e304954eaf5b18042cf93350d3a17ec2e084ed0d9d5eae1208646af53130418481e4af4f046c064431986120c62899c26b03a5079689981e500be134abd2c0130016021abd1cf8d1f6207ac7cd57a19e923d9c1718f72af3f004c0058082af3b19dcaae44178e22105c300579b8fca1fb4bccc1db000a08b2bcbc151271214940d2579586da22e2929c4e724a55e4e1c28346af230144a5c578f82de067291dc6290a7a1c5c89a923b10894e2e9c58c58af1b4e2c0e55701a21243b40b29700a75f14ecacf83c9275e05ea786cfd31e1a3f0abc5c3a70635405e0f681f7202d5e2675c83fb20cd5e1e1f6841caf0b13d427984728e0f167c38386caaf07005400d80e2af0306142e480e529ca19b4335914d0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x5b44b680110046007c00c89ef028650c43e485370f7946fe35b91beb13b1c8438e8a1eb1370d9cc45585593c6606c4cc5831b0aa051cc185855933e238cc2a899ab06305ac0088023003e0064c0a8a6d306227bac4bc541273f13cc98b5039a0724e7ac48c0711d71622e39086510ed14e7e8c7988b273e625cc4c872131224cb4c41589987862814a8d8a1eb1070f0cc41589789ba200c3df919d248221c462d908f2f7a625650889ad02a26202bdec803233a2064bde588ba73e0f0c0088023003e0064494892306ce546c4898803233a4f5640c839ea73f4e7c9ea9759122621c4c44908f122d4f5638e855531224f540a8987b12e14f5629e988b24724f54508589189e66224c368a0523b6267a81cc39906461b9c81c918f3122249cbac8871211e245cc389889027e605448958918aa60f0c00880230e4a546c89181350a82623e0d98f42b107283ca8d89fca07340e4c4798833122200c29b919d311621c41c690972656283ac49c38d26556246c47903909ba200c8ce887129b625d2c47c6e730e204fcc0a9038b10740e426e9882b11b490462d5039a07225c2c45d467134540e637384ef0aa640e41e1951b07320c8c008802302660d6c24b85111f9a065c3bb588987860044011988782664fa2c42c4e93107496c9708c5ab1031bacc38587f8e565172c3ec4dd183961ee27786eb207161e697693a72ed151762aa817328b961de1a9872b078600442c280230aea1d6c09993e90d9d61d6a3198738e4a448ac38c54f09e640e2bb9c21d2ee54c560d39314b0db1bac9e8c55502a240e2813c16527a2509277fc51d0a2e134a77bcef7049e09248134ef79dfe090c77b4eb38a263aca409c72b30d91e0e3c18812b0df01cc4a456cfad9e05eac36d2870eb961ae1359518b0d3150c90e586786a60d44324586582320322435c0bb01662ae23f6c86b0fd90b0e12c82c2b0c713cc38958618a62544425a88cab0bf419c2168f0aa807500c84757358b5a5cd2828c25f06664142c2ec2192bf5616e304951e9cf703bc73d5859aee2615eafd8712a9870264a6194b8b0ab05ac27383cb016a22ba5cbc07100e62e5aa74c3af29d1614e6358af919994cbe99783c32a3561462f98694b09f19447ef532f89de4cba98ac1730e56492c1be835303420d241a593152961486e90d908eb09b47a48ce92e923c9612ebec84c1249561263d88156b08f1b0c3ad439d853e0dacc1e839ca15b1c948565845816a32bac21c7bb0f7e4424920843b29ab12cca6b50d1a1a243a404148b187c21944a6a9382880301cc2ea9255116222cc41a91710801427e0a3909eb04b6094aef5841816a577cc1fd0c702f560f68f491092b5b1944ad6583b819e4a8a981c0d3053e506c2599302831b0db40c653a98c521c5cb8f86512f8222ea21ec7170dae10849d48651087a4f02c1cc6512cda4e0a9ebd3d7287159b6ade843dacda23320c6c651087a034c0c6483f8c5220fac1bc6b1293d60d61b68f98b0671944841c629210560c694f982fa41a494abe7c1652f9e4a7ab20c3e12c8160b61c6960aa6e3034c1f0814326e2494a75fc0b51d7d5d2ea7392cca2434484ba5582b801e3624b145829804600440999628b04b431c94f50b3a1660d3ac0fc2112aa94e9601a93a4b03b0dcc45c581b828e605640197c7a41a4afabb4c0190046055481c48578d6e215c0e554538dce5ebca298776aa6b1c4ca8c887caa67425438954a58aa65584b15851d27e14de62718c5aa65f546c36185431d4a4de298ad3352f8d48c6a958035274547ee29e88b8a38b068c0d084d10a4a5182891c01f004605e4a2e50ef80ee471a7e2c3af068d3ed6a8395190eb13eae038894887ab13b490e922107aa229a7d3c531265d3e96a8c94eb03a13e860d393b69f3314dc45c4f9786c647ea7c8c0b5294a494a528c07314a13e26039938a9f0f05940a192b29e3b1f5c0db4f1ba62a536276fc5430e4a471276ec4a524f13b5635e91f69d3b14ec4a44e9b89ce212e1f084f6842f525c1d794d88277085c09d824d048e6074120884b1f1a3f14c0a8fb090973e5474d8edd109643e274dd44b21fa16bc7c84e9989a60c2cb1f488d8b6e177ca9990ee842f04ec1268247303a09047e6888d1f2a085c76c982b1f69085e109821721fa3b7a743c8670cb122367e6813b049a091cc0e8241111a0fec74c8e8721fa074401b8e7a9d0f084c7434e999f163b4c74c83b10236607a446cfcd02760934123981d111a3a6c7c590fd1db13a6e4468fcd02763a6c126824121fa0744be181d3001239ec2b781e31daa20a60fa8828911b04ecc0e888d00563a7478d821f1d313c6e1098e9d848e3e2c743c2191d39223609d8247303a22342db8f1b0426607444685b7040e3e1a446c13b048e6074743888d1e36084c74dd81d1f293a1e0f48e870276091cc0e90ef1d363c6e7c582011f313a6e1098f949d0f16543ef981b0fc922360f4882902760934123981d0482223474382151da63c6c019811327793a1e1208f8b1db23c7401b9824911b090474c8e9d1cf63a1c01e9122905316dc1fd802b0b2a5da4411862d2a690f460228241246104eec0e8f890276084cc0e8f890482189c798413bb03a3e24310824130125b1401e81d1048260747c4862130125b1401e8fa1259a3eac2c998291d363cc43c785a30b5e) (ReplayFast.packedGroup 6 0xd8c944899e91e314f439c816b016a18a447880c50c8638ba506c183141a11c4509c3c30b0a15d4365959e941b034448fc01109da0f0c48f4a01a3a2217a4d3c3c30022247e0118eaa90bf03440c1891f141a217c2958a00923f0344278818312da259c42f8a0109ba118c50988032fee1eec3df891f23d2490462d89a727a21bccc4d8a1c90bf217cc448a0c93ef14f4485ce830f8a231c8fe485f8022008c09984ed0786125c24d85290a861a9484795eb143510ee95c89fc81a30344235818301a20f0c008802310be621c485843b130627dc2ea89eb26ae278a4fbc9f71406200c98787be93ef4d5c4b8490b8a9e0c8c2a0872522464534c4495b891e31c742a4842127ad10ee4f38a1309ca62244ff843b13e9236e8ca8c6c90bf03444bd81831306259c42f927f231e24a242fc96701a2217a46cc1a929b2561242fc5810afa199c0c192a712da217c0c192a7002200644f685d51fb206a447c808500e63aea42fc65110be06a47ef485f8ca24d141b388e9053e57323b3c8db264d11e68098f13049240ea068c967030625b43b3890b08d2034221dc53b086f0f2c24340d182d61524008801f00320314068843713ee23c4210853b11b202d494f8a1b0f761c7440a808500e6385a21bc0d10022007c06283e109ca25ac210853b11b2217c29f84eb262e484c3dd87bf221249049fb843b0c9e033c21b847918b6238a42fc53b084205ac2a4885f016a4a7c3dd87c11c6220f450183cb22f5217e536885f11e523662a783230a821c9489191cf305260c2068cec901a2236493f89fa91b3237423cc53b08ef05acc3740d18022007c062816b07c215241e183bb003223644fb88f1143a108429d80b5253e1c843dd9109102a594421d847708f238bc71286550ca60214068859524ea385a764c16b0c423b244fb88f1084214ecb464ec992d610843108011003e03140b5854913d23b2431f84849d9314ec0b5989d1d9223e450f80b5253e38c43dd4ec98a7605acad888cd233a474c94f874311e527a6210853b2d8202ec9d8490b8ece259c0c1896d13d205ac23488e9121627b4ad888cd233a4a7c4f0490b88d223a40b585490022007c4f080c5084214ec94f80b5283a1eec4858e311d9227aa718c71d1c622052764d1cf305261523b3c96912ce25b44ba84df12d605ac3b3898b09be53e443791092b4e033c9fb864f1d9210dcad293229d9323f426f96ba8ecf53e443791e90e420d9c3b384ab2e59283e81a9045048e41aa484d1cf141d236e25f94e5242919969f492d52b3d10de1c69796830740e44b384370306236c18a8311131224b4332895a832313d41e18011078a17c418a80530839060e76486e70aa610dc0c1903912da4cac9f983610c9e24244ea932528fa268c48b9769028e05b427a819113c93b2681c81831d9224244ea8af90622268a764d50f142110de0c184370e6e3b24a338a109dd7004401181331dd53b260c18ec90e6e0c8c008858500460b7c0998eeb0622568c48489a313fa0b3c60b8f67074e1adc1a38a0e9fdf0b3c7b64eeb8dce154c1e184ef092e14443bb946107065da2484c18312113b2681c818313aa242639b9466886f060c81c83c3086e27542718ec912123fbc4cb837123d6276ca8d8eea9fdf15544ea815130f63baa77bc86f29f13bae4e9852b8a56392e0b58e4a9d9340e421b8183258a275221bc4371d7f0c444ad4e4ba33e425a21bcebf11b623740c1896d0e42138c37083710e6e051c2a4816b23d64cdc437887123d21db421b885b08ea248c0d394e91c953afe0c192c512e927be77b8ffb1fde0914775492387860044011801f0032244ca8d892291b7060c4ba47378a6214f429b98828a13034c75f4183b11225c44b68737207227bc76484210a9e0c8c2a484750a66060c0d581ad11b605ac94f87bb0ac2205438a912283073b24299847512da1cdc21084f30a920044011801f00324c9c0c1892302d61c7428488610f8a214c94f8c5911b61194485418392da40e439b89ef1d920044c448023026a13cc9939463313a14cc23a84210a9216042ba816b0a1221843e2885318b2628c321853309ba210c0b58183085a3e02c51c4631d0627aa764d88913e225b439b903913de1374279890d2fb261b40b589f92e72266a4f7c909139e0c8cc4489d309e661b44cb80230b0a0b840088135003e62ac47380c5016a0b3c7644737a07225b41e189ef0e6e546cc5189d3314e239cc55c46508d2271c42a89d6b14f0f0ca8d89d30a66050c210816d2cce213438a87210c9e4fc44ef58a3a3aa15041e1951b02da061c2a78323035a448c38a8725278e29b429d9666a78f10840b685490a6656fcb3387c9278e23e239bc96731460044c448023026a007c0c3832302f205b42a783c308fa62acc4e8737314e14a4231966711d229b41e58f7ab157061cc54c4f30a9e1b9c1889768b14f15d42c08643003e008c0c3832302f205b423e989d0e6e14a4b3388f311de18a47c058a3b112061cbf7846908ca1444c53989d31466292c53c4f30a9e1b9c9a49768b14b281450c885513d9628e210816d0a924f1c3e487cd2b7e21244ff913513c5627ec4489d2accf050cb3349efa07225b44f7989f02da27e40a1943124021f22c4fc0110046627cc50d4d9026a3d0a4f7d03923aa27bcc4fc9cf035a23aa4f7c3c32a36)) (q (ReplayFast.packedGroup 6 0x44011801913762754476819106a204cc18a892f010601c4748419181f603444dd8983236a28441be83bb11da25b40088581003e15f44a680c3016620349c08191140e199c619419193060644236480daa060eee07d8983077625d4068880d11a2235c4ef97d7135d235e0d491d50aea1604234864312da0f0c2be94630cce286450f846511b23a8c314907891a327eca3189ce901b11a44b685810afa1d8c333896b08d206a48ea85750b02190c8cf897b210626221ddc0fb130625b41dd880d11a2228c8ea846912f6262429c93a891a306a4451c0fb12e9203640681a913e520364ba84f323aa61b44fc923913350eee1dd89fb13060344beb89b289ff254c40d43bb81f603444b6898b077626ec2349889138211944db885513610eeebeb898281f7260c1dd80fb1e7e5f5c4c540fb9e7e03ec1dd896b12da14b421088a311ae1b84b0186e1114614b42a4865109c6051c8f7880d10de13fc42d83e111a1235e3b5895a91471dac1b088d712b60dac45148d78a5a4ccc06784e323de21bc884975d2b4e1944468cf2112d1228e0d389668ed73aac8f043bb92d603444b1898301f60eec3b588fd0dce5394a02836124911dae4bd85810afa199c4c5896d0ca2155c4b683c3078a228c7ef907d023e04642358f1509ea10b48b9841c877723f407d8467074725a426f896b2da653e20c1c4df27ee442477b40fb930603444b688dd030603ec8e883bb0c9e0e8c93689068747193c4b683a30dce4e841b094ff121a249ca4293e52e2d0e8e327896d24da243449389290e2e0e8a1ddc5810b0a15f42ba898707761dac48388d112511dae3b5898b11a31b9cba2476b938a1b9c442886f1ff50eee8e8871711fa13f48f1836d1d7e259a1d1c52d08422344be0876510de5f4a07dc93f11ba155c4b683c3078a11b427a85f1083a01948e8873901f62434491852d09ae47bc05a887b0f5603da07dc3c32a360e8c84b943310de21ec9ef87ab0c9e03dc07d80b3051624244a243a3a86627c20c1c9830b0a008c00f8019126e3cfc0b983a306fa385c39583530692060c16e43a392ce155c23889831406262c2ab8f3f23fa14c499b886f23d20e8c4ad86e106d61daa1d1cf3f0a6225b446e933710f62084438883b10de47a4339855723fa195432992b912b60dac8f283a30a061c7c4b583bb11ae490a95cc96b1306004400f80c511ba155ca9c80b51e21490e9b9858f0b1a10ba501d7d71e7d24de49b893f8aae11c249bc93f12ce034446e92b90a5e5f5c99b8a0310e649041e183c509c64c3c4d681472486494c0af893713da01942f984f508394c3e297933710de47a4ada895aa57326cc9408ffa927f14bc46e80d1127e26cc99b928190e249d68ce8a54927f25b446e852f266e21c4869893f039625c290ac0b31da124fe297933710e64904438883b06fa13bcc36893f2bca4de44cd493f878600442c2802302660b74ac7928706a24de449f51fd836a47828f5c1351d91474606988fca33f19444bd50398ca21b843b24ffb87865c5c84b89c32a3626da79fc0d112c53c86233897a9d93194479f4ebb828e216a755c10d254538c6c1f908e9c4b05cca514c1f85ba0d3a501c01f0032060e07192a281a3060c0688982940306b4a6c45338a6205fa068d1d101a110f6390939481a325d4299843d01a20c8c5008a15311238944ff8c4d143128061e18c1f143a27fa21ec96d01a2280429985810afa10f43339889140a1b5c3288a4d1fbe06ac489443d887a03445008323078600440118e25310e280a21ec96d01a228041e1843d28c62874b4e8912887b05ac1e1843d143b567c4fbc6a513ed10f629e8549140a10f44f84a01983e00442418023026a14cc068896d1402287423289eb10aa27e250ec96d003e00644798a1d28c6249c0708e2f81a63c6250ec96d0b0215f43338a1f141b19447c14a0182d600442418023026a14cc0688183064625b42c0857d1c4a199c5008a1d09e25f64506890c943b4a9c7bf8f830baa19444f64a018646389424185370842287450098a49c4b15042a79874940315042a7832309e21194bec912314021c5439293c69c2f16042c2857d0aea261a50ec5490e4260e2299c5332a1e25d250dd4e907712806c39892893c3193cb81453388d2118c0088019010a007c062853301a2278450081ab11f928060088019010a008ca6c8135140229b48e489e294030f0c79c8ec5079602d447449e1921a278447581ab2c7114ce068854f064625b40c3816d140206b423198290a66448c29485411c2e286c0b69281283a23ca299c715143a1c940b685331c2f27e494089f08a6705b450d85332cce237250eca0d278e286e53689e300e650ca506ca5b13f5280600880233141268e980967e921318fc34a48f19d5a3c8242fc8ef08ca281a068c85f01a2259c47891d11212118cc4289a292134744484491d8a62467a484c91d0de605ac2318a0109da27f4bfb92811212245a500d3d1231e245a48ec46324fe2842478c85f23a20344478846512e923c642f80d112ce0f0c1e28a0111e2247447684f110064ce43df8c4100ca4e4a48ec91d141a281a48ec4f1141a286cbfb927f123a286437993d09437606c6364a0d90064c2cb3d48f190be259c4b680110b02007c2ba816b141a29b44ff829f2b9e28144f8853b016a23c49bd8a0306c2) (q (ReplayFast.packedGroup 6 0x1b263e6818f12da03ec47e86f7073a13440b9884908ca53949118ead0d92276c4e789d72b76271a364c1730df216142ba837d11da1b244758fdc8f9b11a44b680fb11fa05cc37b839d031e007c00c84630f9a24be07194a28f9b004400c8085003e03144e788e72392271a0c7c96d01f623f437b839d125e05cc42494d90f9a063c4c4492f91fa1bdc479c4d1274d0e76268813f02e621240d48197125e4e841e1839d031e1f344d6959f0db251d20c7c4e9078648e49ab818f2cc6267a1cec011003223cc4d58a1f073a0dac50a8463010a38644f5492f835605cc42483c313b6265c36c926b13a651d4acf46f791fa007c00c86f70716495c9c0885b8352038a37bc8fd02e621242aa80fb0df21bdc26a84f109d6216c497924b2146276c4e989df06c2313a497c1a90356239c4ed899713a6271c03981472681216e07d86f911fa155437b84eb073223f40b9884910b603ea486c3bb12e9136642388cf11610eee47e83bb01a213644b148618db23aea26cc0fb003e00640b9837d121a069c49780e3254623ac49780fb10c21362497c8e5121a069c1be80fb0df2007c00c80e32702130424d4929ac86249e099849c9247253c5c7490da3c203ec37c95b911db492c26088e5093523ae2c2802305ba568439583530691228e276849b8786004401181332c86126a430c0fb09c24d4226cd197133d0eee47e8f3f12ce0eec4c5886111ca0eec07d88a309da23ac3b584d891d7155c37c8555036a478437b88e9827e232a451c86111ca228c4b448e58a8661fa451c96d01f64c8443791e9221222c443d882110e6217443891d30dae0eec2c0857d0ce2385c4bd85312e3e572c1d286210ba25a4a430c0fb292225c242dc4d90f9b28149ab8a1e89b316042c2857d0aea261c4b3923912b50eee976873128ba14a407d84e123de21cc9208c5b12b5063e36b9293112503ee07d88fd1306228c279854f031e216c26c87cd0776277a3e6c4d910b6228c4c1896d236a059447288e910c2118c4fd89ed07c257743e648e9a36a1ce48ea8541246e62640d686a5219e23e2430c4d910b6260c8da88a310c2239609f8149310226b2430c85b130646d426c88a301f625b40088023003e006443097ef01c223e4c4480d3026a3c62430ca1f14320f0c2c085750a7e27ec3218629283623e40d684652b0a3f5226cc98310b6239426c88610b0a008c18883af07660b7494348618022007c43080c5003203ec070896d12d6142446e4861914613643b1896d0b0215f40d684690cce467c7ef44d9831e228c472853f13a611d4294816512da15242a089db0e2e273c210886110a656fc466884511d2275c23189c72b0e136442148e98ca2482c258939a91cb23940c788a312da23ac4e988e908d211944eb89c710aa273a474c8e511d625b40c788e701a6006407d801f01c2228c1e188e908c6271cac38f2891d7622445148e98ec625b42c0857d13ae199c3288f2c91cb228c4c188e52fde2372472c0111146260c0119889026a006407d801f2fde0384717896c90b7063c4c188a30a9e03ec068896d135e0594c4489b70a6e216cbf7912311ca1c54b3389b290b762244db84dd02ca150460c89c2831f03440c78962901b26c41e589b28fa3254c3e5418f831e260c451880d073203ec4b68581003e15d400c87d10ce6216c47580e111f223a40698a1f13f6190c3148f2a91d727ec23298890ce662923e8d2ed1432118c4f693710f9b11a447c418f9306228c07d896d06da1f340c787d113ea235629d88b88fa311a4231839911d223cc4fc964113d5063e3e688a3031e11a44bd418f86da228c4c1880d310204fc4b688dd01a6063c3e888d526be12c4aed896a91d306bc8ea47cd92da0db44518983101a620409f87cd06da5092424c54f078e11f42a08ffc8f9b1f343e8884911aa56b2406c80d12b5216e4c185810afa1b9c3359744901b260c406885b1315236629a91be90b70f0c2c085850afa15d485387d111aa56d44c3951b2b1225c2406c0d112c6260c45184f30a9e0eee373987883230dd437090b7284d03ee07d897503220eec4c180d112da004401184f330da622409a88d911d2203442d89c12fae286242dc0d10022007c23180c510b65f5c4b1485b878627ecac28ecc901b13ccc3688e90022008cc4481350786007c4068c6d133e118c062899b28ee2662406c4f330da23a4c44814710b627044ff92bf0f5e47a4ada880d1429216e0a386e131121524008801f0032118c062808510b627c491a89e290b7051c370854908ea137495f87af23d2216cada83e1136220344f548e9b112238c53688ef11d6051c231915111d123664c1988903220eec07d80d112da16042be867311da199c46c86510022008c484c1351f0523b6c4486e72fae61c447289b7027e0a7c27f83a491b3622447c9895140a235e14f84dd11a35adc62d480d8a8261fa1cec39d135506461dd898312da16042be8575032213cc46888d728c65f643338643101a23ac47c88f3306623ba406c8d70022007c0d580c501a2203493189b291af239c0088023003e622409a80c5139e02d476848d18786004400f801908c6031446888e7139e271c05a9889010a01ccac38e8091a306ac8ef8011003e031423180d1078620344d988e5136250844db480d803e00640718e2483230eec07d898301a2) (ReplayFast.packedGroup 6 0x13b4a4b40f792ea25ac296887b0f5621c441d886f21da23744ea83c3078a02d407b8065083a17444a589e5263a262a4a5c96b12f62624314940125411cde4ba88dd13ce260c4eb80cf0e6e27b44a549d792ea27544bd890912d6577c437887521da227c4f289d71311279e4ea897512f623742ae886f10f621d487687ab113e27ac4f2898913ce275a4f6c0b512d527ae48489e7819e42a44b549e5abfa5e4c992896311fa4cec4ad49d781a20f1c1e284550c9e4d6c4b549d592f625d446e89670a624af24e7c97b01a219fcb8589cf08b625a24e9c0d108c225ec314896a9147034432789750a5e275c43a889f10e2474c39c866113aa19fc4e989e3236a260cb858969236a154c4f288a30a8927964b588dd00220f1c23e852728ba457c0d8926093c725d4297942f12c5275e99b897493ab1614011801f0ee61cc4839866f12c640ec19282df20bd274e4b389cf92f60a7c46e49c783922f824e2c099020a112cbfd49c38d1652224e0c4d12f5126de0d394fa93670264bbc49b18a624da24d7c1c12f0126b627093289357097c72249a589d2316a4cfc5392bc9266e29e971e93330e148e24997806250b24c7c4dd1085261e27597b2880f1bcc203496d823a5d9a4a9c24f2e9d08be126822e929b091caa74947ae8641424a2c1ab309524fe373986292770414a7b493781fe58f2497c4dd2fcd247e01b974c921b083cab947078d321c1a420c5312eed1cce399884092133f9406848f988be0342478c03730b923be136959291db09ec75348eb815259f2473c46101a1238e44b85792295230e06892ce8f5b152c3d640af877a02ba45fc4e9241122be2a49650915b0d4c61e4047844a011a42fc4e924bd21260bb90e6845f182411745358a6a515a420c6ef2dc120362a094728f9b14fc8e14767808204ca281c53b0ece14142819291253d1d9e29d80b508665a3441e850711861d0a37bc03327791abe39993ea818700cc04e81150185199ea8c98028a1353a41c8412f825e185a27ec25104a63b4a21dc61522c90eee7c28f4c82db165ca9441499f9e3f047d48bfb1f3904d65a58b430d5e2d2207dc2cf06de05b40a488b92dd213ec76e40d181f6034409a969d1c2d06362989402826b3cfc07d818d09fa04d44b3893b06a61cac37c85850aea18fc97b97f8826b142427e8f3f01a203ec4b681352dba27ca09ac165017610ec48f84e9077600440118135048256644ea83531d9510ee05d81650cce1bdc2a18dc70ece0eec4fe843b115d0eee1dd94f88ecf02ec4f2901113c51bde1a980bb0a761084395875d0c4210cc42087c52d81199e0b289d509c222b2284c18d08d203440c38f3f031a13f407d896d003e0064070854d2b321214333850901a63b0a284c5410df261dc47344fd831a3cfc068896d09fa14242a6848527c62372333c0b32b3915362a093668a13063423484fd81f60344b6e89748777431cb60418d9e7e1424afe818d0776034407d896d18a213f44ea88e709c249b4069936b0c9e0524b41899689fb3cfc28495fd031a03441dd80fb0b0231444b6857d11ba19acb41897509fa0da44ad450992f625b407d83bb031a16042be8667131625d4008802309c246c4437910923d222c44b4891f23d506361dd8f3f01f616042be854d0cce06342848f3f01a225b40088023311204d437b8ec913bd1bdec448541246e1a94c27928f140914262a086f930ee275a0c6c5810afa199c068818701f625b400f8019031a12a407088ef01a623c20c6c0d10732061c07d896d0022007c00c8c5101c203140c688f90a1232ba0c6c18d11b915363b383bb9e7e034407d896d0dee1f341dd92ed12ea15344d2880d11c64c0c4cd480d934a1be4008802308ca4a9c4cc9889026a17547bf454d81a246543e643bb87763cfc37b8a071092058c3e680fb14320344406854d13cd203650380d1030e25b4008801f0032119442f89f5018a03840698946877716042be86670f9a1bdc1dd8f3f01a203ec4b6880d0ca2284445f846513f64c0c47c48bf81f61be41e192a713da175483b98892b0920364068a11030e216c37c92a7268a27b2406c36d12ea41d4424833120d91f3637b83bb1e7e034407d896d0b0215f44eb89d50f9a277c33386511019216e23281ae901b275c37c880d138e4a9c9a2480d8022007c23289cf018a239c05a8f148f9b275c2a492ed132e1b640a487cd11ce1194c4489c713a613a41f0847524664f3a3e6d41b139d1bde37b83bb01a203ec79f898b25da259c45f895a8def0eec06880fb09c225b437b91b110de5cc44b346f78ec6275c2ae886f1d5a5c921ddc0d101f65b741dd40f9816603e21ddc5810afa3cfcafe866706a61cac06886f7077628442a081ad0eb6622447c86a5219e281237bca070a8206b43ad988911de1a9486789fe877725b400880230ca225d4c448908831f1b5cbf640d181a2063c1dd89bb311226dc0088023026a0f0c7bd86f708c6203237bc0fb031e03444b688fd077626ec37b89c53112004401181350b0215f44e0866714191bde37c86f713864d5c50989b68def15541e3847d0a826224392914d136e149c4c7853702c646120c7c90d11fa007c00c818f23c2216c95146c9816a0e760398e84831f23f40b9801f00321b24497818f12da03ec47e86f7073a05cc42489db132e1b6495494d913a5)))) (q (q (ReplayFast.packedGroup 6 0x1cc41ad872f0a4a14442a981371b1213ac4f581953112582c98b84650d8a58dc84a81210232047c2ff85c910ee21f4491d597124527ae1cc832093cb0e64392873113c70d6c7ba428d829e0d841cc852502a2069414681a90de625a485f9783064213cc77f84472c150a361b08525029e05440d282070e4a1cc41cc835b0e5a1cbc0da9765021604044b490bf2c6200347ab8f5f1d963ba4122828d28d22fca4b4c6f313d5053e0a7853587320c6a0a7c7250e620e641ad82070e5a0b6c1b0814f1f2e25a429e92130f8a231c29a8c6892d31c94398839906b6081c39682db06c2053c7cb851109de278c0ca896893c7081c4fb814e92d351a463542f1804600441e181332b1d0bbe6c48f74832b488490e893f078616846c49452829f278c39883610e4a0e641ad89f3032a0bbc18d8525034a053c398872507320d6cbd7934f203d0bbe398872d05b60bba0cac9e30e621cb416d872507320d6c0ca82ef85da41720cac9e312d227cc4fa81950e621cb416d872507320d6c28e855305de406402d94c085df278c1b082f105de081c392873107320d6c4f286e713e127d6398872d05b60d84392839906b614940cf81a109a21dec0c28fbd05da3e6a4f9c7311fd125a64f187310e5a0b6c103872507320d6cae4896905da56e4387905b0d6e31f24b4c4c10a4a0d844b481a50e621c941cc84bf06b627c63bd8185203d25a63988399040e25a4ae484d50e2a307459849e5a556320a4f1c73118c125a639896d8917f446c2d6975287af1c342e097a1037e25a2103c2070e4a2c444f287310732081c1eb838f06260d843928165117d0f5e4f282070e621c941cc835b0e5a2c44642816506ca0f5c45fc8bf19a90f5e642831307ae278a4f2c7310e4a32144f889e50516575a4f8c2070e4a2c424f6c7bd103127964f282070e621c941cc81b3035e11946428b1106ca22e4b74853b09ce36fa4f2c5530a3a1c94398839906b6081c4f28511064243847d88f9b13da2eec5718be506ca48aa4f6c1f119963e9c64249e587323f34405c9e50365081e1cc852513a6202c0a8838d034a081c2ab92e493d70c34a97960a93cf09fc9808c0492db16a461542079016274c398872507320d6c103838d0a4a05440d2872d0e5e1c943989765190a332c0d48a7512fe42fcb188015001a5e0c22e96751ebe25b4748807308ae32824bfc97f20b9279618c84f30641081e405838d02a21bcc4e987310e4a0e641ad872d0a3a154c66581a914ea3dbcb188137061a13ac18c8207041a410475b967500e6118c650480b8e621c9438a89e706c227946429259101649049238c5b094a427a4f3c7310e5a0b6c392839906b6275439289e293cb1c9463849e39f2e31c24ebc4ef0dce149428885530b8e54ca4eac7250e6232124e9c7310e4a5aba4e7c807102d26c680e904103d607cc0f8900920c25dcc75b418b86da062c9af498b8cee266a4c4d59114d9260e133888e92f72e941ba8ace92eb0dac669482b81de20aa4b8c6770c0a10b431a496b83e654f24b4c5a30b11256e4ad87d292cf0c0caaf447d88fe11f4a1f4963840655624adc7e72ac9252e10d9770925b11ec240964c91fb16440f785b70bbd23e62de847f08fa1674a1e48dd8d0e228e307866a913f0124078807890eb00ecbb7473788f61204bdf467d806611f424080992d8d12ee25c84ba8c8716e4aa3940b0cb116168218efd049a40922c0c581049e094c1228ff08b03160477682431df1160612382511dc915f688296372439037e00c801f01bd15d636697a0889f1544261844f0a4d0e561c7966907290d062a0951c845b1834aa1910b04590cfe1a0833e8ab75a1c537445b9dae301a139c273058d0f5e18982da87470f5ca0997c8852f198c9f9414983620ee207bc0f701a2118446e8459029225a20afc45d01a103de06880f708ae25a447c88dd02930064008808500e625ac46e8011003e031498340f781a225d407b814912ce057c484898b019e037422d88fd12d25cacb7b415f81ee25d40af829711fa034422d83a2852f25d4068845b12d225ac296829712c623949b18970852f25d44b48e7d2641057e4c480f70aea16044bd897501a20f1c1e2829711fa037422d845512d2193c4e984df261225ac321887110e621d48e99241113e50e433e896302e60e2c2be81a507f604fc0af429792d615d42c0897b12ea262407b814912ce0a5c4b4930910ea227c43891d310de43b40688551078e0f14a1c86290c86258c2ad84550c9e273c4c186e70afa0f2c4b884ef30f115f631483c320f5156e06880cf08965bd4b41895a852f116c068414981ee034422d814911fa25d414b8909019e0b860a189b0852f25a407b85750b0225ec4ba80d1078e0f144b5855b10de43b44f289890c860a5c3148455021a3f6a14bc64f12f625d44b5855b10ea227c43891d3131218a4b858983236a278a0a4c0f701a20f1c2c0858500460f1400f857d0aea006406e81a7205e53a422a89092666079c1709793047e2624a8e89d3029103de07b847281f30a5c07c40f792ea27542ba897b01a20f1c1e2801f003203dc06f8455121225acaef886f21da279439b40f792f627544ba857501a20f1c1e2908f01ee25ac067845512125e4c39bc9892a3a18a445140f792f6237439b829d125a275407b8315130503de4ea80f70f57) (q (ReplayFast.packedGroup 6 0xf844a481570a0214143d7886122122c544f0843888ab159422a884d0e62320a22ac5ff0aca1cb439885110dce13bc4f884e31dd6257c8fb97af070a3e1c57f43c5878a034447380df0cc211522ffc5650e62529c63e418d829e17fc0c6856523f626a40c6851113765fbc0c398a9110b0d84bd7831502ca159429e87310286226c4a493c50f76298c27985110dce1cb43988071110a2ecc5d889f113b126ee0c681650aca1cc44dd89b913af4804a4749bb93ca26d63988c7e831b063439889b5120e275c4dc94631205241e4dd9463120d275e0c6873118fe26d42b289a90e621444a3190e109e65fbc1888a29162a303459883b3135219cc1ed86e70e620c541db83af0e1a2b4cbd78071053a275c7588f5f2b663bfa4f8c59f0d8a1c4a4dac14f0bff1cc463a418d93521c94398818d06b63f342ab814f0e62423c439924126f2336c18985fe831b26a42b287310a22063435286b713ca3624c0089b493cb15944d4818d0d4a19cc1ed94969353159429e814f0e621c544d48d330d621d0446288c122e22174398947b1a6526a62b289a90a7a1c5406989d38d621d0446288c122e22174a3d40d38e6235a4a318b3702ca050c44d87bb0f7e43b492088530312072c6b08a01152a034c9298d5908ae35024d4c53d0e621c54426908f10e2474c3a186291a9917fe392873106b6053c3978525036606d41c681510bfe069485f81012eca042c006961d26190f6e373851d0a22154c77584ef2442487438994c7062a010cb97859f024e0f6c2fe41a18e621cb440582db070a5ebc8fb872f0e4a14940d389b7057e068491683b92eca4b641ae80c12c8d25a61d9906292470e0c37989d32e05213635887152351202eb8186610edf0e0c37985251f4205444e981a52f0642fa2d0c385295248b4a63459f8b42167c90e456592461c944b48ccb101615943b7884d075e5eba426c1ad2e061c94398871513ca13a44f889f302ca050c97a87af21da062406784cf109a50c44d48a9693e713a4392873116722c94519816b18b61ec48ce929f16cd27c639283612dd22c424f2cd73171203ec691480b8aca5c0c28890e129b256e23b7c14f1016053c2b289e528c61dba4f2c7250e6214c4a47919d242634d4847887324824de4b818ce893a7054418681a5061e54ba426cd5b1bde344c93b8b6e8acb1c94398856519091dbe3928cca8acb15943928923199515960a787250aca13ac4e9884d0ede280422f8d9a8edf1dbc3928cad0a76484c3df924113ca37bc2748d9b25ea518c5b749e588ae111c77f813f29ae2b249298dd0909b159439294d90c9e053c38a89e51b22518c0d68b67109a2ada4f2c16b0a7622bc3dd9212909b050c0b593df109a1eec27c921293b715bc28e8511298e487400a812707a6508a4ecc4573056198a4e9c96928c61c94588831101f631c24d4c0fb150d25a60a7880b8e4a325a2b2c14f0e4a1594232880b035a06a46d28d831696050c8a88d90901714442b28465026e05ac327814f0e4a1cc438a90e108d2117c36689d310160c3c30089f11e8227cc79d8bfd0baa37fa2b2c137029e1c943988511135243842b289d3245a25a24d4c7310e4a04dc0b5814f135227644ed8da5154e274c29b87470d4a252449f80732e5e360a4d4c56302d61dbc392946312d226a45bb80fb062234624d4d4630e4a154c26e91470e8e1efc352883324820c4449f8c5b2ed226a42e8972f1a0a57bc0ae49698e4a27944b484dd14d927960b5864f0e4a1c544f289f108ae27cc6f48b772f9e376a4f9c53709ba4a5c8a38def1bc622bc3dd49f182d63724a088dd093cb05ac27389e516ee4a5c5c449e582d6050c92987b1233a451c66149d38d9a274a4eac4dd02d64a5a4e9c35b17fe3dca4b4c16b15924a5c5364923aa1e2752405ca012fde56e21ebc4e306c64012146c50502fd081e0d98fcc829f1c94398839906b6081c0a7828d07ae0c5c4b486e70e2a0e7c40c91d30a7a1d04352880b1eea13bc09b480b8e26086c62f43d792d21c94398839906b6053c4e9828d02620c14831413186261b9c392873106b61cb439785250a3a14442a9880b071a0c0c0d981af09e662042328eff262e047c090811908be04c449189e502660f5c38988bf10f92796004800b07ea08fc2e09619050a54d2491c9230012002c1fa823f0b82586414287132a325db2491c1330da60f5c1d18713117e5d4ca8289228263005400d800d02620fd411f81370afa1704b0c8ee9245e59fa405c51d0aa60c342ff880a92d31c94398839906b6053c39682db05f6418a2bacba9059e2ed2146c731040e053c146839f103246747418c828a8f3a0c2a390b4851b081c0a78715073e20648e9853d2515053e1cc814f0e4a1cc4b53414f829e0a34189896907321c94398835b06c2053c4f881a902a214940d2828d2c1627942ba90bf08965e0a4f8c1510a4a4b940d249eb89d645622bad60b0de61cbc392830d040256bc2ba49e5ac16054429281a50de61cbcad7813692d3053c146839903660c4c10387250e620d6c4f284eb0d9a25a24f2c399035e06cc2888361029e582c14683130de6081c392873106b614742a9931708be2794a0a85c709a60534a63896893cb0d84a1b960a92d341bc358900b06ca432a2ffc52502a225a40d2428d851a27941cc81af0366053c37983610e4a) (ReplayFast.packedGroup 6 0x62450083db94e6494cb948457193d053e17880d30aca14f40a7921307b61ac463780fb161d0f6e29e87bf0f8a1fe4463909d251a31ba0a7c14f025a1594069853d07b61a9448545eb8a2226e2178c5eb029e04b42b280d302d614f439687250a220e14a31880b28d217fcbd782f107b613bc18a86a50e1a111cab0888517523eac43e87e11505221616782e70ff223049a1480ba8c614f42928923059a484c18887bf0ff2202ca348cc890171ac417345ffa8d214f490985ff19911f8687489b68ef725a47e945eb825a0ec42f5476f82d614f4b5193428bd704b42d0c3b71f990f4e27594c6834325fc831414f87a604b40a781a128c6034ca878cc887a704b40a7880b28c61594069816b0e2a4a84a0884e92e72345c0698565025a053c1c2946310161c5495086b102d6226c3df87f905d2071c29e894900ca13a4b9c85a103421c94288877b0ede1dc418e8a8300e60aec2f58d0107a613b411390d908391dc6396872f23ee52ea2d0c7310e5a04b40a7880b05b6068439285110aee06fc6c486cb2f4256e41d985a0834304b40a7946301a6202c0d087712a1e26823b8d00712e5068628886e7025a053c1c297af0e5a198406891f7099e068440594630aca034c0b5853d062a226c3df8853039629b47d58ba7200e2f6a1f9d3bd001252e20a7c5110ee21b9c09687e1099e14841e289bb0e621cb40a782db0aca034c4ab83f3032a401c58543f389de144437384cf0a420f14398872d05b61c9447f91a723ee48a496c97af062a0eb45688447294a173c43e83ed07e643fa3f0c9bb0e621cb40a782db0aca034c0b581371ece0b3c44d87bf18d2214c0e54771829e56e44dd87310e5a053c16d80d30aca1c94288892908d2118c22e94d913d61dc4483888530ca187474187c1107a1efc92087e1133e0b3c4d28f0515ed267e5748a27163a267c58d47e19d061eec88490ed2d3a03ec0a19775150a1f846814929829e034c49485649377053c06985650e4a1cc41ae89bb13b21dc4494c9292d3a03ec637492992522c8cb008b2092531c943989007281a2df23b8c5110e4a1dec09682b50e5a1cc4234846309d627ac3b88907110a5ab4b24477b804600441e189288ee31444392872d22b2538c39785250a42147493886cb23ee48a4a63921d0ef60034093877107da0f624ecc9bb025a053c06985650a221b9c26782f109de1cb44ec895781f647ec1b097af12ae47da4ecc72d0a220e9ca6797af23ee245480388fe937704b40a7856501a61444adc899302d626d4803885716e626e627994ce936b295c58f499381f62bcc6344031806222420a7c12d0aca034c39687250a221bcc1c1814f038a15dc0df8d892de6130409f831129c61b2c2d5d7a1299e26e47fb8914864b3ddc7ad83251ed5053e096872d029e130418885110e4a16ac8ac89929353119c0444993a92e04b22d5c12d061e04b4b81868b025a5c0c330814f027e1cb429083c523ee1bcc26083110a2204dc2cf814d026600d42a989db0b56054c32e81e30aca034c39295e3143a264c38a887d161e4a8456e49938aca034cb4e8ff719910fbe00493a2829f04b4b81865d0cc226a44c9814f136a13547c38564829f04b4b81865d07061bcc069816b0aca1cb439287310a22154c23183ef2d3a053c66449b982863e1c9e290d487df0fbc27691592c620c3418781e2936b0e0c379851d0aa65f1489083f5061a005485f49a9862204b24c9c12d0aca034c0b58b0f2e0619741c186f30e2a4a84a0886b10a7a13a444d894925661efc25a87f910ba1c0417482e703f60b34186830f03c62b7456d806121c522f645e9342917f1804834414f829e3302223d637117d06363e1929e829f135c60c412d829e04b464881318aca51a4069412d829e06342b280d302d61444870889b0f7e214c0e5989f088e1fe409684f3136a1b9c29e851d0aa625244d4813109a6264c91485c707da5ebc676836100e647ec53d81a9162d26a60a7818d0aca034c0b58511136a04fc95984e7137233b4232845719de29ec4d48cf0937343840a881af08ca32222d8c1370da23dca223c18d0a2213cc37387250e620d6c4f8948a825b13cc373851d0aa6071416690bf0a8e0054011812d06c2134cbd785c7088e0b9c172922907ea1a940e395050bda10142d849b5831a1c94398835b0aca034c396851105d60b6c4dc819589e60b3c0b5889b1ece151c3df813706c21fe44da81949373034c2b2814f28d232424dac6a5213926a62b280d302d64a7c3df92410f7614f438a85490842205424f815a920f002c9bf4885abc658b2426c5cd061917fe3e288c7251906362b280d302d6053c0c68c9488ab23143e19212831b226c3df924110ba46220afc0732635034e398814f18ea034c0c687311901034e069851108aa057cbf794630aca1cc457f888523f5115622a89b4899f13bc4f840d388aa159429e873101a65a7448385ff166626e4267876f870a1cb439787250e62149428881a7136e0afc7d0922d295226641dc80092b72531cbb2835d2056591c36544cf8e62034cb4e853d0bfe2ccc1c28a910ede198422c84cf305a34f40678ce500e626943da8d490f524dda3b7c53d01a65a742ff873115222ccc3b78ce5134a1ec48ce817b016a35223b7c76f2e0517fe274873128c611a4231845d14522cac59780730a92))) (q (ReplayFast.packedGroup 6 0x204c14283112b8e08fa409c37b102526ce87d97b50622150c87544cd81420ecc26646ef848a3c2a2c2c5850dde1d341228f088e9b40cc377c253048e3bd2074cc5d152e57fa050c0a1074e03a230fc01b0b0f0034065450b93ca3d1a0a9c751143103a607480a102a60afc187850b0c7e1d6447895fb0182048a0a9c153061e02841bd82410a160afc12089a90b0e4c02074c0a101d20904285837b279a0e9c15f861e8d472e6c5d291991741187e98082410b0f489c79a4581826e362450f40e981420e0415f81530b0218fc1ab8759061e26ccafd800908c203a22c0c1530142142e1d384cd861e3ed20a9c0a106f60afc266830f02a5133615f863f06ae142c759875905020c44acb925d0c3e1ca416bc47b2fa9054e5c7830315b5028615f830f07720d5c05081530d2a1f1c1a98acf15a1054e15f83b906ae0d4c18789a9264a1d543a8874d2a0e054c8178ad1099a55140e48e431c820b5c22d44cd857e27bc2668e4d05ad133672e8e530486399216bc2bf07720d4c1ab809f019600340bc846125a5054e15f83b906ae0c3ca8383531352041422d8ad0825f161c377812f0049028623080a0825f0b5c35140a1a64a0afc1878ae9025e16044fe952f07720d4c1ab86710ade074c56787550e9a02845798015003603a2050c4c7099a054c22880a101d1160615f83b906ae15c431b81d3159d04be57482bf061e27f4a9783b906ae0d4c18889a9264a1554a5491f523e60544625851f01a22bcc3388583025e494492e8171061a12fc2c04ae9857e0c3c4fe952f07720d5c5744af38af61bd4ae94ae9971e3eec7cf8adb03e61f1c7ec4adbadf63eea568cbf32a1e20ba4fec2bf07720d5c1a9830f135211a48178ac90d0a2b3c5688b8f0d1221f417e89fc95a301945f98fa7105d2b3e15f83b906a60d5c4d48a18959343f40e88a97806e048a542d02d04a240ea52bcff5140e400a4fecb8f1e1a3eec4fe8f94935355f411b93cd0246004c00589a88b03150c1ab94bd1426531c3a88580943f157c94e4a1d87520ecc7e946fd8baa1bf250cc13b143a28647db4a1d82763ea250cc2431f2513f650c84fd1f26093c7704a199f165be476c4a15820a0322491c3b308b516062c089229427150c922974b30d112762a1849c94232844122824d1ec1284676382471d9d2836ba5921c940f090c1239012940b090c1278efa93f727ec80146838c1e1a0c8aa49239246281412a8df8940b3b9c1258ef293cb27941238f4a92b702444ad963a940703cc0bd49ff84a23e024fec1f70392308457581652a1127ee81682491e0527e682989f784aa3c0a4fac09d22e927ce7779003048a3fd24f8c035026517862f091a293d716b4a2549e59eb23d541288f4493c313a4b6749db851640dc128824f1e25021629f84eb08f6153c874808508ae10449f489d9920e5ac48d049cf9fb60ed482949bb868a4d841a549b7918a1f0c0bd49b595ca5a745f7497b81a64d22416c6e70db7034c3bb460792f62e422b6c3b11f9910ae2c9856c83170db49af86db0dbe12ac38b854b0a7a05948dc87cf03165f443e491d3105a266c303859304a610ac2b6418b82ca062a4cec99d159d268629793fd2871267e1b19259139e0e7a4cecb9123ae2e4a4c9cc71265631ca4bfc629306d0626314818892530c4463045db8bb613acbec94d914022bfc7e28a630286321c4bf8c81125231dc22b8c79283631ea4bfc45d08c631ec9b88c768bb731fca7485da8e07316c63045db89c2150c298908f1196297c439813f0286051c42e8aff18c24e5c2ed830f0d4a31dc5c983d500e2069c53145db92fe137c8d8887310ba1c0c2ed830f172525fe36b86d9190e4c946304973a5d21d0a4b4c1a923a91c6e38d93f50e85255e9409096925324a40d68a630dae1002494c92918f6117c531807329b231e42ea91c718f924a636b94d309b1248e2c08fff20520924780406982f605fc0ab802702d2059c0388069221d242e29e80b50c52062494f44a989522dca11cc23b289e08e40bb852691ff6024b6244a7898a129a442c4510349202e27a86e725ad1fa629e935c8fc3567c8ae914e8fbb451c8668c588f1f0ecc7dd45eb80a2112c08485ea8e5b19d4aae46cd8b2a00bc1e745ff8cea4e122f5c0a301c516c6651836d160516ae2c881fb210d15962b7956c898307d419243838d761a8a192c0270fb909e6b1387128337070cba0956e80b3134c02c819a839716a413c878e832b091c078894d0fd20a920c4c5050a0e3924219414f82d65752098c53d09d25a74a558b2081a704b42b280d30e5a1c942928511026207140df8d89029e1bcc1c196f31246130409f831122b21b342d5414f826236240e18577038a04b42b280d30e5a1c94a34814f09061adc36885b1074e0c920a7c1c50a223fbc4ce89a109d6533c7ba41318262053c09680d30aca06244c9853d2d3a484c3df885303960c446604189825a06240a781370e4a0654a31831105e3402ca324195829e1594069816b14ae32f20c4c14f0aca034c0c487310e5a0b6c096856501a605ac28894632b7226d42f58194831331ac42b8cbc829f034c2b29469025a053c188856501a605ac29e818910a24a320c4c56501a604b40a7818905e205ac29e8b7d140228c47d5830f15c106260b5853d2d3a050c90987bb0f7e0c4487692411992) (q (ReplayFast.packedGroup 6 0x2bce32a860508552ba615a835707712b4606993f0959f4af45364a97a57a31b250fc24b20a527f691c8cc293df2de458f923916ed27961b58c68903f4fec40f49b3a5da33148db8cc292234654634490f986a176a3c1d08f10e64904438919d09c614c479b817b02b6297c97a817f06f2009c0a081451222243c0b48782935b138c29889ad25fa2de24d6cc8f25762c224d4d2ed1989267e1d9817f02c647d2491d08f10e2467429893ff1611244e263938091e7456c63448bb816605ea454c8f324ad228639884a782e615541c593a7094e430a41cc71d133d204e0b284e7241120469aa93e11f651e9e144827f2da2586a39ec8eb067d05c61c081708d7f0ff4467459f8a7e13aca0b859f0fc114e632887170a7218a421097c1107222ec39e469baac63362326c00b120e58a230fc33911d6149a2bed4e70afa57ecb7e45e3887a1084b36451989d65344b6887e08a1701cc07ec7a701f90e5e02e84c30a4e113c8234179807a5dc20a9c5312731030675c900d03f641a204dc4e314bd004604d8011017f18fca8997b481370afc008835702f218fc1428119057e00441ab8179249a18fc0df8285018202fc759809b0772146408288e724220e5a008c01102a60d4c56841538022178c0bc82bf124600440a9850b0eaa161ca4b450b813600441a981530c3e178c0bc82bf1fe63fac17192270a15054e00885e3076605e415f81528c6f18eca8d86e500864baca15461f8c3e0b622f1c5e300220d4c04d864d248a0ecc0bc8673292e0e9c31b8f0d1fb63b8c7d6822f1fad18de2a186372bfe4594a7545e3a48a27ac91388048a5b57fc9668758897b422ca9e4199809616dca4d4011802201fe9138f74802314b404d82bf00223dd4a4b80a10d7e422425e82ef120e317c363848d134e01fc3a4869b0bc61a5409385c900f701ec113407f80220afc7ba809b0a5a525c0509089097a39cc62f848d134e241c177854308f61d7431b846114a610944ec85270012003403f82270b9a05540d381990771178e3a4869b0d2a171c2e28efe897b026c0088179057e4c042428b8f097a178c56d44bd971e555c15f85e32d4100460bc809b057e204488680111d6616144048ad0802320442d681d900223ed40df852d0c6e525c10086850142284c2c484bd097e173a408d2450eb258cc40248098e560d32402c49d292d13061fd84c08f934114377c6ef20691afe177932e8d471214baf45e3834e5d7a2f0c0d70f421fd22edd0352cbe4112296c68d08c2034404d94970eb21c3484c85430eba0bbc2af85e30639142604e91690c3a1d72266c72b2e8d060e61f81d482f3060c0bc888f02f218dc233846111d6525c39581830a86142411d417983060afca4b8543032243dc0bc83b3099a545411b89a90d2a17d4284c00b014e241c25d86d2899b060c2a181912e8d05e62a1817903230d4caca41838386026c15f863f06ae1d64352819129621534afe97b5046a14a42a184cd0a1214b4a2386a5057e2d7c489943b16ea178434a846708c2193c5a9818316d514b61ab863f0eb21a949478811198914263ac86a50a12346c9478b268a131d64352850923822c7a284c7590d4a4a3c62a9248899b026c66686a5099a2dcca238b20899b1a9426687c921a624bc65e44cd82ca424c63541918386146404d8357057e13340c881a70a120ee2266c357062a13320c8c357057e070c28c819106c20ee40d6809b2b724adc95788130a5a543c675452d8bb62014589451986ae18fc3ac809b11ce47e476f95b883230644a4b44cd8c7e1d6438686950c3619bcacb800b2bf506461ab863f0eb21a9404d82bf0a86280436180a12ff20b6c38a84cd0ba21a5423384610c9e19bc1cb890703221afc3518c6b0a5a060c28c8ce0832320240c882cf1ed1064659981911ad920268cb89ac899b22a440484e3028e26b426688a0935b138c80396e9166d20260a389ad1ad2202470549ad828e13a426696e9166522a64548b211a3a268e27496e89153138c45489ad291922a6b748b26914356dc45491e721da511459d46bf9636492468446a39a02492458c4519963a343c68a88a11a211336897942882f3223cba3875c8143150c39386bf0eb5026e26680a107660afc1d7830f0a3218fc04d8179068a0bf408c811f0d1a268a0bcc1790a86026c05083b3075e1cac28c86370c7e0c3c23d84cd057e08ec0bb809d069208e417e8e231c35026e28c863f111e026a16fc9070036002c2a194c7093a13b4a15409b8a3205e42a184cd01420ecc04d875b0e4e317cb1894c905be1274276800d2855161e91396068137146431b863f014205e42a1847b099a069c1d982bf0e922b4404d93011ca2027c29384610849146605081790a8613341d982bf0eba1cac39484150a320464980451985022b420bcc4cd01420ecc15f839902f204f408c938682f30c440bc423d929e55f41f44179814226cc26683b3264a04dc1878f4903921a8a04dc2410a26147c28c85251d6608f4980809b0b0e05e24d9c4cd014206b41d982bf07320c444f29387027a26cc4f78dd91be602ec4f049ef82fa02ec65349e5814206b405689b3197a05f60b281432f8e05f24d9c0a1034e06b45854813abf22c2a266c0a102320afc05084cd0c7e0ecc3ac8285061e57ec005800d08ce26cc40989e50cde1a524f2c3b30c7e) (ReplayFast.packedGroup 6 0x1c5cc3e48339a225eec41997bb1a3e23646354d11999a529c66c4d0389ba2bc2670c35528813376a358b0e98ab44249aa4c3d816a5f6c8554c0386aa0b1a4f6c9ed0741263608c828892074124667480b94e60a645d0412d94e60a4c60140bd901602f44c68903073204b48a649aba41a451a4c6d2ed1015240e58797f71905213e0ab80711771202e05e85348f3714dc95f91bb131d13469d3838b09a24e02360c0332f4a03121e3c28102f20a1217dc2812c8a0a1205ec0bd078e20b41b08483026e13cc1cc8f990d821e6c3ce8313060a0c0c17d93170a1a15041ad8f4f10161a94386892f0e8e3dc442c816b0ffa2b4c0f782e89017117406884f30dce154c461801725b11e6e360839909e65c74352892f288e21643e2879a8d8320b41b08f99073204b49f8864f08ba13cc37393a725da5c74352892f2626511c3a3884f09662c7428291a4878f0f1c24181370732061cc4743c7817a20b4241813707320f1c976838d0366137418982fb1e663cd41cc812d27e21984068867306b60d6431f8f3d0d823cbc1718f41207a240c8fc46c1935643f488d8f311d8a1e0479c43c7878e0e6409680bd27e2313c40586a50d821aec3a3944702d62632405c4dd073204b49f886610c9e14dc4058c552a1e47bc4658871028e434c61e4c5598aa200cc0a87bb028e44246848d0127ee343a62acd3d1aaa5fcc6a44c4f8732120c4f1c13713c50f1e24181370dce0e649d3988e878b0f1c1e24c3d90b6337a619d5050a821b043ab415d8af605724e9d22927e1264e1b18c809067529c638482786c6298a407d21312a22bfa3e8d4a716211dfe1d09759103102f605e839909061dfc0d794548eff1e74beb877f18da051cc0a8c808f3b0e34416477fafae1374416836115e21dfcb5c8819233a1e6e4018c608eff13745788a608e07316c970967a817b1f4405e83cfafae25a40d496ae86f353842fe43239ab6350cbf98d4e82bb15fc33540bd8fa2274c26e80bd02ba423c4388873233a4904401870282bb31ac0a3981518fd02f626e89d30ec60e2c619908f10e6490462d8c6d1326470429b908f10e2434c4c7859909ba21cc9208c5b10f6208441991d3233a0c8c0c380eb0ec64ba4299817b2e0e1d0c0b38169005e18a405e879d0f36209c40783cf0efe057433d837907411dfe1de806b12aa1dfa619d3191856332a146c28d087130ae26e95a89843137429b8c1598b61ec48ce91d312e5274ebeb89d3211e21c48ce838d02a214cc0b197eb276d274e1c6932b18fe05ac60a87468fa3274c3e88b04983756a45bf47d182861f44a2283611059305635b8cca93a7274c99583611f323054232845f161a2c1c42a8b02982b0e64603c483174f06cca2a4af19836316a4e9c9d315e22c4426e8537174e4ba49768b0d15fa2fee3148c5b277e1d0a5d3c7bf2482316c9768afc95e3274cac496992eb62b3e1b097f093a726b44e987c5118e2c4457f94391619274e4018afe935b059429b84dd25f5216e29b8cdd0796263a2b1ccc117f6158c567949715e226b49768c688ac733040c78bfb0ac6216ca4b8cbd194a1574437910913a631a48f092a3019e232c2599355036a037465849d3a9ba21ca42dc85b11521584450485b90b611a4536854d090a0a4c05983a51353520c40c485b998a250c661456399822fec0c78ba718fa158ca878cbc8ac762146348151071a1bccc16914d0a4a118c9db81a52232158c77f481d8a7a274a253c16b0301063e0c78cbe8713216c60a418f998220745fd8389031e26a457884a7198a0dacb7744a78e5615042534af1a32a2c224d4c81d17f6621463e481d99822fec1c489a915e231a4bff92a314da033c14f83a5103a1ea48558ca495e326a46348af117f52fbe14a930b2d812bc69768acf998a476458449a997f60e240c78acf135229b45f78ce316ea32924d4c54108ca06a45f789a915e233fa5f7d1cf174f301c6624acfa92e26b663e8bef16110e2665f8389028e12a64658cbc871333045fd8ca50a7632f45678cbd194a12a41c48c692546033c06e87830c9e5a0c5d34783a11e21bc884948519610e26a4b8cbd095206cc4d6949718a22c7c1918763071204dc3c14b7582d65a5a254ccc117f612a45ba950f18f92dd66af927f1bed12a663484a9239e063a254cbfb194a2dd42548a6c96eb14ec14f92bd1abe575c5b944a9a92e06cc5fd84a9211e21bc8768c211ac202345ba4c21a92e31445844c1d8f5e1ec48f4919d16f34ba49ca45e38e42152c2f1490bacf64c2c485418f831e56e24d4cce324fe346a4d0c1a91151063e661818f197e32942ab9187236221c48e989a10c52266c4d48c7c831f3304661949716f2323c65f8c070e2e063c5848c1914da20fc6524c19affe32f2603d27f18f92ff61cb84d296f326a463e9497194a323c0b5853b17fa29b405a8181233a20645bc967b1bf52ff6a4b8c8f198a2ff465e8b3983522ce25fed18f16112feea4b8c8e97df463c64744a9a92e367c6f981b309512eeea79828097670024bf04ba7998a2e9c6584bb186a23f325d3c651197d2bc6856944c829f02d4578814f0f764c446364b7994da053c65f4b7790a250e25b5c6e72a0a21da5afd5e108e1248e4918cbc8a471484291834896a7474c8ce938c8ee31dc4ad54b39a76e14948a64b3186ae3f32597c80724b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc37584dd0a6e0e64975831305ea0ef46228487084e10a479e8ecf023206d21decd3d25ba2ed217cc39906b23dd217bc31317690bd66a48dbd267a2f52138c2711a1233940b58c450fba108468084591a1d09c6c0d80071a9106f66b6816b30361d1c69086a50dd64bac1898974809f02c40178483073204dc02791c11e861a940da8ce11d56425c4399241279e21c48ce8399090604dc7a181b508ce06f49b1958d181506f684b887324824f3c632404f87324b9c01780bd016206f426e8ca7000e013c352892f200221640e387c502f602b405d80b518222a0c1aa9408809f137429b8ce1182202ec0bd87bf2482214c0ab884318b201941e48d010be213d493292ea800f13742a5853708ea511c0a393cf0dc20dac610879b0f5e1ec43b084b7077a16641e687ff23d2467417a82f905ee05fc9748697009e16ec0b481670eda001c9a58653077d06f61cc92e7199a32bc9b1915b1a0e255c2338a88805f02f40178271037a344c29b909710e2434c4c7919d1006474c4cd832382f610b463c41bd817a02c40178271037a5ef46b541bd8e2e152c339853708ea137436f86a9078231fc0b58803037a3112138c52b09ba3334a6d8871233a200c643402f817a09c419184d70a6e0e646659097238221bc43891e9233a434c4c783bd0b3231c495191e1036a037446586ad228e4ba40bd84b5028a05040b4802f130a32e43c3876489af2364191cc2b19b109c605e97bb181a456c70640b1816209c44d68b0c816309c419184d7017a25a466988650a6e29c464080b102d631b47d58313173d2196138832309ae120c09b89690a8213cc2a7872b0f4631b42998a708f4705cc375815125460e5c71e84d284e30c8c26b80bd04e247542a08399071206bc22f866d0f46120c09b8f830ca226b458347a3935a353a138c32309ae02f41384273816a3b2a138c483026e25a41cc88652f7625dc7ba8359048226f414f8f65059209cc138826b04b207a43d149bdaf7a298a4bbc483026e38f44b4854109e6153c395817312ee1bac0a8897997fa4a8a4bbc483026e0e64b4f8f6518063dd2432c9690a6e29dc4328c8702d6606c7d58c7311a70c4c5d2486592d229dc2998c732546033c61e8cae8a671cac2a094471ab21a94bee44ffadda0e7c25a84fe89af14cc05e853719a6331c26b909710de21c4884919d21a65eec8e08843242651ac0bf817b18da1ae43568c81161a14140b48167005e478495180cf198e25dc4bc8399036a03744658cb50966051422087878f0e194c4324533873214cc0d98323017a234cbdd89bd212e21ec410946b090604dc6cf8afd1a6a0e924dec9ad1615234e666946b162514ce05e89bf017a26f424181372f76340c1cc8d73254647840da80dd212e21ec4108871233a14dc97485332d1e14144698313173135ce84b8871233a14dc8a392e91196485c95e8505027e0d8453088d3270203746334d03873231ac95191e1036a0374085866d196619447b183132cb126f61cc89bd199a31cc95191e1019e06d406e909710e2467443791091976451c9a988ca937f26fc6818d731b3f425c438919d1006318484b8871233a200c43d88212d1e34526b9d7bd18fd26fe05e97bb137b051c4658ccc85a3121441982931b3d02c6c0d836b0dc2152c4de89bf09ba4f3c0a384f70f5e1ec492087ff233a206c17a82f9228e05ec6b982d10b76013c0b480b10532594c0ed4d9fa33a20646b9c36b0735358657c8c6c9ab74ce403897209ab34f3c90688328f473b447a68f8112b63d7207cc0f90ca25d743d14d5581923b426a7cb6916b621545b84d4396d230845ad4d4186d60d9c53c4d359e6a0d5418995d89a470a642a34d1586262e4a3b4c7170f761f143b44d11a47229e262bc4d30b9a5ee238dc8192cf50c8e6158cd106461c6c6158a7511af262c1898ba28dbf14dc36f471b864602f438d88d71c2631b41b593cf2482206cb3a839a91af0c8c38d80bd19b2235c14f8c7106d659cc9e7498b80e251bcb3d48d7af762a1a419c8bb09091c6e05e871b18da48e4669471b91b21c6a3bfd23914c11c6e19180bd18e6235c53b46df8e8e4d64497454780e25f92215c36719090f061b38c7e865306d47e643239a225ef4419898b1a220ca46b7845f2ac6119419143298e2e152c29b847509ba315c3548d1502d6200c1b38c450efe06f624387bb233a1f142a383c1100e47a440c88c7037a0ca49af83a113361c6c12386df084e10aa68acc810a6e117c63d93a918f134464c58833017a14dc6888d7709ba121c65783cb08ca374a688c98b106602f429b84751a2235c4b06816b100613743dd87c5090e117c4638ded0e861524b078de09a2320cc05e8c8710061f144639439195d262e4198d111316332c689d09710e246744018c849317262c663932d1901262e3bf8c7f212e21c48e9899b0c5231e23bfc71710060d9c3dd87c50efe1da68f488c713161da2295cd770a563832688c0bd1066340e666852b190d25d66b68dcd267a2f9a419cd03017a3364c1a883312ea5ffc5888d0391b2340a62bcc570911340e4ba80bd106626b4bff8b1292eb25d463880bd12ea5eec66c4c21828e45424bac8330a6e25d438b91db18da117c63393a918c925d605e8c73184225d46814c21995e18a46104833817a0e644198483026e3d0c75581b291b3) (ReplayFast.packedGroup 6 0x109a14cd08f053221c21ebcdf72a1e3592058ccc5199a13bc23d88410aaa02c437581512546134c06780dd07be0c4c1eb8427a11e21bc884935519750f5e5ec84e308ce297c03b8dc0874702e4b38412d85de04b2179d50f1aa104b66668841195e04b48ad8d2518da423c438919d23a6109a177c00705de0e64179831f8a861b0c24c951b07860c7a179d32b071a4c646348cbd07ae31f2177c555000e0e641d197d70f3a239c069835b105a5abc9f884610326197417984ef2e3a1af436282ef23ed0bce1ad8e6f0a8a31a429386190026006c0f382d9203e417417984a887471b9c1d184ef2fae034c214838d2712193c21b84550aaa11ec0a884d307be423c4379109241611d4243950f1add121e8478871233a0544a348d57113603749f64475a11e21c48ce84e3077a543c6424455995a51a463c4437994e331c6658c7f02d62dda214d7d7085210dc84784e3079a21c422a919d077910a6214915b2a1e337a22acc7107ae321221bccc7199631ac63f9439256a496a214cd091a9220e46ee44278c5225ca1e6d08f10e649049bc8c6c877f456c63243bd8c524ba486243a39082001c65283a3077e423c43891d3077a543c6b143bf9be237d46af845528710ef663e9439197d0e8e65286e72446193c65e83a32546033c06e8782874723cc65e43238e565fd218fcd8901a6453437393a724321dd4277847b0aaa1c4ca639225062e05bcbe542f78a62423c438919d2426321a14cd19d24261fa46bb427184e214c4271908f10e221cc8ce92412426316c67542719ada383441c8d20825b423c43d882119a65a3c46940b1999a02be847887324824de4639402fa22a1912003c007005e09c417b829901d602c4003897d015e333c2a68463025a327c03997e485ef001c66a88d9005d0bd61b38c8285330a640038a728533001c058839905ee11a414c82f485ef00bc003822f09fd0bd6058845f000e333c0178007190632dc1b388032306622a057c4dd0a6e0a7cb3d97e525062064039806702824674869817b125e263c35c80ae85335ffc18d40bd8a924fe2058c0b1000e02f4138d7bd190502f600380b1017a14dc7058e4b1ae902c600380b119ba02c4017909710e2467443791e9000e0e648a3850723ca4b9c637422f86da2c3a0fdc16502d62cda058c007199100be00380bd19ad001e058802f000e0e64c4b8c06800f00bc05880bd03f660d4058802f045e001c18988d916ce2b8c96e846316b1001e26e802f28f2001c592422f89ba00bc60d822f242d09665bf9239164107ee26e853725fa13742418399171a0a642a784f3262e2da42868259062604dc57282712f1a1adc80085f103da07ec18c8f5084b3118c12c4299a94e2e02003c00716cd09c65728b6925ba2d6a12ccd43164d08be1b687d0837b0db458540fd86d631aa07ac0bb156901d607b8024809f5eec638402f816200bc03a845d09e6150423184690aaa02f424181bd009e1bac0a88313074604dc045822f0d4a24bc42c87c5100603d452a8a8d25ba28e207ac0fd01e908be06892d10e2617a434687570a3a157c00b88c281fb19cc1cc8d39175e01cc14c82f51d263a4407e8e8f0c7e096474a822f1d1903d65558a8f267a28f2027c0bd0162013c22e846301ea09c405a80072ec2216c62c8c45084233f2138c27130363084546427189ba14dc53e843714f103d622e84f308c614dc07a827119be11dc67d4271828e606c69c8a511a8d03d653f981b151d013e231804f062603d41df8f891ab63512027c463009e3544c0d8d0c837b11742a0846308d21554241872b0a9a05cc2428137037a09c4189808b2b8a0bdc05d8d5485ef0bdcb8280b301fa01cc0388bcc85ef2aac51e81c900ee3a2a138c48501921cac2a0853704e2001c17b817b1c3a1efc3e0852710a620f420f892f27de10ca138c4dd04e214cc059829301fa01cc67d42718a9629fc5558ab30dc2212a0dec483026e11a42a68485019221ac768407580ea313a07ac2711aa101d6058802f017a120c0de8137063e118c2418137062611a403a86a5125e216442987610f8a230444980f5077a05ec05a8aae81eb2f5c3db8ab680eb4a8c06786eb02a20e1cb798313310205cc23484f30d5e4b4438985e90b12436c03a84dd07320c8c1de8aaf17a202d414c807102f64b0c07a43bda5ba3e24523407589ba0e641918bd71b7e2adc14c80752fc90c7e3758151070e5bcc189988102e611a41de86a5125e21643e28463063e29541dfcab125ba29221dec3130dd6137427983990d5e4b4423187130bd2162486d831f06462b347c48dd2864714dc35b941f182e0d7c1668235069d0c7e6f38bd91b822ae403a978c85f3343452a8a88837b02c40178469017a118c0de80b108d2118c26e82f9063e0c8ca3c8d04864713749c594792bdd0c7ea3c8d0a85f348e40038cac85ef02ec97741bd995e013e02780b502f61efc9208853279e3164683404f95123084558402f816202f4017804f0a6e120c1cc81bd212e21c4439919d21a64904909898f279e0bdc18982f9063e18fc09b83231f010be629b909710e24674909817b017631e217bccdf10b629542338a7885eb0d6418f8fb503923d22138cbd9267a37020dec1bd04e20bd4352892f0e8e21640b588210ffa1d841e082e902ae0e6c0fb82f685eb09c4241813705f2)) (q (ReplayFast.packedGroup 6 0x31b2138cd711216354205cc53d01721c5c91c8d111a825d64bab8a7f150205ac46680bd09564d7a05cc4630a7a2a645448ab1028e139c958405d800e02c4057804f0732278a027c2f304e202e4027846308ba0d0c37581512546438c02e864d01c50d0e63886e10a9632e474d8ca0809f622429f847b09e615541cc804f0dd605441c392a32de610a4871812d06860cdc02e94c90d8a436cae880e32972002c18981d70592279a186c6e11d3502e6179853f08f609c4279855507fe118c22e80b90dd605441c384cf22421f8418686a5059a224c46087f905cd02e622e8463017210de29f9239086e224c35283d302b612de1b08426886f23143e18a5518c9056ebc190ae817348e453f8a7d1502237c47084e708420f84213836102b6033c9ba83d7108a211c3298655233a1fa4920889b02f61ad4355815702d2059c05c969087ff09c417983ff311214fc23d84f30aaa0e6421b86eb02a20e1c95196f3085204b419b94c90d8a436cb4495d1179e0c4c21fcb971d7110de138923905e60ffc636883f18c90ffe3bf92a30dd60544871805d070e5bccc44853f08f613cc2aa8399085204b419b94c90d8a436c1f880e3120e3dd20adc53f270242bc09f83d302b61a943f487b087af1c5c21f975d108a1ebc21b815b096a4f02179c27105e6330c1eb8313026e118c0458a3f1d2d0f5e91c8c6885e729b413882f31bf6235c4fe8d1885e729b413882f3053e4604634831313162e6a179d23918da0c4c6918bdc84e309c425b97d705e6118c17c8de708ea374a17cc45d08c60ffc1eb82f902ad0f5e03883d685f31ec4920919d103605ec17c83a5016a0c4cc0243ff87fe37046e280b50a064ebc0bd86310d4a1efc3e0919d0ff220f440c82e922f638044cb43ff828e14f403984e724a6252446887af0f621414884919d02f602d4c0342f3afae0bcc709829f074a20648ce817b016a379a179d7d70aaa0bcc1ff84d71bc231b405a86eb02a24a8c0bd91392be6033c3dd83df18aa37b226bc53d131606245ec83131a190ffe1ff8de11b9e11d605a815e87ff14f414f81892fca01cc6e043d780e6341c1898bd285e70bcc1eb8de1016a05ec3dd87bf233a4424920881902ae316c1d280f109464d5422b8dec87af14f414f83a50e060624bf288171032128c884919d086e05ec22b80ed1bad0bce0a382f31bc23e446e742f38a7a1c0c0c484e71b8101ae273853f2e72316c27b816902ce1ec43da86d50dc61b748ce8835099e05ec3f080b90d4a1d143178625085a4d2c03583fe833b14f460a40af8162001c05782f309ae13fc2aa8399036a0f5c23d84ef0a861b0c24c951b134e010ca6389071b125ac400a8127033a14ac23a43d789fe32941eb95de89ff5eec537873931061d8c2aa8399036a13fc23d84ef0a861b0c24c94c7120e362400a816f024e52a40ce83910a57038c37584d307e20e5c267855e89ff357c634836706262f6cb4280712ff9135e1798532895f2be46b542f3815e02c400384af05e510a60b9855509fd0dae1b58429074112be26b97bb073206d48f08c6885e702c41cc81b523c214ac63880b1073206d405782f30e2e423c43791e9119604fca0784ae8a5702c405792c105e70bcc1cc81b523c231aa179d239199502be0588007015e1514179852a8b770d8c1cd89ed102e13ec597431faa360f0c24c86c30a86494431b985085e716ec2f88399063e546c1e4909105e517c62988399063e519c54c45bb87320c7c666452b94da14ac6528df71aca05acc12452ba6560d8465e852b19491666271908f10f638c452f88212f991516057853381620e640da96ae8a5747c4aef44ff8dd625e226bc49911ca12a66c48298815f02c425484d7073206d48f080ae89af5f5c1cc91fd1a4112debeb8a76895312a417580afafae02ba254d7d7199910de2829200831302d40c495d484e35f5c66240b1800e02c413881a912d211a4a6c8436890f0d9cbac93d4886f117c6528cc30a7632fc9d48cb08853205cc26881884e3001c058842904e104b637584ef08f604b2138c43704e213bc23d855508ea1bac0a8831318ae485c847887b104221c43fb84e30a620d841b3830d17260b341d282e503ee297a23ad2c108ab543c63044378782109a18cc72106ce0c62214c007016210dc0b982710aaa11542148361242d11563b592c118e24b048478873248221c48e9919d10de47a438b899b2316164c465889b0d5604fc25a8145028212bc0bd815702d21d941b080270c0a4e044ac89552696037432a8c66886f02c43b580fc885313bc23d872b0a861b0c29394c90a460d3c859835522ed03f607e8427acaa0c621ebc87b10420f5a138ccbd211e21ec410827107af0e7c1e7c36718f90c668ee839f096a12949714271af7632941388c692546033c06e831884e35eec1384323903e0e7a18cd08f10de442465888cb09664d52138cc191a2d02c6058827103525362177c47b2da2445a138c0b1000e0f3c66240b1800e0bbc13880b085331264361854308f615540b9872b06461d6c3ab8355222a18dc24a4271999a331417b84990d86150c277847b0aaa0e64a6394c9024e02bc3758387025b0c34189831881630bbc003812d01620f5c277884104e21bac66682f306260a64352847b02a2155462b84d307be47341b0830d2992144c0d280cf01ba) (q (ReplayFast.packedGroup 6 0x174996908f10f62084b47831315a5096624c951b00861b0c3958259096e0d3c1a483132ea20d5461b8399069e0c4c16195d91f5e3ee41718f8a84b31cac12c91cd15f60d841aa834885a3248c585816505260b441868e0685a312646c4951b0786010c48390c92d621b0c2a184ef29920e640d98b0b02ca0a4c17c82d11a5e487a168c4992a36010c361854309de11ec39982d085f3059417c830d86da487a17cc16518a62fbc6ef42d187860d5486088092856429412e83132d12596472342938932362424c951b00860f0c361854309de11ec2a993f30e4a5c6407393d90c7250ac16f870513b105561cc8ba6815f013c00b8007015e055497f82932f762bf2149c0b11625096614a8819233a05ec05d8b6882ab02c4b5e8b212f762e02058d51b07861264361854309de1b9c99593f30e4a5c6426787130eb6183c8d580b1070636242c440b1865a4862057c293015d017629894671675005e027801700ba055405885310b31055605892ff144902c658580b106850176003804f002e0174b5e853102ca0be4168405d80ba0c341cc815506d60e6c5928259164d0dae1cc839b25820daa1cdc4ef0aa61b9c568971d2ed2079c35e88fb23ed0556277839902aa245448b86e715a25c740f38ed480bb017458f915b16e50c36186839b0a62465463692bd02ca2a1c0a184e325650e6eb5e830d961614c4186915b152d0c368ad8a2684b31d8c0aa9239144e610458d405d82ca29b402e98251949079e27786c50bd21c4a00bc04f03ce0c3400b825925fe0d0a12cc399036609641cd8b11211e21ec41083a50516423c4388531233a21bc88484e31196226c52f817b0966141403280ad2de211842338b5100ee2b621cdc0170721096600b831304b10e465c081bd084d096612c82d1a5fe59748fd82d084b305541b5825924722bf21b5d15b164d09669608b2482ab09645c04017802e02c697680b0802f0e64568865d0cc2239c373855309de11ecb8e86bd0d8a47dc00b802102aa134c23383f486cf2da491c8b1a86c70d14a36834a861b013c1cc81b3061a0d8c97f8367170a2e3484792c110f62c9441083132d1e2b8a1b3cb0d211e21ec410887123a6467443791e92212138c29888cb1136297c974817b074a12cc25a850500ca1d0c056828b0cee048cb788fdf2736112c5b8436396160d0e0a183431c1a0db4b714343acae47ea186c04f061a0d0c0588acf24910d0e1868b1106860d8ca878b3486c7138c8478871233a0ef4a878b2c868714c41cc81b30686232c271908f22b6297c259886f10e221ec6368065221246744109683113605ec1d28505015a0a2cb78964f16d90d0e97684e3211e21c48ce83bd077d0c361cc81b32d5e0c34665432386c222e2186cb0b2d7a0c34663431f90a21cfa186d6830c9e329c31483132cb2229433f42d1a32a347a0f3c04f000e079c058c3990161079e0f382d113662c22168c2d1061a465468c430da36e0c348ca8d1a861b059429882f9905a0d8445b42d18a6227bc416836106450a4e97f915b163d079e6fa8b73073202bc5f88df725da02c60d996ae815f2dcc02ed1951a2d013e0038399016202bc279804f0a820174361951b085202e413981e708ba118c96892510fc215dc7528359062e0ac4338831e84e7546c36185410dd6054487184cf080a1f820f3c0b90932546c02183c9073210a436184f3072204cc00a815b215e0c5c9a3845727561c4c88286d50dd209cc0f38293044e0a2c16883672dd90b461b58c6d19be4e4438d429385260a7c16885bb1a1a14ec61e89ed019e0d8485742d19aa202d49d7850b1aba115c6a2429398da35c46f0814727222004850427384e63504b76427395322a2455c8147214214ec3de880081731264c4484a880bb29b402e91cf017209cc1e7842684e70c4c17c40b98e56017409b854109e615543d1405d80ba02e422e830d01a225bc93440b980ba29b405c932b06c202dc1cd8819233a05ec05a8ca4816f0a7c65f405d94da5f5c02e854d08c6329424280b5052602dc53682d118d1017602e89e5084d017609b8a6d0a8237f402e829f06aa5ed47af8ca504ea09ca186ca6d194a02d429d845d08c60d0c18683670e42129c3dd880702d64964c378cfe861b152c6718d3b061a354a1a1cd1b1aca372c0a3982f094d0be66b28bdf02d63eac179c53b194902e653680b92f760c6467140b99bfa346c6b2829f06c605ac1cd8819233a4a7c65240b78a16372a02eca6d090a02cc1498dfd0a1620cc6e587c108ae20f46528deb0a7602da027c007016202bc027805d01720bcc215842685e70e642148cd884e311ec86840b9815e017400380b1009e0e6405c827108c60bcc189808b06b610fa179c27108ba0e64214804f017210dc17c4271873210a402780b904e20bcc24380b92e26151c68a42f3873210a41799759103259ec66942f3873210a4643427184e20d0cb89918118c109c61798270885312ac21440b98a7e11ec279855507321134231845d095602e43758151062644842be808b06b629dc243901f201a3ae40f68a38895714fc231988909e61b9c3ce84cf01a65c74c1586bd2cd511362148a77090e298a214c53f08f6155437390e101a620b43ba8193032e185c226852687ff1a949d7434386ce5d6440c88cd074256d414f8c6c85e75d6440c925b2cf6) (ReplayFast.packedGroup 6 0x1694c0b43cf8b6a17fa1e1ca5d1ff203c473d43bf8a7e13ac1448281013a5ab2146c28d29b104a65b18b3502522db21dec09f2d590e861d28819233a20ca094c0b502510e0e0b28b1285375c9c3d7428d8706096414683a105362c421d0c007171a3654657428d84b214fc1c1828d03520e8435283d319b2109c1b0845d02b50e860d482590706001c2748cd9289222d453a439b800e1be429a4395885633621c9c2930dea21321c1c28d000e034c37c839906d73c6c1b4d14d06350d96003853f09d659da146c28d04b23342146c36504b20a345ba8cac851b0a3412c8c8486cb0d940d4836886cb0a3412c8c85231e2c42146c365051a0964668825906d6001c36b8401011a59ec6df88171032115c8f4919d16f237521b5c08d195d0d96146836506d3096453a43678cf641a21b2c1a908ca117c09080070df214fc2cf851904b219b41b28b8523b2384a1b2c69b20aa5dfc84042f5a48a1992146c399051a06bc29f854f08f6001c37c831b02e61cc495184512d050a360d4828d000e0964a6e87cb214e2c42146d2ed18e24bb40d480072d3a2bf212cc007045f1ac440e85070fd25a6c4559396800f005c0038534831706bca6c412987fe1dba046c0b5135259ea02ec62d13d1001e00b80071982023400b812919ae01740c58b0e80bb005c0948cd7195602341178cd504b25b941b28c832d06193c29e8ccf031229cc22f8cb70842017442293f708ca327a12cd2ed08ba320c65b84692cf229ca0c5c1510de60e348a6982d0a4a1cbcad781a4825308bc00b825919aa2c3c4be89810a7a05940bf87bb0252062a12cc22f011a005c66a8cab04b2333ca6c883f035229ca12cc01702a20234275846914e602d4a4187b1108a1e94146836105ea4e0406790a9101602d400b822f19aa14f40bd81570f820194039883d193e11642fa881104b10a36a4193d4845f0a341178017161e335c65592890a760c8a146c22f002e473c66b422f802e0a341178b0f11aa32aa146c08d002e0a3453997ff05ea109a146c367002e333c655801701d6240c61e983b05190d9e0468469002e29cc0468463002e32ac23a8c9e851b005c17a828d0742005c40c919d195614ec909430595f23472168c5510dea4f2a12cc017196d079ea5e94e70505023612c8017011a079c95d8b0e811b02341684259802e096404681e705a24cb4641425984b20e64973408d860a079c04692ed04b10d0e282889a8683034c8a6408d802e423c43790ed068202346414341802e2c3a186c6c721810c16069914d04b3079c8ad825885a3005c66b428d802e320a12cc01718dd079e00b8cc8815f1b9c0f386bd04b10176314883b23a610bcb32873e809f1a941734017800e013c00b80af00b9096637380d32cd502be1cc8f1b05e602bcbca8b08815f0e6478d8cc509e60e6478d93170a2202bc375825905e60c8c3bb40af87323c6c662825907323c6c17980af117109661cc8f1b161101ae14f8a7680bb013c00b805d00d60a3429f84f30732096416886c30d7a1b1414d8cd321c220b4069831325da0e540d7844706b60464a8e81210f4e253c600429b82ca0c320c5d1e903150966027801700ba01ac146816504b20c1418686c30a7e0e6466c90e106264bb40d7829b02420d6c822431f8a764bea182c05d002e013c168806a8587453cacf804309e60b0a12cc04f002e0174035828d060a1a9412c91b90a7a05940bf87c5118e1cfc657425984b20a32182c53d00ba005c027806b051a059429f84f30a9e0e648a7817f0f7643b41e994c9024e04b41b08836851b0a3458642f9860a5ad2146c28d05a21b0c58842d18dd614fc1cc8389099e1f82161d3470e250a4e86d90b30b110a36375853f073253641c484cf035e117c1468b1316062c1c91d8b04851b1ce4375839925da21dc1ad906b0c522c120cec817103244248ce828c80d7005c02e853f009e0e64035819d23aa1b0c24c951b071206bc09083d300860c5c08f801507b24eb4882856f2965067646d82932d8605948ca819d0d4a46e418f8d0c833b567c1e4819c852714fc1cc882d07120d848c982591026341212cc82d06c247ea0cec1650a7a05fc3e087c5025220f44638d0d0c525a92094c36d0ed21f3a035c01700ba14fc23d854f009e0e6403591d50d861264a8d8389035e0f4c02180b1062e117c090812928560f649d697f50ade1cac86e83932aa206746368b8715f22cd20cece0f2efe41c2035c01700ba14fc0278399033a2e146368919123643841c481af16aa117c5b18b6d0a920f84035419d80ba005c027839929b206bc12c829303390966bdd8259164906760ce8b8c85270e6429f83890dce20b426783610fc21a94588839f0fd2206212cc45f08ca09620cecb2708ca2d6c1b384e70c52067212ccb19163a48ec58d405d800e01740278b0904b24e74b724259961205949769711243d0176003891100b9055637384f32a0a0d02057c36106ca0da4bf88ce280bb013c0038b08802f013c00b805d015e13bc2a186c30932546c92892d10786010c0aa86eb03ce4baca03858082ab546c1e184ef0d864b442a1925109320e640d980b11b12532431b929d0b021cac2d783932aa23f447c782e31f7d02be027815480bb005c0278007015e248c168839903664bfc58684992a36010cb5886c30a8613bca64829304b2)))) (q (q (ReplayFast.packedGroup 6 0x5148a38562828b0e6c0358399036a47841e0838d0282156c9db8163250a60b41cd815100d60e640da81a3019e001c1d2881b2482217440c919d102e4424327814109d24a0cbf2947b02fe310425986a509f20f5422081450baa2af20a2c44b1b850506281839b239e19cc0a8824100d6005c1cc85070a320bdc29180eb000e10fc439885d0dae572c18c887b104221c48ce8531074a25744b088cb0282051404d817b02fe07f401381690549148e0358399036a10fc438919d0a6247341b092c7033d14661cc801700d60e6c2818507239e0f0603583c1084e3332283d1cf06aa1cac1c3817325464784b6d8349069606d416a82d310f20adc1cf810101b64e1c01281cd0641140e281839b0de6136c8e683610db5140e1cd84db0a060e5697f8b1100d60e648e692e70729140e26d9601000d03f603580fd1999136e035825919950a969d982a489631b543bb44af80d62c2a1d0c4af1a3d0e7e06880dd11ce24221c1ceb101da3c9207ac0b301e90d9603591cf19990c7e01281cd266216f411342f38a6e0bca146c5d505190a5629b8295000d0a7e1aa97b52db6429214ad1bd096a136a149d6ab0dfd01ae003806b002e51fc2b1428d8ca21a0444e910923d222c20adc72b1e163bbc3a88f130496187c77d40bd98821efa037c07327a6055a035c06b0a7e0e640378388811b1b5c146406f80d6119403780bd02b60c640468a62851b10843288c1d29ae12cc90593c12dd62112046c319011a31e20adc0bd000e13a4037806b08ca0a340ad808d0526473c530882715e10a4e003808d0a7613a454c921325621eec3df919d096644246208819074a115c33c920b1575056e14680170732056c65740bd800e13a4037853f00d61194146924f311213ac23d854f02e61cac05e84272f760d8482582950526298214ac00700de0a3403580bd084e0d8436b853f08f6153c39581730a4e13ac14f88b50742426c1aa86a52992148a05ec53f11421194657808d14ed01be035846500de02f418f82950632320218fc06b08ca149214accaf158e35c429d816b242625243dd87bf0f824674884883d1032019405a853b000e13ac62083a50ba203c422b88111bd902f600384e90a7e01ac232828d249e01bcc4484eb08f6153c0b9872b114202f421397bb06c231b4825829382a25a243998293059a5324352819d9846512205ec173000e13a4927847b142e32bc56380b502f61efc3fc924118b6535c636813f2d120e1c3998293059a013ca64406b800e01ac0ce91d906322bfc0ce84270ec601ac2d88007033a1b5c05e982b051a6224275853f08f6153c00b83990baa495462088b310361efc4679171052a0e9497494d7090a1d9409f83550cee41ac18d86392da21ccc2c485c120d1067605e806b051a13ac00b8399063e0d9439280e70a32117c3f086a525b60e0c29d85350e4a001c27496692512193c1b096e90a0e0e7c5a884b103390e0e69c918f169d0d9600380bd00d60d94274924118824bd42ea8b5a86cb32bc29d87bf070605fa18fc007051a13ac29f8399035e466c657853b011a28d4558816507fa46b205ec06b000e01bc05e8503063d02f6295806b000e13a4037828d08be0d9439280bd18da59a4944864f06c25ba45b18b5516da2cd429d850baf6e4fda1b2c0170a150c7e00384e9170e32bc0b2831e80d70a34275806b03524c9a035c0070a66151403586d706320d94531840118ed0d96299854500d660acc44836514ce023464d4365800e5eec36b828d09d611ec2ea83651882298440d87bf119e13640a88733052a0e949748a6b05a212143b290a506aa19dc8354545851a005c1cc815a80d7001c657808d15621754620806a8a6701bc14684eb0a5606a48cd8cd306325eec63697ff190114ae0378c9d14e232a40af4525800e13a4037828d0a7e22848e78c6d0db2316c4c987af0f621ffc8ce909f02f62a4c05a8d4a8a3313ac29f828d000e005c1cc83fd10360c6cb6b839e8a170e6496d4503a3b22c320add1cf063501ae40d806b074902f60a380070db213a462d87af0ffe42846ab850b1a7d01be1cc828d1e360e6c8e7845d08d2118cc4480073056056c28c85030a7613a4531816b063223d447b8ab11576108490992b112921eec3df87c1308612b425a8141028a01bc88487f910ba20f405e93f70e2a1c8c30595010fc21a9417487010b22174c1fd934b011e3eca0adc53f09d60a34231845d07323c6c1cd91cf311260ac23485190a4a14ec0ad816b063261bc651415b800e14ac0ad94c70d4a321c36b88b5213514ae1b08427190d149600384e9195e1b5c18c8d391a8e22d403983e12136055c35287b5243a20d4b80451982a21174275853f08c611ec2a781730e564a8c1c387330a4e54040528393084a15e4180941909a5142e2a4884a8a0f0e7c872909a8a072ae418c8a8e89ff4e944c344f789d614fca5e80c5120e1f3226bc5b90cb107760f681dc8853146c21444b78b1a1cb2255c3b10f1d12a6125895a894f189c333448b821e270a243c4c7138111d613289f488b300a42d5444d885a1b3221dc0ff0ded099e133843a888f16444a9403f807e4d1a21fc55d000d005e37c8016886f4fcc32d865d2eaa03448d1442f821e49f2215c70d2f5910a62878bf684fb21d413e440589d221821e0c3c119990fd62d6848a87b3) (ReplayFast.packedGroup 6 0xad418c890707de038419b8f2704b203b47854337a92e0c7e29f89b882cf2cb459589051202059c58a43199eca3a5c0798ed085e3525c29e8a01146a0bc45c3818916d10bc651a846316d22d6c27f84f70d910a560d581c7a3be525a0b4c169162205a40e3813705e1071e29e8169140208bc518829508c6071a14aca0114622d5c0398294838f071c5c14295940228c45b284ff09ee4c1a0e3c18916c905a6a4b81ab29b101a60e380690201059e27387170a7a5ce462d829502ce05a43d883e507c646748e987e902f61d0c35586b507450a562a581470dc20a52034c069002d0c1627b839c80d3001c03483051b4a0c64553845f08d2366c6c88db310aa11946c1431980d2001c1828da509ba0c6467b8d91016a3e240bd8d830f821ea41898463179636cc14e807112810c660038c5b0f6246740bd80b51b210c16012871730fa0a960038c8e85371b8438b865120720a6c46784a3311901a603481bc8527139c3d641bd800e325a034c025000e06f40a886eb00d20a4c15284652be62a7429c8a9e854b009414986eb0e2e001c152830508be3232182c67302a21bac871853d0a7e13cc2a78007153a2a7c3148743118a1f0c909889b1516058c951838705de113c096833720d50a9633984350ca20a940d497ff06b619b47e44293800e0a4c232846315450a4e0038c930dd614fc00384690626133c54d8a3b0fc201dc14942a5800e2a6c273815121c60f7c328829b060a12d46168a8a80d3054437590e30e2e14f4c44853f08f613cc2a7800701d601a418c8189054a4ed4b44831f1a5205ac7d5831317810c7e00389cb02e64a8c86d8396854b14f40c480eb02a21bac87183df000e13fc6bc8073054a361c18f835b1d710c7e22492a286330f7c29e80071b1a49d405a883102f61f043e2883d118e1d04352959f07923ecc6cb83eb1afe139c8ff4305a546033c1eb42a58ca20a6c25a92530f5e1ec4884919d068610e214dc71727821d942829201119901a6375853d0a7e001c1898463099e1f8435287e90e821ec446287c302f602d44e489cd00d22f020dec025000e06f414d819f054a119453242a5800e0a9454d8d7908be14e46bd42a58e2e14f400384e7054a117c53d8bfb15390a9627387170a7a001c1528cf117f6361a152c4e70e2e001c328923b07c233bc3c485012e710a6e2a5800708d2118c53d845d1536051c3708a9f09ce0f8414acc5b05365ce20dec0250a7a001c0de819f0312322a0dec0eb0e2e14f4003867308c6117427f84f7037a02d40bd8e850f8a01cc4638d7b07fe1d020dec717000e35e467789c9139a361c27386e1037a316a149c6a50fd2612212ccf75274a3ae20e3c1a5000e36ec1178db8837b14f43d787b123d2474c3f492750eca1d0c3558af2834b001c64a8943192d068e70583051ad1067e0038c92833b06ac1dc4145872e0d2c1a490e3046a532437a92f281fb001c07e4107800e3252080c007192103f658b8b2915f22d3206dc0071ac234c2035d7731d7100960038c98802f2c04003c01725fe001c2818725004a1bcc00b814302ca4f6c8c8400780d60e6400b81870366050c0b28107000e31448c8836d18a62b0c05989e0804b01acb5e8017804a036c07e80d300d6005c1cc88cb239a0c6409f836102c6067c0da853525da4e24327831e81b7009406d80fd0732041c1ac843f10f62084438919d10de47a443980070a62232c8e6950f06320e9409f84b506c2026c62092e902f6058c14581fd05ee06940798765015a4f3433c952317e64c047ab96330e99036e01280db01fb10fc438919d020e05ec57380bb1609036e0b98555087e21ec41088710fee467443980070a62041c00b9491239a09641d2856306c2026c620817b051601942e8839b072a1cac16b944f069e0b3417281c72aee0bf4113402580d600941cd84db239e2c2a012c06b0722001c00b81a301fa0f0495191e100d60e640da810b01b6040406c839f09b61cac1c3817320961554083800709d2150c16b944f069e0b4c012819d2cb6051414986a5105e53ac4fd419d81fa0f04951806b073247840da84db0e560e1c0b980d9020e155416b944f069e0b342a1847b01ba001c2748ccd033a1a949694107852a10fc43d882110e24674298839b037a1bcc28187250aa601ac1cc81070366001c00b949125fe473418c83a50ac60d8404d817b02c60a2c23d85430efa019407980ad144a11440914295837a041c1cd800709d201ac25796e925da592a0dec06b0732041c0d98503037a14c421f8871233a3f341aa880e837b01ac08381bd000e13a4b748427170106f6b2b81bd1701051600384e9096a4a0a0a0c5551109041e1cd85030282054400b8399028a0a94c16838d0c9e0a54083831f887e21bc88488cb2a1e0c6425981630a0a069406780dd088231ea18cc91d087d0a960a2843f10f62084439885d10e2467443791e9000e050414a82a505ee1b5c18c95cb19020e94974867927050a961cd85030aaa0d54395838702e64a8c1a580dd11d60b5ca454295828a0e6c0a88522828b0e6c0a282950ec61dac1e042958a060d941cd41a38ac61acc14a410782a20e3437996f30e4a0d540b992a323c20d24b9980dd01b2041c06d810b06420b4c11a80d1063e19aa0a2c141073601ac00b8399036a156c8f083c1074a4edc40c8163233a)) (q (ReplayFast.packedGroup 6 0x440a2416f9eea2e74537816780e254ac75c414594de312c6668c7f1992331c5ce8cb309d21b5c2eb923d0879041e2a1847b070205441ab85550e5605cc8f092a30692069c1cb830109a63dd4246923681c30d5c070949701fb3dd48c680bc81c356e418c854306ae0df40b98f752fc648da010c48506ae525c7ba8021231a0c4405ed51b0d8648640218ea5202a317a010c48506ae525c27597d91eea0fbc48380a11402150401080fd01c202f427597d9161d02f627597d914020d5c7ba85410b424114187952b1d725ab478580f3145e28a4510853b02d607f405e817e81c30bac6c483ef120e12141ab80a1140262242a0872b246e0decbda80e109260a7c31c90c920ce16cc04280411d7240342cd81dd0612407a07ec357292e536427597d91eea0fbc48380a11402150484492f120ba038481886d7075e0c7483180fd144e5ab49018b1a81fb41740a382ed2532407c352820118bd038627597d91b120fbc483835701422804c448e6f0a82153c39592372f6a124cb568639214a419c78580850b823ae4834978707f628b405a8b4e80433dd45c58a3500420c3ca95989115c900867ba9089164e41740a386d9059e4a64a2d8b3a802f01a40808021002d023637586c3058501be0038a2b035e47545a48c4d0dae2d0c78d8b4708022cf422b8b3f011a2d02010c00717ea01bc070948b000e2fd403780e10a8213ac13981450042117c23484651932041c00383430dae324c645853b18ea05ac39085e30eca1afc6bd4021800e2fd40378273064203840a284eb0a823dd40108907154a363cb56920281c305442a7800717ea0d5407081371c7a03f427986eb12d20c4c26987b91d2e059c20487130d4a0c14003807117822eac5e1816b2a19059e0b38a3b00ee2a6a0b3c07300e22efa07ec0070ac603f422f846908ca059c097c66d06863e0a07ec537000e03f40978c4d08c634cc55284771b01059e0038db91b6a1bf46c2412f8a6e001c07e8c4d1a662a946d8816b0e4205fc4a487bb0f7e01cc8f492411b024afc25a876508ae560a07ec0071a6e27546dc40e1800e2fd41aa8273064253640d480211b7234cc552836502d61c846d88d8f05e214ec94f84570f76366432888ae804353640d481e909d615040038bf501c203f40108a8b15462a7429d808d24262a7c3df845707fa2a6a010c54b09d253640d4988909d611ec0a8854f000e04bc92784572d1205bc0b5872102ce0634046929f13a21efc2af885d2dfe00820c6c4e93112001c4e58d870abe194401086a51131059e0038d9702ce36320b7c0071a6234ac0468d28825f1b5ca6c81a9000e13fc27b812f08023222097c0071afe1b246c640fd8a96001c231845d056213fc27b80fd15162a7c54e872102cd03f62a5800701fa05ac390812f1af235ec0b3c53b0842059a097c00700e6055c7428eb512921ebc05a80ef09f244249ba8d8681fb001c69386c91a51038624180071a6e2aa40b580e11b6a03f41e4959f0d4a04bc4cb82e9195e06343fd412f880212d4b3040fd800e03f46c28457195e3674210829a81fb100425a840281c3001c2318d85195e01cc74e40218a9e15041e9816f05ae107cc4480150036453cacf8043025e00841e4827309d611ec0a8800706da152c36b819f01c205ac39080fd05a2108c2c4924f06ee0cdc54e4377800e0a6c2008d7881fb05acacf83c9000e03f454f8a9d0a76178a07ec16b000e03f414d8d8681c3001c0708a8a86db001c69b816b083e567c1e4800715520a6c6c9436588c60bc21a1cc930ca232320a2d88909d605442a0854f0e5605cc39997ff070e4a8cabf8144866f14ec0b3430593122a2a178c007154a363c05a84ff060a360214dc53b016a10c494f416782d6484c3dd87bf102a490425694d681fb3074a6a95bc81c311ec0038d331a621b5c2008d27249e5a242c48d2908460234695406f8a8201bc07e872b06aa0c6c3ad8f7501b71b0c09b406f863601bc1aa80b9291501be18d8969000e038414d8991132a336c53d816b00de33cc29b914712921eec3df87c100e6490441e8ced08c6115c06d8cef02ce33c2037c0070636546c3618cef079202d403793af19da115c678429b800e2be463a40e1800e33e469b814702d60b3c0708da72f8e451a070c007155213cc2a084991b26241c90c80b52d5a3c1a034c29b00d20384585882f05e20cdc1888318866f0df41a8833707720acc5374337834e29ba178c31105e20c66c298c7e85e30c541a880eb1eea0fbca958eb900e22e7214dc06901c204a214acb7f1702250c5be4169988e304c6b64129999608bc66440e182d20a5407081291466053e5009496825324844928b8d029e2e140948b67016a05ec3dd87bf0f82490441e816708ae2dba0b3d109016a14ec0038651084260f4be0920b08661c8438f84a307ce188c62d8376829f118c094cb67016a03ac5ac8073292e13fc27b8e8481c305a414a82f101c2525c5008a2481c314f418c80e115ea062457740e1a92e280429f84f3029e115c09483511eea241c1f796ad01c23c2c79380ed01de3ae48228035055a020a094d49708ae14f4094818916ba0a6c1888b1a829f525c500814f06a209640398071062a2b5a0a7c31102ce2be40a78b1a8633525c500846309fe13dc18c8aed1cc60e7218cd4971402118c27b84ff08ba) (q (ReplayFast.packedGroup 6 0x1747ba812d120e090415c817d026607440958023201a039c82e4023826636240d3839f004605c4a5080f882fb090401d804102fa3c2a0c6c0f502ce005c02e8f7504820afc0c5c18b244e3f8a0c5c907048258cc846823b141d05fea5881a703460e041dc415781ea059c00b805d1eea04b41208e0b1c1a055c35881a720de008c96a803b1fc503d600b805d1eea04b44838241271e03d4785417da01a0954124906b02d3058481a4167802e01747ba812d0482001c6d68daf128636ac0b38da90c5619248354167800e3dd40b380b9120e090415e85f3208a41a40b4900d0bb609440b0906a82d3491410c84672f1235f20b3c241178a0724313900c825b241c09b824129b20bd4070938f025a05161db8fe281c313ac29f94d908d2046409080e0825b0904483938f020e3c2a07cc3a11c19008e6c48133004614f40b894a1034613a44a18168817309040038aa1036a02cc79a80f91db5017602e83b328aa01741d9801701725364188830f074e090425581451e8652a43138f950392093c56e89e117c5039e17181c917ca2b745f38165239502e605c81372926017205cc01700ba02e4120847b01ce150c09684ef09321b0c50994c7062a049c0be412d86a6068c274978b02ce04b4b0f96e8825b04b45c04167876652a40a240e782ce039c2778017048211ec02e80b907660c542538f4307de4bc40bec3ef074e0ecc3bd81451c9e3e54095963f03923f0c7cf82ed175105be29e8251049e26dc3a14167802e09041ae805d076652840a2415b83e23f9a0abce0b17025a7470640e780ba02e40738cc91286332a0a2cf4309561d9c0998f950076093c77140f9920e4e3a073c0171a42382c70686d909d214f4358949f0c62377a05cd495063e01ceadc806f8a7e13aca67405d802e0174080824106b20d7c037831323aa150439582412b8a01cc0d7808d0232048409b8ed11eca093c7a640738482150439595c5000e5ffc13981371e9a07240649215147501be05c824106b201bcbff800700e6158c26e8c4d169205944d592f480e709041ac806f2ffe0d7c2a0854f0e56001c23d84eb05ea3c6c232932701ce117c08c87e102b61d4405d89db1b1e35e46c6828d1b0d01be039824106be001c037818b0ac631340b3817c80e709041af83592546033c00381450ac6313455280b302f61efc920815700e6360422b84631b3203e46d8414582e61cac1c3904b02a21504a2e854f0482001c23d84eb0e660b5c0a286a50d8e0e4c16682e70ff61fdc3e19171115605eca3d816781662a920a2c4eb02e60e1ca64944f069d02e6120835f06b2001c6dc80b915525ffc5a689e10176364a05cc00713be27742a0854f016627840bd9763169a1efc6d3838702e6054442e924108f613ac399947b02ae1a9403994c91b0a493c1c9405d802e0404120835f0e72001c05c831b12d2117c234846502ce051c02e81450dc22d1c59e8b3f05262d0202ec007169a364c6ce8db502ca01720b3c00719f2051458b40b984820d7c1ac831b23aa06bc05c81370192041c76840e1848203820acc1a723c105362b9980c825b2ccc57c8b20820f001c05980bb153903864a793012da2440a012d2d52019005e417814d002e0094083812d02b203846654159802e0094083812d1992050c0b294d7260a1ec20a6c017004a041c09691fb2d3a33241889622825b04b4a4b814d01c205647ba83ef120e14fc50084eb030e4ee479396bf08ae5ab412c8f0b01da29d20acc53f029a43840708a0106a20ed41d58a750286321452683732b36129482687af0f76280c0ac414d82ce053450081871eea241c1f793b91e4e05bc641981d0a7632aa0b7c9e114b6168482280ef14c5059e0a68a0109d614fc2a7818702ce1cac91b81911eea1a9431c890707de0084b09808527723c2c75c8f2701da29ca0b3ca0119aa050c0b294d70f62467453a929f195905361ab835119aa296c642412d82ca226cb4e94970f761efc3e2853f09d643b492088c726de224c352959f2992533c0968c5f062a446a096ca0102860f6a083c017004a333409681070622525c0968a01029a0d5c7ba83ef1eea0c3c5d2816714ed053650084eb0a7e533c70a8acd029a04be2d09044825b525c083812d02de04bc070c35701c105be8c68cd8829b059427489e101de03cc85e412f9a4a03ec6bb412d940229dc66b984513c1041e0b2889b292e1eec3df8a0121da49040a18a7724a650c465184571975009600b8025020e04040a6812d026e05bc0c38007037a4754c4b81af08be04ba0b7c0071856323a096c14d000e023464b814d0a7e13cc2a7816523f6226c1b087c5118e04b4449414d800e05342b191ed192905360a18187000e069478d814d06c2325464986d729ae4a6460e86a5191a05bc1b98c7482df14fc1e9800d003613acc34988908f61cac1aa96db0ebe1c14a15414d8286059400388b909f642e436b8c94825b1a941e994c9029a04b2083c017000e0094083806919e9041e18d8107028b05940c3800700d233dc2a091d5312e0e240d7845f18da33b46788cef0a7644d4b4a817e820f556c8fd40fdabee418a034c16500d249bc3dd92e881c3525c18880fc817b02f424c406986ea5812010c47b0779005e034801700422c2c0348017004220bca4b80e106ae0c44083830f1eea0fbc1ab816f01d6) (ReplayFast.packedGroup 6 0xb0a1feceb920d616348228007201a09440148459171e22443ed828901e221a479385df12765e221c8d04520d6001c1c883fd1d721a24835904507c62e3c339800720da106cbd88f2700a2570401b828887fb0f8c339839f0d1241b21f1c24104a60944785957b20190e460359044871b00dcafd43778056066215ad113104509ce385871100a646bc0454257a8860e441ff8007080e3c2c205867304ae1be41ff8007080e3c2c80f906b071a403415a869320d216dc2c685dd111221b41398423147509ce2c680b3016a0ddc139438d8ce61be412a83e307f9095e1ff84071e16407c835838d084e0e442d0841101d6001c5e4842d07461e443c98825089a419c87c824104ae40d4441810f1e4d109e1c683ff000e101c785901f20d6403412a963b171e1f643cb842701d60acc5e4842d08220e8e02583a2885b001c1fb96cb117d109e1c8838d87fe001c2038f0b071a102e15b82bf17ea02ec5e042b58ce63c2c80f906b1d72009c34990690b1a102c15a8b8f21f202ccbc481988817001c5ca43ff87fe102a095c12b13e1102e7e681210815107e1db82c887ff407c20f8eb904460ffc1948423856a608220fc1f507f910461118eb88817168416443ffa03e0ffc806440983a607442b88c3e880f046c1c6c38d0651100e1d6831129010ffe0f783fd8d2641a202fc05f1fd90fee2e4956103c6004c976866e87d7168c88f43e7870e57c489f43e58c125e6a03bcb9700ed0f8e2db85910bba52d401643df83be07840098e5887b713ac2be438387063bf21bcc45f06f103d6475873d01e90f5e2bd85c52f310f56976953a87a7101c43f41a5834a3c7a1e0c0371ce90ef60df90c30ef253f40e7861c874b131428e87748747009c03c43a1874239fc0778e88874303c40798ec0873f444cb6f41a581e23a7a043c5c30e22069202ac05500660454043439d8b2e22540b6439b81e222421cac78510450e4e345842f02ce5cf42e293a687230b241c6c3b70ad90e1e30d836c86ef085412b86271ee90db612d945e86cb10ec7934355a236419a1a7c0ef22210a6e130917e80a3014414d428d88360a32173c05504220b9a19bc4350cd50c7e2e4861b089654ec0c292ed0ce10116bce96df096e16542c9901f20d2419c8378205008a57ea13ac11b04ea032218cc10b1f990c16216906705e3103c88242ed886a1962146c68905190ba60868fcc858f0324136900d04b640d412085571d7207b40b687d30fce0b1caa78f26858f0324120826d201a05b43ed88690fa61f9c878859704b640d4a7b848b20ce41b4163970d08e6407c1fb9157059a41a2000c5910b6e23f4443888921e21f540ed8001210d000eaa68003210d0a4e75c90672f1200ac2c7889f2932552a0bfc30b09a505c60f480331cde39cc08a916f206a05c483481f3203e0154043c053010e102c20c8e9882e3182408a841b05ce11cc23695c100aa19cc34484351e4e407c836894d0fda135a063d045006641ac08a952520ce16548b79035141e05c41fb841b018e41a4793867b129a22343f5901f1116177c2d9896282e300cc08a916f206a4114835847308da10d41498f2702fe253483486950fd6197c3c2896302e105fe339821d05ce1a2402a817f20d90b9e01981152ad5031e83590690b1a411433d803d013204140638261206a1824173901f138a41b434a954b0b6a11c444384351d0d0b9e2db85df10d25e6a168c10529e211ca161c03d08e619cc0ca916f206907b68068eb91cde39cc0f480c103da1a4c80f847108e6170c20b848707d60b0c26942cd8cea5522163c6730d261a2c834906d07f65522161c30b2c5509ce1398634853704240434293806e0144a77821d010d0a362de821d185d09ce304903484b3090422c41698122023c0b490348457155c23942298b4e4f0a111c11d1f9907760888fcc834710b40d141a58e1607920d1c41120cd063683590350c1207a41208223042a08248348287203e53d42db912d1e4d001687887e7187208a41158f27000a15ac30681db20da54bc80f418b986a23b42ed417fa03e1814321417da48a419a0b8c96b203d05be0888fe282d3549c79341678896437a0abc0332c2101de5338077146d01ae0f981eb03e241a4035900c826706dc80640fd86de03f2096c2491e1503e6afb834681eb458411f40e18cf61634c0c40b9800e14ec29e8d90804b001c51580b5167d005e011805d002e09047ba8137120e150c05c80e1004a00ec099852d2d6204ac45685090bb6045c7e6402584823c2c07c802481c3005c02e8f75026e008c05c802f0482489c0038f0b0176362a012c24120d61d6412a802481733dd409b8543120e09049c78f0b016603d405c80e101f358cc806824902d1038612081910eb21d740708a9122a618741d681a081eb3c2c2a1824109d60bd48068fe304aa092483590350d225b44ac540e7849e3e32070c2410b0a253cb91872b0c3901a612082c6805f090417a80e08047017400b82411eea04b40b380f5031a008c0c58907026e39bc7398241057205f409996b103a204ac8068c5f0392271c362849117ca18ac017906a8047063407a8167002e01747ba812d004641140ab80e701f238145bf829100d2588207ccf75048208bc38b8e0302de18ac806963320d5039ea5881a702fe0ee44a183810741008e07a8167002e))))) (q (q (q (ReplayFast.packedGroup 6 0x36cc298873b065203ac15387ef0fce553404b8095102a21bc8474167878e1a52099d0692aaa3ae2089c055206a067c003906b02263c2c1268bf5056e0ca2089c26d02360b0202ac0070002324c003903520d640341258bf505020a1c7398e6f056e2eccaa981df06060bf402a81a1068a03045d540c78d32578a035c5c32a2d01861fd84612a6d017e1ea8184809b170caa9806100bd00e62e483fb22f9009ea9698568003009c0f4906b203e001c026904500d600047858253007241a433d82d11e4e06640634039a0d6411478581e900723c9c10d80c7a0d641147858253000e4034144963b26fa1f5483687f10cee0a8a01cc253000e07a489587f30fae58ec10d900c80034114003901f20d607a401c90690cf6031c793811300025c5413080ff26fa0f9475c4001a0d2407c0f4900d044e03fc019800107ee4eaa089c1e9203e4114834867b018e3c9c12082510876403475c882902f9031e00384bd05a203c412080c31d7100e604e904520d607a401c86730cee41b42de861b02ce3c9c048829b208a00fc8338007201a06dc3ea87f11f9a0a8408c80f1290e3ae2048c241047500e682281e900723c9c10d8195201901ae0269045000e41ac01381e9206a283c304806b1e160244a8f84a92a421f9c80680f30fde3ae4151821d06cd01ae0268a0f208a001c80f906b004e07a403590690cf606341688eb929ea3c9a035c04d00d60a0410d802680d701345079045000e407c835802703d201ac834867b031a0b441b28eb880d701345079045203e41ac013806b0ce619dc836803f20ce031c79381052911031e507903503d20e444418eb90fa60874099406b800e07a415180390fe63c9c3eb843b01323ae40b6892b20190136063901f20d6009c15682b9072641a4035903501923c2c089867520da0a34793804d201a085475c80ed149641ac3168a68809b01342db81e9295e58ea089c2ad0572032478582bb04ae3002035d01f0b6e0ab40f481130cea41b40358213201901ae304824b225a01ac7934113855a0aec600824d2f4e3c2a035c06b09523c2a063c007203e41ac01381e906ee41a408990450cf6031c785825317ea0a240ccc219000e3ae407982ab072a1fca063c113004e07a40cc80c703320ddc834906b0226411433d8007203e009c0f4900d04a20b4479380ff065106661bb90690226407c01381e91d72089c49c818da0d6411433d8007141e0ad2089c027043e009c75c821302263c2c1bb9069000e41ac01381e9201a0954b1d8bf50fb60ac415782870f160e0c793828d20da19d425b80b500a1044e1bb800720d6009c0cc8113042a00cc209900d206a092c0c68bf48333066413697a683333ae4834901f03d240341e7867520da0e1c245903503323c9a1e7c19f057a0ac40644391a08a001c8359035141e18241ff4377800e0e4c822906b06ee3c2c129802717ea086c14443778726009c10d803f20ce4114003906b004e07a48068251036e1f543f882a11f9a03ac0da4195832a089475c419584a2001c1c8906d0d120dda01cc00703d200e4806821d1d720654078903505521fcc3c296df053641b201cc00704a2165c15187f30fae54a40db8eb90072419a1c9c221004d0e0eb1d81d58fb21e5c0ea4199849606621a7c3a107050cfe44191248587149c19f80a70cdd06960d28fb0851b0e4ca9d41d583aa5daa12bc0b314e107561fb84728373220c3e941a3800e29920ccc8830fa605b2035c11b08960fca028c0071545009e12b906b203e4114161806b20d219ec0f98027033200dc0dc8b8f03aa3c2c142834f1e4e17ac028906d07ee068c1e741d5a08a41a40f982c3004e031c0cc41b984ae407c161806b20d2009c822906b033200dc1208a0f04a607546188f0a833341140f9906b0cf6001c8068251171e0a2400082a307ee1fccae0878512d63c9a013d04503e641ac33d8935000e2f1c498858d0b6e3ae414683f9171e0e4483681b91e160a1407980270c3644440cc8f272f1254ec2d7973d24e246ca0dcc1f3171e012c835867b126616342db81b9007a0984afd90350eb241bc304979b17d61a9cc0c43f9a08a41ac1208a0f04a60e8e7858c312af10a3683590450cf60ff2035c257203e0b0c822906b00d60e8c75c83f9173e19dc146906c87f30e8c75c906b208a0f8c0358b8f0512106c08a86c087470b0c822806b20d60f8c00383f9072241b41f583f7081e419c0bc8f0b01e60e8c3cc844c87ff03c4a9843f9a0d641141f1806b171e001c806828102da1f4c3ea90f10fe25b7c83685bd02ce3c9c07882a087cb41b41c8c677073d0dde2de816685874114835867305861be41c890690d2a16dc2c681f32d921774793888721e21f9c1f283770bd6031c81a985b1e150f964118eb8858719cc822906b072241a434a85b703e60b0c1bb80c71e16094c5c782850bd620ac7934377a08a07cc8358007201a09445c782810bd63c9c168d11312d50b0e822839120d207cc835858d0b6e19cc75c83fd058603ac233910520ce5e241bb42c38ce60e4483485b7208a07cc1fe8eb9009641ac2c68e6d1ce2001c1618f0b01e6009c1298a4514820664155853109c20fe43f991ef0f0a21bc202933e8587411483481f320d616342db867305860fdc2ef893910d240d450783e485874114834906b05860b4479342c383e6) (ReplayFast.packedGroup 6 0x1860b382ad05720004030803180621922030c16700020ab415c864900c2525a0b3cf27203e411475c80f1000225b40f4800702ce0c540b6906d2dbe1f8c87887970fde0a8412081710aca17e20b8c3f7081e227c015906682db1a0ca8e94e9068d059e80f90451d7203c40f48001044e317449e8007206a1bbc19f414b92ce0ee2099c2632e75046e307916281df0c240bf4019aad200642e1916d0b3a17f427a81c10c1e23e4aa086e503c9033607f97908183154c3b982c2812b29b45318a6110ae29d2030d3d9249e11ca02fc5910052224202ac14b2f1d00ce30a8033111d01161318615030500ce3958238804f00dc013403196be00c42878521019900c6323861316bd00167d18eda80030004018820100020014018910100aa00cc2e4952f007255840f18061002619bc1bd92a3029100ce0008031000a4404822906b20da19dc0198b9f000200140189101208a01147938aad112e41a42b781fd1d7200dc0eb4045a0d60004002803122024114836800700be0984785804506a9017e8809045000e238c87c8f2720ce0e8c022c5950cee094c0778971223a0a9a019d06b220241148368677000e1a5455683e300663c9c75c80f1054e1fcc3f8878510da011449c82f130bd01568809045000e01542e4952f0072258c14d83a100c2299202ad101208a001c835906d0cee324c8359101208a41b433b80070d2a2ab41f18f2717ea098478580ef054e1fcc3f8878510da00cc75c8305008900ce20d891e8063001400080550062017c04a85c90c361054019917d06fe1cc497694df07de3dd2019d00d00660a24187887e812b017c01881e9201a41ac02a9045000241b410790690d2a025461280ad0b6a181433b82510b2e001c1518633198e1fcc3f787f10a7a1f5c445886710da05b40db82cd0cb25e7426f8c48812b0154000900d20d64114128803120da19dc10786951801017e018900d20d601548228251000a001c0008bf50512027404a85c90cde00cc8be805f09a2081a019c1e920d641141288597000e19cc18f8f270182027401981150189025602a800720d641148368677192641ac02a904520da19dc01881e9201a094400380010d2a084475c913b02d900c6806906b00aa41141288005000202545c78289006241141288597023641b433b8b9e806341ac822859704a2046c8368677000e00c2060c0c11d71025604a900d208a07dc0fc8eb920d224341dc841b25350256806906b0b2e4114128811b000e2fd404a82888237001c2e4952f00723c9caac86731d7207dc060c02907350256835904504a2165c003906d0cee02545e380318d2a2ab401f82e71e4e419c75c80f10061025682281f703f204ca02ad00d000a000402a80950b92030415682bb07a645f2060d06b000a02541c38f0b04aa00042e482091d7207a400380c117ea45f4157805f07063c9a04ac001041641a4835906d0c0a19d40b38095055a0ae408d41678002082c834906b20da19d40f48005000e03046d481671e160954a5b8bf507ee0abc115416784b65e9a060c007057a0ac406480c117e90156000800500aa1a2c01c40558b42015208dc0c9018309547854055800e2e54836800120d639cc73780550ce619d483485c32aea105c243811a80ab00048068005000e41ac7398e6f00aa0304aac955722f2172c184836d18ae3c2c12a8bf502ce088c1644167856e106404540558d26067a002d06b1ce639bc00080050ce601540b390450cf641a4102818c82cf01540028673000216840ff9443059101560028673206a41ac000900d0496015482282810cf641a4107800717ea2e3c0fb8eb92ace0c44b1a4055a01a0014339906b000201540f4820b041241a475c867520da059c15682b901923c2c1c18f27089626ba0b3d00d00020154104903520d6092c0038bf5050e0abc1638c9082370c2c62b40558b4240d4835900d04960014339800717ea0a1c08d82c8800b00040028201000a07a402a906b206a18240038001201a092c2cb8095208a000c0b3906c80070a8c3f987ef0fae1f9c0014167841a07a475c8391061e061479341138fe61f5c9b2409583d2082415682b905763ae452c92050739001681a800720d600040898095208a283c0b88285000a54bc793894d032a1f9c83487ef05460a9c0fe80eb25963ae2002c09520d640d40899045141e05c414281670c1206ec0038e6d20da0654834858d0b6a06645f089330c660a8c3f987ef0fe2222c4408867000a21b42ef8719216205acbce84df2e59066682281fd1d7200040ee83c0832b000408981671ce639bc0c64171a1f2419ca85819482cf02545079045022640d4003906b00020664142817102cd0666822906b000e43e483381992a5e3c9c4a687810fce3c2c3f782a701d603220ccd0f920ce41ac34a957b032b1e04785418d8b4605f60269574822741ac81a8001201a092c04a904505022e3c0fb81f91d72607c83440958b420156003800100aa07a404a81ff040a080c5078eb917ea0e441428f27138a1a540cf409580aa41ac81a8007000240341258bf5050e0a0410482b1055e0b1c6d44055a06a001c835800100aa044c8228a0f17ea0a1404a8171aa5e3c9c4a687e70fde0a8c15380f102e23ae204ac0550226001c5078bf5050a00f4822903520d639b4738906d2bf61d6483781671b52)) (q (ReplayFast.packedGroup 6 0x974a218028807f00b401c901f041641a40ff900d0b223c9c000811b007e006481a403f84ba0f4a00cc02d000209d478581e900063ae4003801904925b3201cc03920d23c9c0b3802c80730884016c02d208a000c75c8007007241a40fe8b94807300b4000859d007239bc739817c80733ae4822901f03e2000c0038b95005b411475c802d007203ac0798f0b013200ee062803b1ee900e6016800305d2068a016c02d20d2411475c8f2701e201240f48003000e000401c906d0cf20a4c2da8da90552169c3f987ef0fae1f9c3cf8867009a40d430680930462195c96280d4807300e48228eb91e4e03c402481e9000e000401f971b266230d41e98435031900fe2e480010c1e4114078804903d20cdc06b4039805a41a48228eb91e4e03c402481e9000e000480f896d097a16dc33c818320da00c612093d8805b3c9c0f48eb9005a00c41028001007218542ce803f04d2191a01fd04501e201240038f0b1fc644ac04787f3086a1e540b8846a80634114793906d0002167475c80f10092001c80f95470b721f8c0c187970f4209040b89103206a024c05d402da08a3ae479380f1009207a4001802d203e08140184039a01a41140788007206a176ca9882a10ad2044a018c001208a001c0189331186a10d47858fe3011d00c68069045000e4c342ed803f0542419c78e87f2805b3c9c82280011d7203c402481e900f200b48b5800700020904134826303060a84785900d0ace5c3c3f9402d83d2018406b40038b42000a015c0ed04ea3c2a014c0310001006600082751e1609240ea802c80073ae400090450032000c0fe868d20d1000e02d80190ce641140158eb9000e00040148f272a5e41b401c80eb01e63c2c47680c90d1a4034120826920d2164400190348073052c0868a368053016c00c8673208a3ae4003800101e2062c836804505521fcc3eb879502fe41a4149805f201a00a422c889f0072034202fc26321f1016e00c8673208a3ae4003800103d2021c099906d00b603ac0798f0b127603243469067048209a413d90690b1e40d4001900c80b704cc836802b010e016c0f480190ce6411475c8007000201fc83485b500be001c306952305523c2c3f78099020a219c17680e28267021c0c2802a810f07a400c8673208a00ac75c800700023c9c078820f20d2062c836829305521fcc3eb8795040240340148447113e3c2c01cc3f704510066822802b1d72000400c906903fa04cc01c80cf2a5e052c836867917c214c40438a4301e63c2c99b88ed30ca11cc49d887127ba5e14806824107ee419c8698be925be265a043c1a705c22b7a01cc133208a3ae400c906903fa00ac00380011e4e03c401c906d0cf20a4c15485a70fe61f5c022804d836e0002022d045000240d4026952311da3c2a01cd04501e201240fe80070b9200e481a8093010e411400380010b5223b44518f0b008a10d40b64133805606548228eb9003241a409980eb01e63c2c49d84730f564f72099d045030a41b433c819880bf40d4b9d81330482017c806419985d229c20c2c30f030906568228eb9003241a40fe802b1e4e06548368293208a03c40fe80070cf20aa43f987d70002169c0cc81b78c2a24f4323825920190666100804c832b3ae4793801900561724000860f208a03c4024906903fa001c3358669086a035c61a83d3031b3c2c120808f811e05b62f0912a81af41140038001206a024c06b879f0fde05b415040878bb640348b38458803300ac7398e6f0002170c2ce801903d217ec1888086803300ac00c8eb880ff083c01540198b860064793820f112d006600c906d000216742e19045000e03c410785fd02e21e5c3fa82a10482011447686470c2a01368228007206a176ca9f40199ce639bc000820f0b3a013400c402b800200ac348802b0ce6407c75c8007208a07c40c6906d2dbe0e7c87882410fde0aa4079807f1e150636015818b8d0a00020bfc68d0001059e00082751e1605a475c80ed03ea012c41183250fc60fdc3d080bb81ae018621a846a80571684030901f1d72001c000904503e202ec0b3906d0b725b7c3ef87e30fca1f543cb8869005641a433c839f02fe162c2d397892a9500ae82281f10096001c000859d02fe060c075802a82ff090450a8045808a00020b3d01f00c202ec75c90450002059c83485b702fe07c40258007030603aca444183a24e076a0bfc24126fa05b62ed8c5d0ddd059e0b3800081773ae482281f1000e000479380f102da41a42ce80bb20da5b7c3f190f10f2e1fbc0b882a10bfa09042b240458f9201147f1416da08a3ae407881f1000e00044b587e321e21e5c3f782a1031603461208eb91e163f8cbb590f92f1102ee0008f27208a3ae489b807981e207c4003800102e21e5c3fa82a1048245aa030d01f1d7200040f4806100f2549c15c82ad206a034483680c91e1605a411680b3017629a2068c06100f2000415682b92e7a49f422597931b6e237203cc00112da411403081e9203e3ae4003807920d2089ca768c5d1e1603cc068906d2dbe19e484540d18002183c22580d12e7a49c406995f70eed01e682281e90096001c000816720da5b7c3ef87e321e21f543cb87ef02da00ae000847307ee103c833802b00f203cc7e68f0b186a619481a827b1f9640320b6c1e901d60414150821b1fc5059e307844b2791) (q (ReplayFast.packedGroup 6 0x33e2ab80cf00ca06d48f0810e80cb0194bc9811a80ef12fc376915880cb423c439924109c6316c42e80770236019405e94970a8631bca2d947a817f150c91b40bda31a525a03bc0650236138c0678531211e21c4439919d10ba4904a878c5b14f222ec604835700ee339ca3d949701361a94af684ed19be5f7cc344077817a525a032c11b00ca01dc1c080be80ef046c03280cf0a62423c188950f10e221cc8ce9241133e0c3c03b863f0eb21a949cc884f152901de7da80771176309a03bca392bd2293a032c30f00ca0e040b9811b06a61cac1a58133046a0d2416a92a32db6054406785550a62525c2a1813500e61bd489c8077013504ce1c0835302e61cac1a585550e56513c16b949680cb033c18885312a1e04cc187908f10e649043db88712a1e14c42ab8bbd176e2ee436b8c410802525c04d85d1175a019427693dd2fbe2eba099ca9515322a4c36b9511061e28e205fc17306a61cac951834b014602fc099414b8bb614247f1413591ca150c852830d0b1104ce1888555289e058411d82d724ba1d6208dc1330236423c43992410f6e423c439924109c6316c638830f174504ce08d80cf14e904c611989ba8237046c0989601308232aa098d08f10e649042718c5b30820c44632411b819e5804539908f10e649042718c5b019e0c445304113aa1e321406cd50f2c02320c84788732482138c62d950f1251033e06c811b0636046c06c80cf000e138c847950f10e6490462d97d719b503660678385105a046cbc981a7022623a492b407b870a20b40d394a92f26034c47382bf27764d24a308999245a0c74adc86ed01b249cca6394e32bc61c1c03d411b8682033e08d80cf000e138c847812d90e64904098411b8ed6043c067c0cf034e046c84788732482138c62d950f18c2423c438919d034e00440ac91f502c6543c44d8c84819f04b484788732482138c06780070263316c631412d8ed6033c087c0072a1e31d2067c10f019e4c5408340cf834e47848178c4b019e04b4a878c80825b0bdc847886f2ef6543c63d410f834e043c08dc8e92495043e08781068227423c439924109c6316ca878ce72c0233a2087c1a7189647d43368163211e3f7c438919d021e423c438919d2a1e226c6b7410f91361a6a083d08f10e649042718c5b08a90416032800281e30e1441640878a7a021a015c673005503b629f83da805f003c01740d78a2a10a2024d4970091035607f815681a3003c40640c5801e5d2205dd76f13b1026630d819a81275804098408f8e6a42ca046c8e5053101fe2798c3280e713241cb406fa06e276c4fb89ce80c3276c4fc903680bf27ec50289f280b73bec12a8ff4809f13bc389404581ee396a01fc0f7245100b690789a4805300fc741402582763f6a00ec2452075003e007808f003a003c037808f00b6003e007808f00520094016896908ca117c046804505e620b41b0800711722d1c0248b4110aa00e2022c007167e26b4652402d8052023c01291d501a615040d797d7229a02c402f82f3000e013c05a8a7b008a00b4536404f800e02c4416836101a605ec3dd87bf0f82201c3fc9241107a318c03082cf24b25004310804f0ead018600393cf1a59017e179800719de3294694802d89ba30a462d40258052023c007802508ca00b4a6c845f03520c6c069800725da4a24b3483610c9e017c29d88b9165200e42858b4080bf001c6c789a3167d00b60c7805f00c213a418d92ed0d66001c97c903d0059017e59c831a804b00a4007808f00be06bca6c96e7031e0d847cc802480bf01cc047403fa41a2692014c08f001e0d7c1ad92ed0052268496d882d06620cbc06993f109e62dac04c803f135a0a9201fc00700be024c58b4029801e01fc0de8029033d009601f8007167e120c0d780251f1204d401c84f12335003e007806f292e003e047807f0a76003c78d80bb0ac60124191882c8177003c05d808f00c213cc98b854106b64bb4b8e86a5000e4a3c02f8c0d162d018600389ad1691003e04780d3229a0c6c003806117ea023c06997d708d2003c1ad40bb811e034c37c80bb06d6158a05dc08f0df201cc3598469004901ce069836880c3023c120806100e613cc41691b507564c9c1ae4073811e0184069934900e50186047824106b20d7c2a088a1273e001c64a808f04820d641af854111424bb405d80610ac502ee29f88a11e35023604680b08133153c23d94d90a7e119422f81210c2e079c4ec86d281273034024401d874e20b2007c5410c7e1d5c9f884370d16007400781bf03860314141408f8aae0172043c71d02d62052012c92f251e2164012945080ff001c6454079ad3a2da2030c537000e26b46218b1680bf001c5a5405b81a64d24adc404d8aae005a024c007168501160038a8a807f001c5154039800e2cf2016c165165100ae1a18c98805314f40c481a2803318a42749680800300b4000801900060c6416440019d7200b40008f270052006400180070056510c016402b859628ec13781ec803300b400080190006001c13a8f0b016a322a014c02b00010066016800300020064a939035005207fc8068039034500a6014901e8073001c1578103025a2fd2014ceb9005a000400c9527206a07a40018275021e3c2c0b4848b20da041c1164019807e00b401c901f041641a40ff900d0b223c9c0008019206a) (ReplayFast.packedGroup 6 0x7ec07180d100e201ac822829d199d01ae0f4831d017a15042a78a3106e64824a4b84d529b20ebc035407183d238445658071053a3d7c9188eb081c707ec54a87b70f62467494f8d4c80e70254045800901c62a546b4807100e5034631f80d10eb20bec394872701ca42ec20a40e588c618fc07683be812b0254045804c80d707a418e904113620c2c03582712b850256045809501bf019400b409583d20c74045805d06ae00240d880df0c7e2ba43ac83030129037e06f80e3aa1e005a06fc09b0dae03545998d670b7e2a4206ac6d70a62544497f8b34813735c4c308d6c812b07a47dd8f9f15b607c41c68ea081170174992809b0162525a02ec05d01160edc0078fcc81170174026805d01aa13cc188800f03d20024a31882d0dce034ca5283af0eea477c93e80df012a0694045979f290e118c5b5828481bf07a4337800b30b25e8a05ec00f0179035604d813100b9026e4bd809a817f25ec18e40bd87020672042c22f1ad10176004805d022625ec00b405d801202f404283a7017e20b402e40bf874e07a4255801701a61a7c3788ccb18fe31ac66486b1059e22f40f9901a810b02f404d95f7010902f60048112813707a418e4085905a005a004c085017a0c44004815906a20acc1bd80d50136007c05f86a502a62e7206ac1ad0771026e07295fd0012004405f80bd02b20c44352809b1616035470396131c0503560a18cc9286a22cc8b894d6813703941a880bd00120044afe831102b202fc35284e3211e21cc42e810501362e0ca248b86813750d458740738a62026a004c009076e2ec2009cf9f02d207bc7ca400986a2039439580bd06f65b6c18895fd010a02fc35280d50012153c2a089450a9a5ed406f962f025211ec27580a1053e031c269813f05fe0d240b18ba129ae4a643d886d7233a292494f8bd8801302f41bd83510772039405f872b00260c4404281b1299a4a8c1a4869d00e618fcbfc811b0a86002436780e3213253ba039c0bd01ca1cac1a8837b06920bf4180869d069608d4042815125461554b6d949708f6150c039813481ab02f41bd835101ca1cac00996db2bfa021406a854f0a8225142a697b501be58bc094847b09d60284138829f018e134c07790c929ce05b40ab901702b504a61a8948a81ab02f41bd83510772039405f96db06221cac04281b1299a1554951815106960d2411a869d06020bf406a847b0a8604d4bfc8073828201cc21585ce81ab1a7487586cf2132190443e80d5051102fe05f80e4823757ec08d40c787da0fc423740bd818e02f4072c0e5025206ac1a8837d0ada0ee2072c129029e03940949295009904c62ab802281cb04a4042835117620ebc1db80c7236a13cc09881670c0e525c29f81710266118c22e96ad011603941a7413389e60d440994171948e47ec5104167810a04a42a78bb1018e13cc0be83b702ce118c0459497010a0d440b84167810a04a45d880c709e60d441d783b7292e04ce098853f02ce446c099921c82e314fc2be8171077d05f60f095752c5615bc374827882e31a3443e416d82ae3aa40f58eae82af3ad480b9002826305dc00d8130810715cc16e405789ba1222029c05300ae020a094c1570252005a0abc0650252008c0ab831125fe05c20abc08502da14c4094815702fa05fc97f8b892d161ecc5c2846716b105fe97f8b8c82fb4bfcb008b0e82e3423c439924126f22bf20b6cba102da5a745d1415782ae008c29892ff146201c404d415780461574439924125fe08bc3db8a32803f2f8c97f8ae08027007c009800b0036055a0b6cae32c022b72094d2ed025105a67ec83b7209d04a68da80c7863a0216a4b847b055a0c3c1a880c70a861cac094854f09d662245008945042e0212094c17102da04a41be8b0a8253031c0b694970e5605c41878351161615540b982d706920d2c1198235017e45242128445215d031e0b8816d062a031c1be837f042e0a52063c35102da0c3ca4b83150252532c1a28235004613ac24d853f06a25b6c156873102d24e84063817f24e104a60b6812882eb2c8436c8b7f16f625fc5b04129862a04a20b8c16d061e525c18a81710a8657f40ba821702fa48da0bac1710e56525c2a1818708f60ab418783510306153c2759889140202160b480a12f6a0a7c1b1863904c602141a48f7502ea0fbc4f892f129821704113408589d6153c23d9149266a00542e685c1010a089a0c1c1712bfa05b41878315017e05f63528cc9188e585a0b8c16d02e20dfc00b4171a92e061c0b8817d02da008a0bec3512db60ab41e2877102fa18f40e78a01077d05fe29f8a012da20efa0b8c16d004605b4a4b831502e214fc664969d199505c60b6949708f60ab4187831506a221240b886a502fe13ac50093a1018e059a0bfccc902865a7494c86d91a3d05c6398949702d212fc8d9416d82da0c3c18a92ff02e105f61e282ad0ee20ee431e81cf131a06c20b8c4e300ca14c48f7887310ba232c8ad84b51876217c592416d861e0c5497f80bf0d4a423c032853110e649042718c5b27322c8a05fc0bf292d05a6a649129298d059eb5687a68267446cb1b95fb092e00348a4928681bf037c48441058a62155c082813282af5b6c898413389c6050c2ac406380c601d2096c16513ad046e5dd8288821f12ac09740cf8dd24c7a032c00700ca423c06784e30259)))) (q (q (ReplayFast.packedGroup 6 0x3d92037c3b100dd033e004957c80df01bc061d497001219243aa87510186619c16f85872c4a002403d83b100bd030e0e596fc817f003c903402981ee00a48d140bd81ee026cbf440b79f5a3e541248ee281673e547e182e31fc1026e003809b12c902c614083e900f5026e04d83b1001201ec0e181bf20b2017a04dc09b001201ec0e181bf075a176a04dc09b038607141a2895e8137070c0e281a0812f15bca70409580121f2403d4071801201ec03783b500e101be004806f00f5024e2c2828500f50216392984680f71a8c032882e80f302dc536407784ca517a036c0650201017651196c0803f3954ab88e348027004c08980130012007c03292ff2a1e2baa00fc013061e525c2a180091f4a007c0328f95039201b200fc00907660edc0a54013861e0006009837b00020d4c00495192a0e430420494c480270024009831100021cac1a983991f9a04f42a1805d0eb5004e188801300020d4c0ac801f076e3f8c2ed94970a8630d40c8401f8aae23240878f8d003e093cc1f855c80bb1a940a980768003004c0008159211e21c48ce89511621004e1bd800100120e642ab949700ca11ec02e81b100f230141a9872b0a861d741dc8e4f061e1a3ca8380330516441c1a282fd002501e603285570362525c23d800900f20d4c39585430eba0324727830f2a0e00cc002407980ca155c0d88fcd061e019400084ab00f20a3c97f8a3280f3019497f8ae280ef019497f8af680bb01741bd8009061e0b14032855702910176000800906a6301418784ab00ba291c0598e3080bb0a3c1488ac48003525c0328009062200048478871233a01ea000c0d900020c4439c805d00f20c3c0049245254647841bd95070f8e0ecc1db869526fa01da03cc07900ba4a8c8f080090aae0edc7f1843b000501e602e83b323c10176187805c80ef0d14a6282d300f101764bd83110012155c087828b00ba06c41d9808500050176087852f0012017425381d109aa00f4a6d887123a62d4c03b971f0117094c771405d821e0a2c0048f95048609441278fad00ba3b8c06196a0810f0934816405d8a5e1ce402e971f24362312000c065000101e6b04807880f7254497492a115ed0006187800080f353ac493407780f23792039d24514190006188800112f601ea000c0730012155c03b83b3076e0004042d82102dd01de188810f0e72044c29780091f9a01dc26a84ed29b618044388fd9233a180c0b2818104a655dc0428fda80ef002425380771f290216a838f9480e725ec188807300f700240968af7254a2bea039c31100e613b418787390aae06c47e681130012129c7ca810f00ef0944c338fda80e7155c0d8830f0c023f64096860280e33e547ed82551dc501ae2ec90ee80cf157c350402da9ce52f4144402989ea033a00cc639214a1b94b9b4009801200a40168315292e0c3c50080190022044c420806700f6008a033c11300d605ac03884e925fa2c845bf82cf0db2051c38e806724f101ae6b58b332d3a35a200cc029005a525c500830f001200641d981a700d63f14083801680d70c3c18a806a80332cc4004802d062a00a4a4b8a01022601cc00c8cc880e700a4a4b8a0119950066004802d0052525c50084e9062a0c3c0898073002e0e140698841003212c460940199ad6359c6b48ce51a921ac400c40739082021403884e925fa05d2038cd1d01f62df2035c113010a01ac049807680d7347c07d8b7e805b00a401681ad001e0acc50d402d805a021c00b402d805a525c039807100d501ce1ab807280e3019400480712a1e4bfc59b4071805200b4043801100ca0024a878070810f525c0169325016202fa016c009005a044c00b402d8012044c0168be5010e03c405f4087933a0c441178be280ef35a468e80fd16f900b64bd802905660c74069882d27e20e9cab0802c80cf0dbc585402da08a000c80f81eb03e64034bb99068805300a42ab8217005a0d1c00b402d8052019c014802d009901764da8bec805b0174016897b172100b6014800f00120bac03b8315292e085c2758087068e5f6405082db011605ac167905706e20dbc5c5802d0a762da2045c1470116025454a8b3706ea409c6a640958dc2051ca6b87af0f6243b4a138a2928ea567c1e493911659022e54c8d751676535c0b287b1233a4a7c6a84087805201dc033d497042e0c540048067026101de014804d005201dc41683af038d01de175831c80cf14fc23d854f28c6034c3bb877900ee241cbbe80d70a4d00a6004802906ae021c187808b08aa019a045c02906ae456c033408780520174035c00900d64c9400b806500db543c97f8ad280d70d5c045831c80cf03e400b402980ba0024120811300d60c5418780291a3e08bc68e4029828e00a45048a0b157e35a4704902302d614f438e8e832e7225243dd87bf0942127c0368067100e04943fc80870656427417280970d6a303a014c14709d21b6404a94d70f6246740bd80b5010a00a46ee4085810a35aa04acac1152214f4609406b82262ed45f2816b0a7a226c38e87bb0f8a201c463928d17c60c442ba8ba9064e2be41b0882d17cd017602e835700d6022ea4b807388f613bc2a186c32a36126405089a70eb61d64a638d890086429428b942b024e033a035c06b051601741ab812e80e3035404d406b811601741ab81e900120254039831d017a) (q (ReplayFast.packedGroup 6 0x5c5472e81bf0cfa0fdc0eb856f1cc2556462e81572c8a39ac01e81d70b161474286875f00f600f423d84c50972615c04a407b9cee19ec03d8e36812b001c5ff407b9cae39ac0f9888c8067055c737400d81e61302002c0050766033c0f38095000a079c0048615001a029c099400da92e00141d980cf001a00242a192370226052a006c00d00f6155430a80090b4a04cc3a780d92a4e0604489803281b3185400485a50266099c089826701b100360d68005001a06c206cc1e701c9033e1db8004801b1854006800503ce029e2d4800907660512006c0092f5600440994005800a1854004800d026616942d480a7017e030e19980b2814f001430a8009001a04cc2d481e70b42030a006d513000a003400486152f56169491b811a80f700241be8180801b001430a818f001a001430a818f0152029c06780e9001618ec03d801b03ce00243a480d91fc61d3c3a48009075a0604a38869d02de49ea06cc1c303ce002406c82d701fa132c2648e230d0e1a3c1d681810b9e51c417e81c481d3002c31d807b03ce002415d94971c460b7c3a482d6819f099c006c2df292d00160068009000a04940b8400580120034002407b82b60022006c07b001a079c068407b801a079c067400d826a00240b8818505760034c0880e908c25602006c009026a05c415d81ed0012061400685a900f604cc05f861106fa05cc8f08c1e83db0044c084135801200040f387c90012000409a81e703da5272002c1e70009044e092811283db044c15c8fc71dc5079e13a800918ba243c1d9806d02da3d0a031c4c70986120403141ad835a5364a4b41ad835a0024c0583b7001e051c7f141bb8c2a063a0a3c0090376525a041c143028e003404141ab8356176a0b0c16100165cfa0d5ca0f18ba1f22070c1f301c1066620a80b0832307040044129801e04a2042c5430109063e048800882df0ec4201413b844a09ca098c94f0261039e29f800f27d21f34b149105129e00b2061cfb101ce3b6a038c0651b5500760f380a1032206ac0c3800b006e063c0cc820104361d2c3a98071003a414c0d58191030e002c01b818f0332080410d874b0ea601c400e8f03049a40b40d58187001600dc0c781990322080410d874b0ea601c400e8e691cce0624293401d803a251c09d80c31d7904ee1e8801d065e04ec78980f3204241fc260907a827704ec0b7808e83d720a4778416f84a638ac71388291c3d04ee1298e211c5220a47164071830e002c09d8191035600747818087032206ac0b78070803b07ac129801c83d73bec1238f1283cf0ecc0d5819103c73b8c7ed82531f7506460c78191062a06520ccc51303c61d4403d819883c7079c0c3800b03c606ac1d988fe83cf06ac0f2800f008606cc19c88fe83cb05cc02141e3867204ea0f0c4430c31077e19c808e83bb0cec0c541db801e06d20ecca6d15360f2c54e41d580120d6a0e9c751039101b600481d3001e002403641d3801e0746080800725fe2c020e7c5512d51073600781b2814b0294a5f41c987763db20d3d46b1949023e04781a6824b04940044013833e005c00983cc8237090408d414d8482133203dc241029901be120806e805b00b403d4073848201ca004c00900f5052e120814a838f09042044033848200ca0e2c24107bd0706120950a8377090417a416184820582074c24101d106de1208ac8835709044f541a7848208e20d0c2412af906761208626833709043e3419984820fd20cac2412289064612083d8831f0904a8c418d8482512a0c5c2410c390626120944e830f09049664185848257fa0c1c2412c650606120888e82ff0904ae2417d84824df20bdc24121e505d6120903e82e30904a83416f84824b520b6c241244d05ae120917481db03b403d41698c7201ea0b3c2412119058e0e6807a82b709040ec415984d601ea0abc27700f5054e136807a82a3098c03d414984be01ea0a3c24103a5050e12081d082830904160413d84820b1209dc241046d04d612086488267090432540cb8482032a098c28900f504be13f807a817f09041ae40a184820d7a021c24106b1006629f84eb001e1264361951b014204bc05f875900861ca4a1580190929019e033807a825f003c75286c72b3d04b60038da0825315043af41258432525c12082f50005044e00481128237223cba3875681ef03dc064c0090002004406440f78762002407b8113a1f2189ca8c880481ef0d4c1d980f7001201ec4c184fc81ef0ecc067406781ee019a00cc0f70031041e07b83bc820b03dc4e940af81ee02ba04cc0f70131040e07b829681fb03dc52940fb81ee514a07cc0f72e5d03c607b866281df03dc93840ed81ee429202dc4792e12092c02d40cf8012033a072c0091fc601ea071c009047a01ea06cc57f0ae60024050864a81af001c59f40d59cba399c1228e3281a30ed400480b700f5033e22d807a80df03dc6db86450b06183c4e9400180de0ecc004800100f604ec49c808b801201ec1d8808b1f75030e74282531d6901c65088f5880df030c1d98fda8003002403d80c30002018491383b301a1000606180cf143a01bc1da83a9001e002403d80d500e2040c99994ad001201ec00083e7004900063038001173903560618009019201c2037c0090572032403740cf8186033c004807b07620ecc50c40cf819e01ba068cf9513fe) (ReplayFast.packedGroup 6 0x56c0a185a320fe609c1008ebd001a4082028c0411da1012e0ce8ed080933d8410d82011efa3de474a800d1ea5011e10d819a808b0ecc050403f9c7a149a010c0211eb900f60078b4516925244024403ba8d636aa01cce791cd2094472a40319f763f6c7ec8f9f00963a82017c1a1029a0cbc19981de805b183c0774029817e0752010ced1049a3e0200dc07d005a008400d8009062a04f200dc02901a64fc4017801b01361b9c29f84cf0d7a03c2017c02d005213cc06993f1026e1b9c0078e3b039e00f479a4029804200b400d809b00fa13cc007855300d20b2410f80d327e2025c0ae802f0a82475400c803302d2019c23780452f0e48fc01e8e3b005100be03e802d0042034c9f8815d012e4b2400d8031007200ec017853f0da100ee1648313071d00e603e801b005a034c9f8809702ba00c4beb81ae80635364368402f89e6006c03e86e70aa64b249f881970326025cb138bf8804313cc373801b007223c4010853f27ce00c4019851127e20f5c964850d005e00b403e800f0aa600ec04990df007e115c0038051008e2a9a028c5610785011e0038051153a07643149064807f114c05180588077008429f80310066006c01c97350a2214a4289802f005a1a9403e800f2e2a0d34822804700ea001c02b88590f8a3a0c63a4039806200b400781310162027401d40218062003c01c8021026202c404e803f03c20304bf8806a807f00c40078021016204c404e86e72e8a4fc4397823e80432b4427986e700724384017802d004200f40e7402189e6006c018800f00fa00b40198039007e024c2d6855302ba1b440698020807f23ac060882c807b20b40cb81ae807300c400d800f00f200bc016851d25920e94018800f01620364098809d047e0e2c0d790e08067003c04a4031807200cc279807d007a00b42378b6b0e4a003c018809b00361aec373950500ce46ac063801907ba10742a9803f0e6e3dd201fc09f290d00e627986e72a0a006c04d807d16d61aec081403389e601f401e8033001e00c401c812f0c2a154c5b5872501ea4caa01ec07d0a2205549f8403989e601f40078039010a2daa01cc4f3003600c4016809b00fa2dac478870d27e61aec07693e708de171c20e403389e61b9ca82802d013601f423f83a501e200e4019846e80730e94279801b013611f42e488f908f6120403e800f16d600e411397bf1ee900e6016850d21c200bc18b9893035d00c627986e72a0a01f4037803127e500be03e86e709e60024a2c802f2a0a01ba017d1b5001e051c071402d807e13cc03e803916d600f400785530a7e1194031845f01a600bc073809327e200b430d80ba80d703640cc40638232438201fc45f01a601f401c801b007e4fc201cc03d09e6006c352809b00fa1b9c00785530e4a15048ea945900fe006499593f30d7625a41c495f506c200c408f8119021a019c8d585c90b8e00e4113816302a2018c269813f000e4c4c0354039a6560d840038081007201ae0358048807b13cc03e803d16d604848ea403d801e00f404ac5412be900f600d807d08be0484870851127e20574a6c803c807f057401ec0970da1006e04d807d09e6003c062893f00362dac01e803f0a224fc48d5846506f101ae7cc8c8e80733e6406b803900d62b5201fc03f00360484870403f807e2b42040cb471f3204b201fc00f013624fc279807d018a2dac01e803f01620204049403f927e16f4007809b09e601f40628b6b007a00fc05783ea807f13cc03e80c500362dac0078131007e0464b6a403f927e026c00784f300fa031400d8b6b0262027401f85ed029e00f43b9809501c900fe2de86e701f600fc04c403d8dce086c11085e70bde034c41681310162029c082401b927e031404d807d0dce13cc00780ab007a086c2f385ef062603ec01f810501b20114067922505b2006c04c80bc81b3186c30780b0819f026c49f803d0bde03ec10d80ab018a01f4279800f008a489419e80bd96d602c201ec0ab007a24fc03e86e709e6033c9f880e5223e46d497685710ae602f2067c0ab007a24fc03e800f0e621cbc06784f30a22438439787310a3a02ac01e893f018a026c03e800f0aa61dcc1d78b6b01b20382072c07d001e4fc488f913707d615c40cc40e183320e3c2d182f881b3154c0cb81990b82168c08240cfaf5e44dc1f58198815724fc03e82210156144420f90e0815744f4964403d927e026c03e85ed0bee03ec89e807d127e17b42f2809b020a02bc2fb84f3018a2dac00785530162024c01e8033032202ac09d8457298606940d140af88ae437a055c07d127e026c07c85f70bda03ec1d782c90bca041427980c516d61b9c00780a7010202c2053c09d01310256976831680fb118c03e800f29150206b228179127d01f6373853f099e1f8404d80ae80c7147c28d80ab00c501ee10981c080f3147428685ad0129012e02580e080eb01e46474047acea325a019c03308f64f9a019c047304e06fc0198047006e01ec0a48075001e24b404040758a3e146c240807d021202ac03a4081801206d471c407b925a38ea023ce6f0972130c20e892d006601b42d1815b008e066a019c4c3097200cc477815302ea1072019c4c3097200cc00481c1031a168c20e8081301500ce26184b900f610742d1818d006501ee10c807a812b1d74b13407baee6045401e980b02ae))) (q (ReplayFast.packedGroup 6 0xcc06285a524ce00b49a64039800e00ba000c001037900ae000802a806f000405c4035800206ba018c001063500be0008c8a80530004580402780023262012c0011919007e00380011929007600081a2802b1a940944011800e0004644400b80020742004c1370029001600081008007067c000c00d076e000400480050022007400f4001800200240d681c10012002c0ba800280030004092402180024cba00fc001201900560008f74801700040048015030a002c0dd81aa803b09440074015800201bc00440038002000a008c0012089003e000906a801b3f34000c06d0022007400680150002003c008801f036600740068183016d007e008801d00020284021872b006a026c2aa81e50042241c09b808d05ae0c6c951810b01ba52fc00f40218002010c45491e100620c6a00ac05b3026007a008c021004a0084000804300220cd400e80a1006a003400a8691004e184cbd585a9016d009e00080430022028419a87550e56009a00ac015001a035472f812326da111405240218002010c0088335003a028401a800d004200a406a8e5f00be01249b6802f0b52002cbd58461297d00a60908034804300040218011065a015c00e80a1006a003402d801f07a2042c899849d0042020c97692a300750086006805b0426007a008c01d00020284021872b0022003401040118eaa074c0bf8213002100960068024803b00a40b6801d006e01ec7b282471f0100de0b6800d1eb900760148035001a0072014c001001e00a413e85550366393a014c03502323d0a013ce3f007d007602e80288023003400e4001806a009c0088000804f009c01c83b118ba00da01cc00d008a0092013c00d000a009c00f4035806a0ecc0ed8035806a003401c80b700d900e601a8ee3002a3a8401c81a301e63eec0ac803500720034038980e8073003400483b1301d00d601c8035076600e201ac009001a009462e83b1006900e600781b51e86241c8424027876a009200ac0272d66005400483b1006f0ecc01a4029801a295c0148a84806b00347d68f9504863eea00ac03503b600547a14035804e00540888f42804f00dc7688015801a00540138041064200241d8982700bd009e00a9143004e0c8418d8219007a00d401c8068806b45040938137006a015445380ff019a0c1caf993a4807b04440ed4039a1ae00540138321041a08640f4900f001a24dc0e68fad1f763e547cf8f231fae090c0dc8fca804f003400483b3304e3eb4af3810e802b003400a800907620c54c118050802b00e439b8035007a00548a083ef026e00c409384ef0dce1c4c269840d008d005601b803900820c5c375812b1e2e3bbcbb98027002a013a020c00d043e0864025403991e200e418a81370062015c035838b008100e6478800d007200241d8805182da017a01cc70f0e1223c439b8035001a00f401c8053023a0444025c05f00d900e639b870f006e1c2401a80391dc603fc8a0813700aa01f201ec553006100e67278052806f01b401b80ad001a017c06880ad006e003402f8067006e02b4006806d00be047405b4037815a5f0c01b806d005f061400f4029801a295c5038a1e803f00340259053010e3c0a00ecf5d1da209147b2400d80da00740148043032a003200ec01d005e007c1d8800c803f00a4017833b06720cbc00e8189003e61ac0c385ad001605ec04881070afe00c436586cf0ea612ec039401f831200a4017833b06720cbc00e80390ea6015c25d801f013a0db492e94bd0195007e017832f005200e402b875303120cec19c801f05ae497404892ad1c7e38f402c403980520282017c04300530ec400ec0390052065401c801d005e018201cc029007100be014802f00730034021402f805e00a4021832f00ae497403b402f807a00bc0228f42805f11ec00e87510ea600e4017403d88f6007404e81dd0052028487a84910ea2010c19783390072023a014c00500c6014401480750079018e04e83b302d63d0a01ec31500c500a601e80290766525c2a180c900f21d5c0c589072dfa13f203cc03d00520324028c3b3003a13f201ec03d003a018401e83532c2a01da023c225011100f61d980c3001a002402383b100a205f401e40518d2a000201ec00d07660ec4004803d036e01e201ec051001a0ecc1d88009304e0f4449c808b007901460068051001101e6004971503c501d6006807500120c540e34075801a0ccc00483b1039211d4030400d865e015c03c8149001a01460b38050801b01e40a4816100fe003403a8f6480ff01e449c8ed080f30ccc007831b25ce01a600781b30165015e416803181be003c0d9803128a9010600781b31e86003c0d984ef008100c6277800f036601e403e80310083015ca8d80688063003c0d981cb0df2084c0208201043200c203ec00f036601a427786c30a86546ca64911b016501e6007988e808301044a540758426071a038c213028101be025904480d7036c0144069814201b202bc493091e532405940498eaa445201ec0491d9d00ee00380170076015c01e4067843e0502031c0f70051017608b802480b305dc04f85270152016a02bc1a702ca017201dcda3000e003c038803b169101464838090809f01044a5804f0271012e4ed800d1e260f4402580511e1e056c2d18f11304e08040f58e84801b094c00680411f01003612983d120f6) (q (ReplayFast.packedGroup 3 0x4c0008005001213ac8cd8011003a002a001c00d006a0014004809b000200640028557002e00cc0184001800a002429f84eb0a9e000401b8039002a000c314801b003e218c00788c505de1f0c963401b800a155c00d8020802b00e4009c005007602d40af802a801700942108003000a001c0138013247600048ea8015003d00160028065001500d60758034803b117c00e403b88d20072011c1a90039008639c80228033008400c40338036473c00f822f0001004600884650039005636b83e10baa139426c93c10f1a217438a80148057118c00840138056004a012c007004900ae003802a802b1bec3108014805b) (ReplayFast.packedGroup 1 0x3802f000a002404d80010032007c00380030016008c006802d06c20044b378028801b0134002400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36639 : (runProg 6 (evenMask 217) (s36639,get4 s36639 0) p36639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h30 h64 h76 h78 h87 h90 h92 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z7432,(R u1 Z3 1)⟩,⟨(R u92 Z1017 92),Z4684,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1862 u40 40),(R (R Z5427 u23 23) u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2679,Z5862,Z2679,Z2679⟩⟩,⟨⟨Z186,Z3769,(R (R Z7847 u64 64) u128 128),Z186⟩,⟨Z1143,Z4842,Z1143,Z1143⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5538 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6724,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z381,Z4209,Z381,Z381⟩,⟨(R u92 Z1390 92),(R (R Z5225 u23 23) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2308 45),Z5675,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3076 u28 28),Z6978,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4411 u23 23) u87 87),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1604,Z5306,Z1604,Z1604⟩,⟨(R u113 Z2516 113),Z5758,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R (R (R Z7289 u10 10) u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7563 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u92 Z1033 92),Z4768,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u45 Z1892 45),Z5459,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z6048,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z231 65),Z3830,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1222 u23 23),Z4863,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2211 43),(R (R Z5557 u23 23) u87 87),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u104 Z399 104),Z4245,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),Z5253,(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u109 Z2325 109),Z5701,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),(R Z7065 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z774,Z4494,Z774,Z774⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5337 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),Z5775,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,(R Z7320 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R Z7652 u30 30),(R u65 Z69 65)⟩,⟨Z1095,Z4794,Z1095,Z1095⟩,⟨Z2022,Z5491,Z2022,Z2022⟩,⟨Z2778,(R Z6234 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R Z1248 u87 87),Z4896,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2230 107),(R (R Z5574 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R Z6892 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4326,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1507,Z5270,Z1507,Z1507⟩,⟨(R u109 Z2358 109),Z5722,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7186 u10 10) u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5374 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),(R Z5795 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R Z7349 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R Z7771 u30 30),(R u65 Z130 65)⟩,⟨Z1127,(R (R Z4814 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u104 Z2085 104),(R (R Z5521 u23 23) u87 87),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2821,(R Z6458 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z348,Z4003,Z348,Z348⟩,⟨Z1306,Z5205,Z1306,Z1306⟩,⟨(R u43 Z2248 43),Z5656,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R Z6928 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R Z4379 u23 23) u87 87),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨Z1572,(R Z5287 u102 102),Z1572,Z1572⟩,⟨(R u104 Z2476 104),Z5740,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3210 u128 128),(R Z7234 u10 10),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4592 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),Z5408,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2659,(R Z5834 u102 102),Z2659,Z2659⟩,⟨Z3501,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7453 u30 30),(R u65 Z19 65)⟩,⟨Z1021,Z4697,Z1021,Z1021⟩,⟨(R u104 Z1869 104),Z5443,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u49 Z2688 49),Z5866,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3794,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1147,Z4848,Z1147,Z1147⟩,⟨(R Z2178 u10 10),(R (R Z5542 u23 23) u87 87),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u104 Z2872 104),(R Z6739 u30 30),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u104 Z386 104),Z4216,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1394 92),(R (R Z5229 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2312 45),(R Z5682 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u92 Z3082 92),(R Z7005 u30 30),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4416 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1611,Z5310,Z1611,Z1611⟩,⟨(R u113 Z2521 113),(R Z5762 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,(R Z7294 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7574,(R u1 Z38 1)⟩,⟨(R Z1063 u23 23),Z4773,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1950,Z5463,Z1950,Z1950⟩,⟨Z2748,Z6076,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1226 u23 23),Z4867,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2216 43),(R (R (R Z5562 u23 23) u87 87) u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2952,(R (R Z6792 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z437 65),Z4252,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1490 u30 30),Z5258,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2329,(R Z5709 u102 102),Z2329,Z2329⟩,⟨(R u109 Z3139 109),(R (R Z7157 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z812,Z4506,Z812,Z812⟩,⟨Z1653,Z5358,Z1653,Z1653⟩,⟨(R u113 Z2555 113),Z5779,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,(R Z7328 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7663,(R u1 Z89 1)⟩,⟨Z1101,Z4798,Z1101,Z1101⟩,⟨(R u104 Z2029 104),Z5496,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2784 u102 102),(R (R Z6258 u16 16) u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3880,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1252 u87 87),Z4901,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2235 107),(R (R Z5578 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2993,(R Z6906 u10 10),Z2993,Z2993⟩⟩,⟨⟨(R u43 Z531 43),Z4348,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1515,Z5274,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5727 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,(R (R Z7193 u10 10) u30 30),Z3189,Z3189⟩⟩,⟨⟨(R u26 Z894 26),(R Z4557 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z5805,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R (R Z7367 u16 16) u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3739,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u12 Z149 12)⟩,⟨Z1131,(R (R (R Z4818 u23 23) u87 87) u102 102),Z1131,Z1131⟩,⟨(R u104 Z2095 104),(R (R Z5526 u23 23) u87 87),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R Z2835 u87 87),(R (R Z6492 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z4016,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30),Z5210,(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5661,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3033 107),(R Z6937 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4388 u23 23) u87 87),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1578,(R Z5291 u102 102),Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z5744,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3235 u64 64),(R Z7240 u10 10),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z989,Z4612,Z989,Z989⟩,⟨Z1807,Z5412,Z1807,Z1807⟩,⟨Z2665,Z5841,Z2665,Z2665⟩,⟨Z3519,Z7411,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3608,Z7484,(R u65 Z23 65)⟩,⟨Z1025,Z4708,Z1025,Z1025⟩,⟨(R u104 Z1876 104),Z5449,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2712 113),Z5870,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1214,Z4854,Z1214,Z1214⟩,⟨Z2200,(R (R Z5546 u23 23) u87 87),Z2200,Z2200⟩,⟨(R u104 Z2882 104),(R (R Z6755 u10 10) u30 30),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z390,Z4231,Z390,Z390⟩,⟨(R u92 Z1446 92),(R (R Z5233 u23 23) u87 87),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2316 109),Z5690,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u92 Z3098 92),(R (R Z7030 u64 64) u128 128),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z750,Z4473,Z750,Z750⟩,⟨(R Z1620 u87 87),(R (R Z5328 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2526 49),(R Z5766 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R Z7300 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,Z7584,(R u1 Z45 1)⟩,⟨(R Z1068 u23 23),Z4781,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1965 u40 40),Z5478,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2754,(R (R Z6097 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z258 14),Z3862,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1240,Z4875,Z1240,Z1240⟩,⟨(R u43 Z2222 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2959 26),(R Z6820 u30 30),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z455,Z4298,Z455,Z455⟩,⟨Z1495,Z5262,Z1495,Z1495⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5713,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3147 109),(R (R Z7175 u10 10) u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4520,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u92 Z1662 92),Z5366,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2574,Z5783,Z2574,Z2574⟩,⟨Z3433,(R (R Z7334 u16 16) u30 30),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7683,(R u65 Z115 65)⟩,⟨Z1108,Z4804,Z1108,Z1108⟩,⟨Z2038,Z5501,Z2038,Z2038⟩,⟨Z2795,(R Z6316 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z304,Z3884,Z304,Z304⟩,⟨(R u26 Z1257 26),Z5196,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2240 107),(R (R Z5582 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2997 u90 90),(R (R (R Z6916 u10 10) u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4366,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1547,Z5278,Z1547,Z1547⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5731 u102 102),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,(R Z7210 u10 10),Z3202,Z3202⟩⟩,⟨⟨(R Z930 u90 90),Z4562,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1755,Z5388,Z1755,Z1755⟩,⟨Z2628,Z5814,Z2628,Z2628⟩,⟨Z3467,(R Z7375 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3759,(R (R Z7811 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1135,(R (R Z4822 u23 23) u87 87),Z1135,Z1135⟩,⟨(R u104 (R Z2099 u102 102) 104),(R (R Z5530 u23 23) u87 87),(R u104 (R Z2099 u102 102) 104),(R u104 (R Z2099 u102 102) 104)⟩,⟨(R Z2839 u87 87),(R (R (R Z6599 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z359,Z4040,Z359,Z359⟩,⟨Z1373,Z5215,Z1373,Z1373⟩,⟨(R u107 Z2273 107),Z5665,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R (R Z6958 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4400 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1585,Z5297,Z1585,Z1585⟩,⟨(R u113 Z2507 113),Z5749,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3250,(R (R Z7260 u10 10) u30 30),Z3250,Z3250⟩⟩,⟨⟨Z995,(R Z4628 u102 102),Z995,Z995⟩,⟨(R u107 Z1827 107),(R (R Z5419 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,Z5853,Z2671,Z2671⟩,⟨Z3546,Z7419,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7513 u30 30),(R u65 Z27 65)⟩,⟨(R u92 Z1029 92),Z4720,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u104 Z1881 104),Z5455,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u113 Z2719 113),Z5997,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1218,Z4858,Z1218,Z1218⟩,⟨Z2204,(R (R Z5550 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u113 Z2921 113),(R Z6764 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4237,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5249,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u109 Z2321 109),Z5696,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3111 45),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z762,Z4480,Z762,Z762⟩,⟨Z1625,(R (R Z5333 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z5771,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z7308 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,Z7628,(R u65 Z65 65)⟩,⟨(R Z1090 u87 87),Z4788,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2017 u40 40),(R Z5484 u102 102),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2769,(R (R Z6170 u10 10) u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z265 14),Z3868,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1244,(R Z4882 u102 102),Z1244,Z1244⟩,⟨(R u107 Z2226 107),(R (R Z5570 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2966 26),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4314 u23 23) u87 87),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z5717 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R (R Z7181 u10 10) u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1675 u128 128),Z5370,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2588 49),Z5787,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,(R Z7341 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R Z7700 u30 30),(R u65 Z125 65)⟩,⟨Z1123,Z4809,Z1123,Z1123⟩,⟨(R u104 Z2081 104),Z5505,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2810 u23 23),(R (R Z6400 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z328,Z3962,Z328,Z328⟩,⟨(R Z1301 u90 90),Z5201,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2244 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),(R Z6920 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R Z4375 u23 23) u87 87),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5283,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5735,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3206 u128 128),(R Z7223 u10 10),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4582,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1780 u102 102),(R Z5396 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2647,(R Z5823 u102 102),Z2647,Z2647⟩,⟨Z3495,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3763,Z7827,Z164⟩,⟨Z1139,Z4838,Z1139,Z1139⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5534 u23 23) u87 87) u102 102),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R (R Z6700 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4048,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1385 u28 28),Z5220,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2299 45),Z5671,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z6967,Z3052,Z3052⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4407 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1598 u23 23),Z5302,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2511 113),(R Z5753 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3261 u128 128),(R Z7274 u10 10),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1002,(R Z4644 u102 102),Z1002,Z1002⟩,⟨Z1847,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1847,Z1847⟩,⟨Z2675,Z5857,Z2675,Z2675⟩,⟨Z3566,(R Z7425 u30 30),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R (R Z7433 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1018,Z4688,Z1018,Z1018⟩,⟨(R Z1863 u40 40),(R (R Z5428 u23 23) u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2680,Z5863,Z2680,Z2680⟩⟩,⟨⟨(R Z188 u76 76),Z3773,(R (R Z7850 u64 64) u128 128),(R Z188 u76 76)⟩,⟨Z1144,Z4844,Z1144,Z1144⟩,⟨Z2155,(R (R Z5539 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2867,Z6726,Z2867,Z2867⟩⟩,⟨⟨Z382,Z4210,Z382,Z382⟩,⟨(R u92 Z1391 92),(R (R Z5226 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2309 45),Z5677,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z696 u10 10) 14) u30 30),(R (R Z4412 u23 23) u87 87),(R (R u14 (R Z696 u10 10) 14) u30 30),(R (R u14 (R Z696 u10 10) 14) u30 30)⟩,⟨Z1605,Z5307,Z1605,Z1605⟩,⟨(R u113 Z2517 113),Z5759,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,(R (R (R Z7291 u10 10) u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7567,(R u65 Z32 65)⟩,⟨Z1034,Z4769,Z1034,Z1034⟩,⟨(R u109 Z1930 109),Z5460,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2737,(R Z6068 u30 30),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1223 u23 23),Z4864,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2212 43),(R (R Z5558 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z6779,Z2942,Z2942⟩⟩,⟨⟨Z400,Z4246,Z400,Z400⟩,⟨Z1466,Z5255,Z1466,Z1466⟩,⟨(R u109 Z2326 109),Z5705,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3124 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z775,Z4496,Z775,Z775⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5338 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z5776,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,(R (R Z7323 u16 16) u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7656 u30 30),(R u65 Z70 65)⟩,⟨Z1096,Z4795,Z1096,Z1096⟩,⟨(R u104 Z2025 104),Z5492,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R Z2781 u102 102),(R Z6236 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z294 u78 78),Z3877,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1249 u87 87),Z4897,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2232 107),(R (R Z5575 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2984,(R (R Z6900 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4328,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1510,Z5271,Z1510,Z1510⟩,⟨(R u109 Z2361 109),Z5723,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5376,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z5797,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R (R (R Z7775 u30 30) u64 64) u128 128),Z139⟩,⟨Z1128,(R (R Z4815 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u104 Z2092 104),(R (R Z5522 u23 23) u87 87),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2827,(R Z6460 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R Z349 u87 87),Z4004,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1316 26),Z5206,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5657,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3019 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z618,(R (R Z4380 u23 23) u87 87),Z618,Z618⟩,⟨Z1573,(R Z5288 u102 102),Z1573,Z1573⟩,⟨(R u104 Z2479 104),Z5741,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3211,(R Z7235 u10 10),Z3211,Z3211⟩⟩,⟨⟨(R Z985 u87 87),Z4600,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1792 43),Z5409,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2661,(R Z5835 u102 102),Z2661,Z2661⟩,⟨Z3505,Z7399,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7457 u30 30),(R u65 Z20 65)⟩,⟨Z1022,Z4699,Z1022,Z1022⟩,⟨(R u104 Z1870 104),Z5445,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2692 49),Z5867,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3795,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1201,Z4849,Z1201,Z1201⟩,⟨Z2195,(R (R (R Z5543 u23 23) u87 87) u102 102),Z2195,Z2195⟩,⟨(R u104 Z2876 104),(R Z6749 u10 10),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨(R u92 Z1395 92),(R (R Z5230 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2313 109),(R Z5685 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3087 92),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4420 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,Z5311,Z1614,Z1614⟩,⟨Z2522,(R Z5763 u102 102),Z2522,Z2522⟩,⟨Z3328,(R Z7295 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7576,(R u1 Z39 1)⟩,⟨(R Z1064 u23 23),Z4774,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1953,Z5474,Z1953,Z1953⟩,⟨Z2749,Z6082,Z2749,Z2749⟩⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨Z1227,(R Z4868 u102 102),Z1227,Z1227⟩,⟨(R u43 Z2217 43),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2953 26),Z6794,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4258 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1491 u30 30),Z5259,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2330 45),Z5710,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3141 109),(R (R Z7169 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z813,Z4508,Z813,Z813⟩,⟨Z1654,Z5363,Z1654,Z1654⟩,⟨(R u113 Z2556 113),Z5780,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R Z7330 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7664,(R u1 Z91 1)⟩,⟨Z1102,(R (R Z4799 u23 23) u87 87),Z1102,Z1102⟩,⟨(R u104 Z2032 104),Z5498,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2785 u102 102),(R Z6261 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3881,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1253,Z4902,Z1253,Z1253⟩,⟨(R u107 Z2236 107),(R (R Z5579 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2994 u90 90),(R (R Z6908 u10 10) u30 30),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4350,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1516,Z5275,Z1516,Z1516⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5728 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3191,(R Z7198 u10 10),Z3191,Z3191⟩⟩,⟨⟨Z906,(R Z4558 u102 102),Z906,Z906⟩,⟨Z1742,Z5380,Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z5806,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R (R Z7368 u16 16) u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3741,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1132,(R (R Z4819 u23 23) u87 87),Z1132,Z1132⟩,⟨(R u104 (R Z2096 u102 102) 104),(R (R Z5527 u23 23) u87 87),(R u104 (R Z2096 u102 102) 104),(R u104 (R Z2096 u102 102) 104)⟩,⟨(R Z2836 u87 87),(R Z6582 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z353,(R Z4020 u102 102),Z353,Z353⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R u107 Z2269 107),Z5662,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3035 107),Z6938,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1579,Z5292,Z1579,Z1579⟩,⟨(R u49 Z2495 49),Z5745,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3236 u64 64),(R Z7246 u10 10),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z990,Z4616,Z990,Z990⟩,⟨(R u107 Z1815 107),Z5413,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2667,Z5842,Z2667,Z2667⟩,⟨Z3521,Z7412,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3609,(R (R Z7485 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u92 Z1026 92),Z4712,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1877,Z5451,Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z5871,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,Z4855,Z1215,Z1215⟩,⟨Z2201,(R (R Z5547 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u104 Z2885 104),(R Z6757 u10 10),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z391,Z4232,Z391,Z391⟩,⟨(R u92 Z1448 92),(R (R Z5234 u23 23) u87 87),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2317 109),Z5691,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z753,Z4474,Z753,Z753⟩,⟨Z1621,(R (R Z5329 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u49 Z2527 49),(R Z5767 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R Z7303 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R Z7601 u30 30),(R u65 Z62 65)⟩,⟨Z1076,Z4782,Z1076,Z1076⟩,⟨(R Z1967 u40 40),Z5479,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2756,(R (R Z6098 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R u14 Z261 14),Z3863,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1241,(R Z4876 u102 102),Z1241,Z1241⟩,⟨(R u43 Z2223 43),(R (R Z5567 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2962 26),Z6824,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4299,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1497,Z5263,Z1497,Z1497⟩,⟨(R u45 Z2334 45),Z5714,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3150 109),(R (R Z7177 u10 10) u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4524 u102 102),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u92 Z1663 92),Z5367,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨Z2575,Z5784,Z2575,Z2575⟩,⟨Z3434,(R Z7336 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7684 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1111,(R Z4805 u102 102),Z1111,Z1111⟩,⟨Z2041,Z5502,Z2041,Z2041⟩,⟨Z2801,Z6318,Z2801,Z2801⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨Z1292,Z5197,Z1292,Z1292⟩,⟨(R u107 Z2241 107),(R (R Z5583 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2998 u90 90),(R Z6917 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u107 Z558 107),Z4368,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1549,Z5279,Z1549,Z1549⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5732,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3203,(R Z7211 u10 10),Z3203,Z3203⟩⟩,⟨⟨(R Z931 u90 90),Z4568,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1771,Z5389,Z1771,Z1771⟩,⟨Z2636,Z5816,Z2636,Z2636⟩,⟨Z3488,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3760,(R (R Z7814 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1136,(R (R Z4823 u23 23) u87 87),Z1136,Z1136⟩,⟨(R u104 (R Z2101 u102 102) 104),(R (R Z5531 u23 23) u87 87),(R u104 (R Z2101 u102 102) 104),(R u104 (R Z2101 u102 102) 104)⟩,⟨Z2840,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z365,Z4044,Z365,Z365⟩,⟨Z1374,Z5217,Z1374,Z1374⟩,⟨(R u107 Z2274 107),Z5666,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3044 107),Z6959,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4402 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1588,Z5298,Z1588,Z1588⟩,⟨(R u113 Z2508 113),Z5750,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3252,(R (R Z7263 u10 10) u30 30),Z3252,Z3252⟩⟩,⟨⟨Z996,(R Z4632 u102 102),Z996,Z996⟩,⟨(R u107 Z1830 107),(R (R Z5420 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2672,Z5854,Z2672,Z2672⟩,⟨Z3547,Z7421,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7521 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u92 Z1030 92),Z4724,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u104 Z1882 104),(R Z5456 u102 102),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2720 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3825,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1219,Z4859,Z1219,Z1219⟩,⟨Z2205,(R (R (R Z5551 u23 23) u87 87) u102 102),Z2205,Z2205⟩,⟨(R u113 Z2924 113),(R Z6766 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u104 Z395 104),Z4239,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R Z5250 u102 102),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u109 Z2322 109),Z5697,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),(R Z7053 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z767,(R Z4484 u102 102),Z767,Z767⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5334 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2532 49),Z5772,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,(R (R Z7311 u16 16) u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R (R Z7629 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1091 u87 87),Z4789,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2018 u40 40),(R Z5485 u102 102),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2771,(R (R Z6198 u10 10) u30 30),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z267 14),Z3873,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1245,Z4888,Z1245,Z1245⟩,⟨(R u107 Z2227 107),(R (R Z5571 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2973,(R (R Z6877 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4316 u23 23) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1501,Z5267,Z1501,Z1501⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5719,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3163,(R (R Z7183 u10 10) u16 16),Z3163,Z3163⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1678,Z5371,Z1678,Z1678⟩,⟨(R u49 Z2591 49),Z5788,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3451,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7703 u30 30),(R u65 Z126 65)⟩,⟨Z1124,Z4810,Z1124,Z1124⟩,⟨(R u104 Z2082 104),Z5506,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2815,(R Z6416 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,⟨(R Z1302 u90 90),Z5202,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2245 43),Z5653,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3011 43),(R (R Z6923 u16 16) u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R Z4376 u23 23) u87 87),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5284,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5736,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3207 u128 128),(R Z7225 u10 10),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4584,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1781,Z5403,Z1781,Z1781⟩,⟨Z2648,(R Z5826 u102 102),Z2648,Z2648⟩,⟨Z3496,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z173,Z3764,(R (R Z7829 u64 64) u128 128),Z173⟩,⟨Z1140,Z4839,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5535 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z6715 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4198 u23 23) u87 87),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u92 Z1387 92),Z5221,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2300 45),(R Z5672 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3073 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R Z4408 u23 23) u87 87),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30)⟩,⟨Z1599,Z5303,Z1599,Z1599⟩,⟨(R u113 Z2512 113),Z5754,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7277 u10 10) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1005,(R Z4648 u102 102),Z1005,Z1005⟩,⟨Z1853,(R (R Z5424 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2676,Z5858,Z2676,Z2676⟩,⟨Z3569,Z7426,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z7435 u30 30),(R u1 Z8 1)⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R u104 Z1864 104),(R (R Z5429 u23 23) u87 87),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u49 Z2682 49),Z5864,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3774,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1145,Z4846,Z1145,Z1145⟩,⟨Z2176,(R (R Z5540 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u104 Z2869 104),(R (R Z6730 u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u104 Z383 104),Z4211,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1392 92),(R (R (R Z5227 u23 23) u87 87) u102 102),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2310 45),Z5678,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6983 u30 30),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R Z4413 u23 23) u87 87),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30)⟩,⟨Z1608,Z5308,Z1608,Z1608⟩,⟨(R u113 Z2518 113),Z5760,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3322,(R (R (R Z7292 u10 10) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7569 u30 30),(R u65 Z34 65)⟩,⟨(R u92 Z1035 92),(R (R Z4770 u23 23) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1939 u102 102),Z5461,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2742,Z6073,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1224 u23 23),Z4865,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2213 43),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z6781,Z2946,Z2946⟩⟩,⟨⟨(R Z429 u10 10),Z4247,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1477,Z5256,Z1477,Z1477⟩,⟨(R u109 Z2327 109),Z5707,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3134 109),(R Z7109 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z776,Z4500,Z776,Z776⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5339 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z5777,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,(R Z7325 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1098,Z4796,Z1098,Z1098⟩,⟨(R u104 Z2026 104),Z5493,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2782,(R Z6244 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3878,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1250 u87 87),Z4899,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2233 107),(R (R Z5576 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2986,(R (R Z6901 u10 10) u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4340 u102 102),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1513,Z5272,Z1513,Z1513⟩,⟨(R (R Z2381 u78 78) u102 102),Z5724,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3183 u30 30),(R Z7189 u10 10),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4552,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),Z5801,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,(R (R Z7363 u16 16) u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R Z7778 u30 30),Z141⟩,⟨Z1129,(R (R Z4816 u23 23) u87 87),Z1129,Z1129⟩,⟨(R u104 Z2093 104),(R (R (R Z5524 u23 23) u87 87) u102 102),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2830,Z6462,Z2830,Z2830⟩⟩,⟨⟨(R Z350 u87 87),Z4008,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30),Z5207,(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30)⟩,⟨(R u43 Z2250 43),Z5658,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),Z6933,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4382 u23 23) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1575,(R Z5289 u102 102),Z1575,Z1575⟩,⟨(R Z2484 u128 128),Z5742,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3232 u64 64),(R (R (R Z7237 u10 10) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z986,Z4604,Z986,Z986⟩,⟨(R u43 Z1793 43),Z5410,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2662,(R Z5836 u102 102),Z2662,Z2662⟩,⟨Z3506,Z7406,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u92 Z1023 92),Z4700,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1873,(R Z5446 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2694 49),Z5868,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3799,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1212,Z4850,Z1212,Z1212⟩,⟨Z2197,(R (R Z5544 u23 23) u87 87),Z2197,Z2197⟩,⟨(R u104 Z2878 104),(R Z6751 u10 10),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4224 u102 102),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1412,(R (R Z5231 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z5686 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u92 Z3093 92),(R (R Z7015 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z748 u16 16),Z4470,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,Z5312,Z1617,Z1617⟩,⟨(R u49 Z2523 49),(R Z5764 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R (R Z7298 u16 16) u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R (R Z7577 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1065 u23 23),Z4775,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1962,Z5475,Z1962,Z1962⟩,⟨Z2750,Z6084,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1238,Z4870,Z1238,Z1238⟩,⟨(R u43 Z2218 43),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2956 26),Z6801,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4260 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R Z5260 u102 102),Z1493,Z1493⟩,⟨(R u45 Z2331 45),Z5711,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),(R (R Z7171 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z823,Z4512,Z823,Z823⟩,⟨(R u92 Z1656 92),Z5364,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2557 113),Z5781,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3401,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R (R Z7666 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1105,Z4801,Z1105,Z1105⟩,⟨Z2034,Z5499,Z2034,Z2034⟩,⟨(R Z2786 u102 102),(R Z6264 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3882,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨(R u107 Z2237 107),(R (R Z5580 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2995 u90 90),(R Z6910 u10 10),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4352,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1517,Z5276,Z1517,Z1517⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5729 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3193,(R (R (R Z7201 u10 10) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z921,(R Z4559 u102 102),Z921,Z921⟩,⟨Z1749,(R Z5382 u102 102),Z1749,Z1749⟩,⟨(R u113 Z2617 113),Z5810,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3756,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1133,(R (R Z4820 u23 23) u87 87),Z1133,Z1133⟩,⟨(R u104 (R Z2097 u102 102) 104),(R (R Z5528 u23 23) u87 87),(R u104 (R Z2097 u102 102) 104),(R u104 (R Z2097 u102 102) 104)⟩,⟨(R Z2837 u87 87),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z354,Z4032,Z354,Z354⟩,⟨Z1371,Z5213,Z1371,Z1371⟩,⟨(R u107 Z2270 107),Z5663,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),Z6942,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4396 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,Z5294,Z1582,Z1582⟩,⟨(R u49 Z2505 49),Z5746,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R (R (R Z7247 u10 10) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z992,Z4620,Z992,Z992⟩,⟨(R u107 Z1818 107),Z5416,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2668,Z5849,Z2668,Z2668⟩,⟨Z3525,(R Z7414 u30 30),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7507,(R u65 Z25 65)⟩,⟨Z1027,Z4716,Z1027,Z1027⟩,⟨Z1879,Z5452,Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z5872,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3813,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1216,Z4856,Z1216,Z1216⟩,⟨Z2202,(R (R Z5548 u23 23) u87 87),Z2202,Z2202⟩,⟨(R Z2888 u128 128),(R Z6760 u10 10),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u104 Z392 104),Z4234,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 Z1457 92),Z5247,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2319 109),Z5692,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R (R Z7035 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z755,Z4475,Z755,Z755⟩,⟨(R Z1622 u87 87),(R (R Z5330 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2528 49),Z5768,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1077,Z4783,Z1077,Z1077⟩,⟨Z1996,Z5480,Z1996,Z1996⟩,⟨Z2757,(R (R Z6100 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z262 14),Z3864,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1242,(R Z4878 u102 102),Z1242,Z1242⟩,⟨(R u43 Z2224 43),(R (R Z5568 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2964 26),(R (R Z6828 u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4300,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1498,Z5264,Z1498,Z1498⟩,⟨(R u45 Z2335 45),Z5715,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3151 109),(R (R (R Z7179 u10 10) u16 16) u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4530,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1665,Z5368,Z1665,Z1665⟩,⟨(R u49 Z2576 49),Z5785,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3436,(R Z7338 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R (R Z7686 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1114,Z4806,Z1114,Z1114⟩,⟨Z2048,Z5503,Z2048,Z2048⟩,⟨Z2804,(R (R Z6348 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z321 u23 23),Z3886,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1293,Z5198,Z1293,Z1293⟩,⟨Z2242,(R (R Z5584 u23 23) u87 87),Z2242,Z2242⟩,⟨Z2999,(R Z6918 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4373 u23 23) u87 87),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1554,Z5281,Z1554,Z1554⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5733,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,(R Z7215 u10 10),Z3204,Z3204⟩⟩,⟨⟨Z932,Z4572,Z932,Z932⟩,⟨Z1772,(R Z5392 u102 102),Z1772,Z1772⟩,⟨Z2645,(R Z5821 u102 102),Z2645,Z2645⟩,⟨Z3489,(R Z7379 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R (R Z7816 u64 64) u128 128),Z160⟩,⟨Z1137,(R (R Z4824 u23 23) u87 87),Z1137,Z1137⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5532 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R Z6688 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z374 u16 16),Z4045,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1383 u28 28),Z5218,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2276 107),Z5667,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),(R Z6962 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4404 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1591,Z5300,Z1591,Z1591⟩,⟨(R u113 Z2509 113),Z5751,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3258 u128 128),(R (R (R (R Z7264 u10 10) u30 30) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z999,(R Z4636 u102 102),Z999,Z999⟩,⟨Z1833,(R (R Z5421 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2673,Z5855,Z2673,Z2673⟩,⟨Z3550,(R (R Z7422 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7531 u30 30),(R u65 Z29 65)⟩,⟨Z1031,Z4728,Z1031,Z1031⟩,⟨Z1887,Z5457,Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z6034 u10 10),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1220,(R Z4860 u102 102),Z1220,Z1220⟩,⟨Z2206,(R (R Z5555 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u113 Z2928 113),(R Z6767 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z396,Z4240,Z396,Z396⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),Z5251,(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u109 Z2323 109),Z5699,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3115 45),(R Z7056 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z772,Z4490,Z772,Z772⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5335 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),Z5773,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R Z7316 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R (R Z7632 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1093,(R Z4791 u102 102),Z1093,Z1093⟩,⟨(R Z2020 u40 40),(R Z5486 u102 102),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2773,(R (R (R Z6230 u10 10) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1246,Z4894,Z1246,Z1246⟩,⟨(R u107 Z2228 107),(R (R Z5572 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2975,(R (R Z6880 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4322,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1503,Z5268,Z1503,Z1503⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5720,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3179 u64 64),(R (R Z7184 u10 10) u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4537,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5372,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R Z5791 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R (R Z7344 u16 16) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1125,Z4811,Z1125,Z1125⟩,⟨(R u104 Z2083 104),Z5507,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2818,(R (R Z6446 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z335,(R (R Z3996 u23 23) u87 87),Z335,Z335⟩,⟨(R Z1304 u90 90),Z5203,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5654,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u43 Z3015 43),(R Z6925 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R u12 (R Z589 u10 10) 12) u28 28),(R (R Z4377 u23 23) u87 87),(R (R u12 (R Z589 u10 10) 12) u28 28),(R (R u12 (R Z589 u10 10) 12) u28 28)⟩,⟨(R (R Z1570 u78 78) u90 90),(R Z5285 u102 102),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5737,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R (R (R Z7226 u10 10) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z960,Z4586,Z960,Z960⟩,⟨(R Z1782 u102 102),Z5404,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2650,(R Z5830 u102 102),Z2650,Z2650⟩,⟨Z3498,(R Z7395 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3765,(R (R Z7831 u64 64) u128 128),Z174⟩,⟨Z1141,Z4840,Z1141,Z1141⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5536 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6719,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4200 u23 23) u87 87),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u92 Z1388 92),(R (R Z5223 u23 23) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2301 45),Z5673,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6973 u30 30),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R Z4409 u23 23) u87 87),(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨Z1601,Z5304,Z1601,Z1601⟩,⟨(R u113 Z2513 113),Z5756,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,(R Z7283 u10 10),Z3263,Z3263⟩⟩,⟨⟨Z1008,Z4676,Z1008,Z1008⟩,⟨(R Z1858 u40 40),(R (R Z5425 u23 23) u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2677,Z5859,Z2677,Z2677⟩,⟨Z3570,Z7429,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7440,(R u1 Z18 1)⟩,⟨(R u92 Z1020 92),Z4696,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1866,(R (R Z5430 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u49 Z2687 49),Z5865,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z190,Z3793,Z190,Z190⟩,⟨Z1146,Z4847,Z1146,Z1146⟩,⟨(R Z2177 u10 10),(R (R Z5541 u23 23) u87 87),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2870,(R Z6732 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z384,Z4212,Z384,Z384⟩,⟨(R u92 Z1393 92),(R (R Z5228 u23 23) u87 87),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2311 45),Z5679,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3080,(R (R Z6991 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z724,(R (R Z4414 u23 23) u87 87),Z724,Z724⟩,⟨Z1610,Z5309,Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R Z5761 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R Z7293 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7570,(R u1 Z36 1)⟩,⟨Z1038,Z4772,Z1038,Z1038⟩,⟨Z1949,Z5462,Z1949,Z1949⟩,⟨Z2746,Z6074,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1225 u23 23),Z4866,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2214 43),(R (R (R Z5561 u23 23) u87 87) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2947,Z6788,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1489 u30 30),Z5257,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2328 109),Z5708,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z811,Z4504,Z811,Z811⟩,⟨(R u92 Z1652 92),Z5357,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2554 113),Z5778,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3394,(R Z7327 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z87,Z3683,Z7662,Z87⟩,⟨Z1099,Z4797,Z1099,Z1099⟩,⟨(R u104 Z2028 104),Z5494,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z2783 u102 102),(R Z6248 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z296 u102 102),Z3879,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1251 u87 87),Z4900,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2234 107),(R (R Z5577 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,(R Z6905 u10 10),Z2989,Z2989⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4346,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1514,Z5273,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5725 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7190 u10 10),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5378,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z5802,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R (R Z7366 u16 16) u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3737,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1130,(R (R Z4817 u23 23) u87 87),Z1130,Z1130⟩,⟨(R u104 Z2094 104),(R (R Z5525 u23 23) u87 87),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2834,(R (R Z6490 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z351 u87 87),Z4012,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30),(R (R Z5208 u23 23) u87 87),(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5660,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3031 107),Z6934,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4384 u23 23) u87 87),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1576,(R Z5290 u102 102),Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z5743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),(R (R Z7239 u10 10) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4608,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1801 43),Z5411,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2663,(R Z5837 u102 102),Z2663,Z2663⟩,⟨Z3517,(R (R Z7410 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,(R (R Z7467 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u92 Z1024 92),Z4704,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u104 Z1875 104),Z5447,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2708 113),Z5869,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,(R Z4851 u102 102),Z1213,Z1213⟩,⟨Z2199,(R (R Z5545 u23 23) u87 87),Z2199,Z2199⟩,⟨Z2879,(R Z6752 u10 10),Z2879,Z2879⟩⟩,⟨⟨(R u104 Z389 104),Z4229,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u92 Z1444 92),(R (R Z5232 u23 23) u87 87),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2315 109),Z5688,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u92 Z3094 92),(R (R Z7021 u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z749 u16 16),Z4472,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z5313 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2525 49),(R Z5765 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,(R Z7299 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R Z7579 u30 30),(R u1 Z42 1)⟩,⟨Z1067,(R Z4776 u102 102),Z1067,Z1067⟩,⟨(R Z1964 u40 40),Z5476,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2751,Z6085,Z2751,Z2751⟩⟩,⟨⟨(R u14 Z249 14),Z3861,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1239,Z4874,Z1239,Z1239⟩,⟨(R u43 Z2221 43),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2958,(R (R Z6805 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z449 65),Z4296,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1494,Z5261,Z1494,Z1494⟩,⟨(R u45 Z2332 45),Z5712,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),(R (R Z7173 u10 10) u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4516,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u92 Z1657 92),(R Z5365 u102 102),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2558 113),Z5782,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R Z7332 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R (R Z7681 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1107,Z4802,Z1107,Z1107⟩,⟨Z2035,Z5500,Z2035,Z2035⟩,⟨Z2787,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u26 Z1255 26),(R (R Z5194 u23 23) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2238 107),(R (R Z5581 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2996 u90 90),(R Z6913 u10 10),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4358,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,(R Z5277 u102 102),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5730 u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3201,(R (R Z7206 u10 10) u30 30),Z3201,Z3201⟩⟩,⟨⟨Z922,(R Z4560 u102 102),Z922,Z922⟩,⟨Z1754,Z5384,Z1754,Z1754⟩,⟨Z2626,Z5813,Z2626,Z2626⟩,⟨Z3465,(R Z7373 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3758,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u12 Z156 12)⟩,⟨Z1134,(R (R Z4821 u23 23) u87 87),Z1134,Z1134⟩,⟨(R u104 (R Z2098 u102 102) 104),(R (R Z5529 u23 23) u87 87),(R u104 (R Z2098 u102 102) 104),(R u104 (R Z2098 u102 102) 104)⟩,⟨(R Z2838 u87 87),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z356,Z4036,Z356,Z356⟩,⟨Z1372,(R Z5214 u102 102),Z1372,Z1372⟩,⟨(R u107 Z2271 107),(R Z5664 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3041 107),(R (R Z6945 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4398 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨(R u113 Z2506 113),Z5748,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3248,(R (R Z7257 u10 10) u30 30),Z3248,Z3248⟩⟩,⟨⟨Z993,(R Z4626 u102 102),Z993,Z993⟩,⟨(R u107 Z1819 107),Z5417,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2669,Z5850,Z2669,Z2669⟩,⟨Z3545,Z7415,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z7511 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1028,Z4718,Z1028,Z1028⟩,⟨(R u104 Z1880 104),Z5453,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2718 113),Z5953,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1217,Z4857,Z1217,Z1217⟩,⟨Z2203,(R (R Z5549 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u49 Z2902 49),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z393,Z4236,Z393,Z393⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),Z5248,(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u109 Z2320 109),Z5693,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),(R (R Z7036 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z756,Z4476,Z756,Z756⟩,⟨(R Z1624 u87 87),(R (R Z5331 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2529 49),Z5770,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z7307 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R (R Z7611 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1089 u87 87),(R (R Z4785 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2008,(R Z5483 u102 102),Z2008,Z2008⟩,⟨Z2762,Z6162,Z2762,Z2762⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z1243,(R Z4881 u102 102),Z1243,Z1243⟩,⟨(R u43 Z2225 43),(R (R Z5569 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2965 26),(R Z6848 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4312,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5716,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3153,(R (R Z7180 u10 10) u16 16),Z3153,Z3153⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4532,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1668 92),Z5369,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2579 49),Z5786,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3437,(R Z7339 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R Z7697 u30 30),(R u65 Z118 65)⟩,⟨Z1122,Z4808,Z1122,Z1122⟩,⟨(R u104 Z2080 104),Z5504,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2809 u23 23),(R Z6366 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z3918 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1296,Z5199,Z1296,Z1296⟩,⟨(R u43 Z2243 43),(R (R Z5585 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z6919 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R Z4374 u23 23) u87 87),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨Z1560,Z5282,Z1560,Z1560⟩,⟨Z2435,Z5734,Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R (R Z7218 u10 10) u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4576,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1778 u102 102),(R Z5395 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2646,(R Z5822 u102 102),Z2646,Z2646⟩,⟨Z3491,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3762,(R (R Z7826 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1138,(R (R Z4825 u23 23) u87 87),Z1138,Z1138⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5533 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,Z6694,Z2844,Z2844⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4047,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1384 u28 28),Z5219,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2298 45),Z5670,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3047,Z6963,Z3047,Z3047⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4405 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1593 u23 23),Z5301,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2510 113),Z5752,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3260 u128 128),(R Z7270 u10 10),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1001,(R Z4640 u102 102),Z1001,Z1001⟩,⟨Z1837,(R (R Z5422 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2674,Z5856,Z2674,Z2674⟩,⟨Z3564,Z7423,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u92 Z1032 92),Z4732,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1890,Z5458,Z1890,Z1890⟩,⟨(R u113 Z2726 113),Z6046,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1221,Z4861,Z1221,Z1221⟩,⟨(R u43 Z2210 43),(R (R Z5556 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2934 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4244,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5252,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 Z2324 109),Z5700,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3117 45),(R (R Z7059 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z773,Z4492,Z773,Z773⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5336 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),Z5774,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,Z7639,(R u65 Z68 65)⟩,⟨(R Z1094 u87 87),Z4793,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z2021 u40 40),(R Z5487 u102 102),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2775,(R (R (R Z6232 u10 10) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1247,Z4895,Z1247,Z1247⟩,⟨(R u107 Z2229 107),(R (R Z5573 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2978,(R Z6885 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4324,Z512,Z512⟩,⟨Z1506,(R Z5269 u102 102),Z1506,Z1506⟩,⟨(R u109 Z2356 109),Z5721,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7185 u10 10) u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5373,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2603 113),(R Z5794 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R Z7345 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7729 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1126,Z4812,Z1126,Z1126⟩,⟨(R u104 Z2084 104),Z5508,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2819,(R (R Z6448 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z347 u87 87),Z4001,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1305 u90 90),Z5204,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2247 43),(R Z5655 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R Z6927 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4378 u23 23) u87 87),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5286 u102 102),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5738,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3209,(R (R Z7229 u10 10) u30 30),Z3209,Z3209⟩⟩,⟨⟨(R Z983 u87 87),Z4588,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1784,Z5407,Z1784,Z1784⟩,⟨Z2651,(R Z5831 u102 102),Z2651,Z2651⟩,⟨Z3500,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z179,Z3767,(R (R Z7845 u64 64) u128 128),Z179⟩,⟨Z1142,(R Z4841 u102 102),Z1142,Z1142⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5537 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6722 u30 30),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z380,Z4206,Z380,Z380⟩,⟨(R u92 Z1389 92),(R (R Z5224 u23 23) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2307 45),Z5674,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6974,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R Z4410 u23 23) u87 87),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30)⟩,⟨Z1602,Z5305,Z1602,Z1602⟩,⟨(R u113 Z2515 113),Z5757,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R (R (R Z7286 u10 10) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1016,Z4680,Z1016,Z1016⟩,⟨(R Z1859 u40 40),(R (R Z5426 u23 23) u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2678,Z5860,Z2678,Z2678⟩,⟨Z3572,Z7430,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36639 ok36639)
