import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s33158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 57349) (lf 57349)) (node (lf 88521357615255) (lf 123155503644696) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 14161313828) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 8560118003799113007142) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605864921497911300) (lf 3506497) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 17047060606) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893214411) (lf 1099000917376532542) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 9002947964452679057476) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 3473785) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819161231) (lf 7527172394363048755240) (lf 12819161231) (lf 12819161231)) (node (lf 14027448465) (lf 1153049057083326472) (lf 14027448465) (lf 14027448465)) (lf 17114718415)) (node (node (lf 117108257235091) (lf 864783498371137576) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 950360685572194312) (lf 4362543129) (lf 4362543129)) (node (lf 794713) (lf 936846589766008882) (lf 794713) (lf 794713)) (lf 17114833147))) (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 7822257240352062128152) (lf 106113677861009) (lf 106113677861009)) (node (lf 7822338331541218279556) (lf 1044957720237375526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 140749836845104) (lf 942187) (lf 942187))) (node (node (lf 110511187435657) (lf 3359055) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728186064937) (lf 112163608428616) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301381) (lf 1152998479547695112) (lf 121510062301381) (lf 121510062301381)) (lf 1925227)) (node (node (lf 13892706439) (lf 3539327) (lf 13892706439) (lf 13892706439)) (node (lf 1378133375235407890) (lf 7527136375461634375738) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1728659) (lf 129751768203276) (lf 1728659) (lf 1728659)) (lf 130857723298000)) (node (node (lf 1237139) (lf 1135012670153392192) (lf 1237139) (lf 1237139)) (node (lf 855786745484361882) (lf 950367282910494732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 15973220462) (lf 1007699) (lf 1007699)) (lf 9445872513900345131228))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 9298167903037351002136) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 127558314950704) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 104465953177656) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 138552693194836) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 6789140484234552836104) (lf 61028197556295) (lf 61028197556295)) (lf 1639378441399517284)) (node (node (lf 10035389090457605734408) (lf 11275624488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12013838485) (lf 7600959383852160712768) (lf 12013838485) (lf 12013838485)) (node (lf 729159) (lf 17181032462) (lf 729159) (lf 729159)) (lf 8389566565)) (node (node (lf 101715094462601) (lf 109960827043856) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 1004393986301149204) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 140753058922600) (lf 1728667) (lf 1728667)) (lf 141304358887615))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 14966833214) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 127556503011396) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3309929) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 9298023791147809767454) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523123217) (lf 101164197019656) (lf 44535523123217) (lf 44535523123217)) (lf 139104127590573)) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 16577454265) (lf 9371900862525073948744) (lf 16577454265) (lf 16577454265)) (node (lf 1728711) (lf 1044926383753330726) (lf 1728711) (lf 1728711)) (lf 2089207)) (node (node (lf 1269787) (lf 7084387473004291375120) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 116010826072120) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353237) (lf 7674674287159932289060) (lf 16980353237) (lf 16980353237)) (lf 17248821441)))) (node (node (node (node (lf 155659) (lf 3293453) (lf 155659) (lf 155659)) (node (lf 105014166282383) (lf 9371657641756916432920) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734143692805) (lf 1044951123033391140) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345441441) (lf 127554489745446) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 92918464454791) (lf 3227973) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 113262180548666) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 1062965524495695952) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 1153055658985029712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365067) (lf 3375485) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465014505614) (lf 8265060171711282511912) (lf 104465014505614) (lf 104465014505614)) (node (lf 15101206733) (lf 78074720927756) (lf 15101206733) (lf 15101206733)) (lf 16040960233)) (node (node (lf 14295441557) (lf 954855485616971816) (lf 14295441557) (lf 14295441557)) (node (lf 1515673) (lf 1004407179635572744) (lf 1515673) (lf 1515673)) (node (lf 729113) (lf 882806692772347960) (lf 729113) (lf 729113)) (lf 17114816755))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 7379562404179991855128) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 14161362986) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 15570108464) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3539279) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 138551887888456) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306155323533) (lf 1152999579059339272) (lf 130306155323533) (lf 130306155323533)) (lf 7449960491)) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 9346855575561) (lf 9346855575561)) (node (lf 1532083) (lf 7822320309438543102010) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632900) (lf 10738581518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1990771)) (node (node (lf 1253401) (lf 954875284275494988) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 1071979316256817164) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 1098982773421408318) (lf 1007643) (lf 1007643)) (lf 1139548161054703836))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069458231330) (lf 11544018974) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 99135754527527676485877828) (lf 14161477688) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 129754720993336) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 747672308155727880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15906726093)) (node (node (lf 88520417992841) (lf 1409187) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443187349) (lf 8265060184905422045248) (lf 16443187349) (lf 16443187349)) (node (lf 679959) (lf 129752305074196) (lf 679959) (lf 679959)) (lf 16443662549)) (node (node (lf 101715094446217) (lf 123154966773776) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 14161182740) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 747687701318516772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099197104318))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 116559507521576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311039013001) (lf 14966980688) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 127557308317776) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119165653132) (lf 7600896320263237877800) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750395921) (lf 1153022668803866632) (lf 53331750395921) (lf 53331750395921)) (lf 69826438324303)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (node (lf 16577355943) (lf 9371900865823608832078) (lf 16577355943) (lf 16577355943)) (node (lf 2023647) (lf 828755800662409258) (lf 2023647) (lf 2023647)) (lf 7047159865)) (node (node (lf 10671579275) (lf 9298023783451228373008) (lf 10671579275) (lf 10671579275)) (node (lf 141300197695649) (lf 122608298491966) (lf 141300197695649) (lf 141300197695649)) (node (lf 778319) (lf 127554355527716) (lf 778319) (lf 778319)) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843072142) (lf 8264898033328603856920) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 122606686961702) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191840) (lf 1153049059096592422) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 110512261111943) (lf 3375433) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241161) (lf 139650460008506) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 1099005867393450088) (lf 59928820162629) (lf 59928820162629)) (lf 7047028777)) (node (node (lf 9731956871) (lf 3506557) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 8265096200508301541416) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085524113) (lf 10738565132) (lf 123709085524113) (lf 123709085524113)) (lf 16040927441)) (node (node (lf 2080579607) (lf 900827140340645946) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 1062972116733624328) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 1071957877122252856) (lf 15101272265) (lf 15101272265)) (lf 16846250171))) (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 9371810764144247308312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794375) (lf 1044957720505810986) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 2097200) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160359) (lf 123158993305676) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132676) (lf 10738532360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726059)) (node (node (lf 44531361898505) (lf 1134990677303123992) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308986035) (lf 9298077849736501100602) (lf 16308986035) (lf 16308986035)) (node (lf 119311307415701) (lf 91268994875406) (lf 119311307415701) (lf 119311307415701)) (lf 16846332147)) (node (node (lf 10330428896601853558792) (lf 83572547584016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 950360685974847502) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1071964474192019524) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118))) (node (node (node (lf 13221666949) (lf 3424553) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 112160789856286) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485861384) (lf 1004410481391730744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 1153029269094957112) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 7600815249972386922526) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297806) (lf 1153012773199069192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 130307900154029)) (node (node (lf 114908697043081) (lf 12483584058) (lf 114908697043081) (lf 114908697043081)) (node (lf 134152768077972) (lf 9298086860234290741312) (lf 134152768077972) (lf 134152768077972)) (node (lf 581655) (lf 11007164452) (lf 581655) (lf 581655)) (lf 16443547861)) (node (node (lf 119309428072601) (lf 6862900443329807499280) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564831) (lf 1062972117538930708) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 8560036937906308562980) (lf 8389402717) (lf 8389402717)) (lf 141304359002337))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 12483657786) (lf 11342766215) (lf 11342766215)) (node (lf 7969930299079227113608) (lf 15839518828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 129757942218856) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3285391) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 9371783751342576058408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 127552476479496) (lf 123709085573325) (lf 123709085573325)) (lf 1648386740300103758)) (node (node (lf 7748434236364146507923) (lf 17046986878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 122606285029384) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2023575) (lf 107762877497392) (lf 2023575) (lf 2023575)) (lf 1693418338057388088)) (node (node (lf 837756402512576650) (lf 92369177608216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750441922720) (lf 130856850292846) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827023) (lf 1153049058962374692) (lf 1827023) (lf 1827023)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 1008900884732313624) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 14966636582) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 11945787440) (lf 876645) (lf 876645))) (node (node (lf 92919001325701) (lf 3375437) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 116561118134336) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 5239505895649074839560) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638241481)) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 167129056083984) (lf 1144016571477246010) (lf 167129056083984) (lf 167129056083984)) (node (lf 696403) (lf 936825693676109836) (lf 696403) (lf 696403)) (lf 17248919761)) (node (node (lf 10671562903) (lf 954868685058244672) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 122606285062156) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 13154648132) (lf 761931) (lf 761931)) (lf 1711436586065756252))) (node (node (node (lf 4630618117) (lf 3178789) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 9371846792941266337816) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 1728560) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 140751447654448) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3490135) (lf 2885804043) (lf 2885804043)) (node (lf 128104447385737) (lf 123159127523406) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 1098966279136378888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846250155)) (node (node (lf 44533509398541) (lf 10940039198) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308920467) (lf 9298167921729048674362) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 101164599672846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 10330573028832560971784) (lf 92368640737296) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575611) (lf 1004417075643023374) (lf 12953575611) (lf 12953575611)) (node (lf 2056415) (lf 1098992669026058320) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718))) (node (node (node (lf 1006706695) (lf 3260715) (lf 1006706695) (lf 1006706695)) (node (lf 11611185285) (lf 138549069316126) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 1071972722139840568) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 114361960628286) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 900814494077878302) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 936823494652854280) (lf 44535523156041) (lf 44535523156041)) (lf 16980484301)) (node (node (lf 936828446616682632) (lf 13087801408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416606359) (lf 9371954901322555981888) (lf 12416606359) (lf 12416606359)) (node (lf 1827033) (lf 1071946882005975076) (lf 1827033) (lf 1827033)) (lf 974951)) (node (node (lf 7969822190145161576596) (lf 7084306408210998558736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581121) (lf 122606956314666) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 936838887815643172) (lf 15101305045) (lf 15101305045)) (lf 141304358772929))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515783) (lf 13825835086) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443753096) (lf 16376389748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 134156257230956) (lf 16577798375) (lf 16577798375))) (node (node (lf 43431850270731) (lf 3375481) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040419495) (lf 7822284270745919422504) (lf 16040419495) (lf 16040419495)) (node (lf 14027448521) (lf 17180983304) (lf 14027448521) (lf 14027448521)) (lf 1958123)) (node (node (lf 1243006692703223812) (lf 878307491057238046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107989973884518550) (lf 1004396184519131144) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973385289) (lf 134151156957232) (lf 5973385289) (lf 5973385289)) (lf 8389615675)) (node (node (lf 10551960982613777399830) (lf 109961363914776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1004393987374891044) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1044926379994775590) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 138548666662936) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 14966620196) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 1153022670817132582) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79791760605869320014209030) (lf 3522881) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 950373883738456132) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1153035866970128452) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593089371192508422) (lf 3506553) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 7822320299542938452008) (lf 16040583335) (lf 16040583335)) (node (lf 123709085556937) (lf 1153051256106614792) (lf 123709085556937) (lf 123709085556937)) (lf 2089199)) (node (node (lf 14295408787) (lf 878307491728326696) (lf 14295408787) (lf 14295408787)) (node (lf 3825541145) (lf 1004403881100640264) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 140749435043890) (lf 6510288921) (lf 6510288921)) (lf 16980599027))) (node (node (node (lf 1597579) (lf 3375385) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 8264979098121896673304) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 1071972720931880998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 12751192112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3408207) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 113263120072776) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 720654014831771656) (lf 130306155323589) (lf 130306155323589)) (lf 7449976939)) (node (node (lf 13892837519) (lf 10939924496) (lf 13892837519) (lf 13892837519)) (node (lf 1378164162030886946) (lf 7822284280641524072506) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 1744981) (lf 17181016076) (lf 1744981) (lf 1744981)) (lf 140753462198480)) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078634) (lf 950373879980359692) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 2097312) (lf 679963) (lf 679963)) (lf 1153060609606975724))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 9371954879332323426328) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 17181696048) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 107764488110136) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 8560118005452542083208) (lf 139652204838996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644900102929465414) (lf 90169080578056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1639370194860933196)) (node (node (lf 79724190736521) (lf 11274838056) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138213) (lf 8265042170506912530496) (lf 16443138213) (lf 16443138213)) (node (lf 974937) (lf 1153029266276384782) (lf 974937) (lf 974937)) (lf 8389566549)) (node (node (lf 88520954912905) (lf 112159850332176) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 1004396185324437524) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 140753327358060) (lf 2056395) (lf 2056395)) (lf 140204578824383))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 1324080283297005574) (lf 109962437656616) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 119310502109321) (lf 14161576004) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 129755526299716) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3342697) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 7084387486198430908456) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 7231952413996934955016) (lf 53331750412305) (lf 53331750412305)) (lf 130307497500845)) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 12416508055) (lf 9371954905720602493000) (lf 12416508055) (lf 12416508055)) (node (lf 2023635) (lf 1062940782262845478) (lf 2023635) (lf 2023635)) (lf 2023655)) (node (node (lf 2080595987) (lf 9297996761853464100880) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047669808) (lf 122607895838776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 8560118002699601379364) (lf 16980353229) (lf 16980353229)) (lf 1157564759124213952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 6862945483724127797272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 1044957720103157796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 129753513033766) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 140751447679056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1153051262549065832) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782310) (lf 9371864816135868874792) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085556881) (lf 7674485122781442850828) (lf 123709085556881) (lf 123709085556881)) (lf 17248936173)) (node (node (lf 14295408773) (lf 1134999473396146216) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 1004417075240370184) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 936849888300892216) (lf 15101272277) (lf 15101272277)) (lf 17114816747))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 1008894837821472912) (lf 7527136356769936703512) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302198343) (lf 14966669354) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 15838576688) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 139651399532616) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 738678308946083848) (lf 130306960629957) (lf 130306960629957)) (lf 16040960235)) (node (node (lf 26939175854093) (lf 10939990040) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466515) (lf 8265042167208377647162) (lf 1466515) (lf 1466515)) (node (lf 102762089264516544363790356) (lf 936836692953399310) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852679219)) (node (node (lf 31337759301653) (lf 1008922875703066708) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227823600260169882) (lf 122606285078542) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 140750240350270) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153060609204256988))) (node (node (node (lf 11074117765) (lf 3260711) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 102265185058846) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135164195684672269221896) (lf 14966784056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 130854232637496) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 1342104577679573002) (lf 6862945487022662680606) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 131405532684431) (lf 6789149491433807593480) (lf 131405532684431) (lf 131405532684431)) (lf 15906726061)) (node (node (lf 114908697059465) (lf 1409091) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443023509) (lf 9371864829330008408128) (lf 16443023509) (lf 16443023509)) (node (lf 778311) (lf 747687708834709540) (lf 778311) (lf 778311)) (lf 139104664461525)) (node (node (lf 119307280490633) (lf 138548129792016) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 14966489108) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 6789149506826970382372) (lf 1810525) (lf 1810525)) (lf 9445881518900173848766))) (node (node (node (lf 13355835527) (lf 3227955) (lf 13355835527) (lf 13355835527)) (node (lf 1384615) (lf 123156577386536) (lf 1384615) (lf 1384615)) (node (lf 128107132035209) (lf 15570985064) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 129756331606096) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983303844) (lf 7822257249148155150376) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750363153) (lf 104462731952136) (lf 53331750363153) (lf 53331750363153)) (lf 69826438291535)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 12819161239) (lf 9372081019704308629600) (lf 12819161239) (lf 12819161239)) (node (lf 1826967) (lf 11409817642) (lf 1826967) (lf 1826967)) (lf 1693418338862825560)) (node (node (lf 12550660251) (lf 9371810759746200797200) (lf 12550660251) (lf 12550660251)) (node (lf 106115624272032) (lf 116011631378500) (lf 106115624272032) (lf 106115624272032)) (node (lf 1040479) (lf 129753378816036) (lf 1040479) (lf 1040479)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 9297915701458217795608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 950360687585460262) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005126304) (lf 11408900138) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 84122371432581) (lf 3408201) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061861) (lf 109964048269376) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 1099008066416705644) (lf 44535388872717) (lf 44535388872717)) (lf 13282128667113555558440)) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 9298167911833444024360) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027399313) (lf 936836692819181580) (lf 14027399313) (lf 14027399313)) (lf 17248936145)) (node (node (lf 2080563219) (lf 954870335869190202) (lf 2080563219) (lf 2080563219)) (node (lf 12953526425) (lf 1071972718918615048) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 1098979474886524984) (lf 15101272217) (lf 15101272217)) (lf 9372081034555501134010))) (node (node (node (lf 4630585349) (lf 3473695) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453030032) (lf 7822320290746845429784) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 1099000916034355242) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 936856480001851440) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 128104447402121) (lf 138552156323916) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 882793497022201864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846282987)) (node (node (lf 44533509398543) (lf 1143997876691820568) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 8265096210403906191418) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 9529851918) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 10330573011789929414664) (lf 6198790635077291409424) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 14161133582) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 140750643003460) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 113260301500446) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 936849883133509688) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 8560226100085774745656) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 93467615510536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980484325)) (node (node (lf 114909770817677) (lf 12482797626) (lf 114909770817677) (lf 114909770817677)) (node (lf 134152365310100) (lf 9371873836529263165504) (lf 134152365310100) (lf 134152365310100)) (node (lf 974871) (lf 936838893184614436) (lf 974871) (lf 974871)) (lf 1135041812513980628)) (node (node (lf 119309428007049) (lf 7084261372214724771856) (lf 119309428007049) (lf 119309428007049)) (node (lf 2089151) (lf 122606553661476) (lf 2089151) (lf 2089151)) (node (lf 6241820749) (lf 1153012775078117412) (lf 6241820749) (lf 6241820749)) (lf 141304359002305))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 12886310976) (lf 15503532199) (lf 15503532199)) (node (lf 8560226109437932765320) (lf 15973638254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 130857453863016) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129753983254668) (lf 7379562412976084877352) (lf 129753983254668) (lf 129753983254668)) (node (lf 14027448525) (lf 129751499767816) (lf 14027448525) (lf 14027448525)) (lf 1648386740300070990)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 1004392885984198664) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002143725928598) (lf 114359947362352) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1693417238545760312)) (node (node (lf 1302559) (lf 11543969816) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 17181179987) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2089183) (lf 828753594659766310) (lf 2089183) (lf 2089183)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 1135001674298916888) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377247941) (lf 950363986120392742) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 12348489776) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 3391821) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999397) (lf 123158187999296) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 720652915320127496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15638241449)) (node (node (lf 113810124955787) (lf 3441023) (lf 113810124955787) (lf 113810124955787)) (node (lf 167130062790672) (lf 954875282731991116) (lf 167130062790672) (lf 167130062790672)) (node (lf 1745107) (lf 140746883989516) (lf 1745107) (lf 1745107)) (lf 17248886993)) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 1004393985764278284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007709) (lf 13959954512) (lf 1007709) (lf 1007709)) (lf 1711436586065690716))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 9298086838244058185752) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 1826864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 140753058463792) (lf 1990851) (lf 1990851))) (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 128105521160329) (lf 138552290541646) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898083468) (lf 140748226887688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15772246187)) (node (node (lf 44533509398537) (lf 10603749406) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416606373) (lf 9371954898024021098554) (lf 12416606373) (lf 12416606373)) (node (lf 9002984002601856041108) (lf 107761669537806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 88520954929301) (lf 11543904272) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581247) (lf 140752454795278) (lf 1581247) (lf 1581247)) (node (lf 1826971) (lf 140751448309840) (lf 1826971) (lf 1826971)) (lf 141304358985975))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 15369347237) (lf 139648580960286) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 1099000916973879352) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 129755123646526) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006482650996746) (lf 3342691) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 15772115115) (lf 1144008873956327454) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 1044909887320358920) (lf 53331750412365) (lf 53331750412365)) (lf 16980484269)) (node (node (lf 936836693155233932) (lf 13423108168) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16577405107) (lf 9372081002112122585152) (lf 16577405107) (lf 16577405107)) (node (lf 1777863) (lf 140748495519780) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 7969822186296669536392) (lf 7600815242275805528080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 14161281072) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 1044925280483147812) (lf 15101305037) (lf 15101305037)) (lf 17249050849))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503515783) (lf 14228488276) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 2097363) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 17181802604) (lf 15638257863) (lf 15638257863))) (node (node (lf 43431850270727) (lf 3408249) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819193999) (lf 8265006128515753967656) (lf 12819193999) (lf 12819193999)) (node (lf 114912858284177) (lf 1153025967338799112) (lf 114912858284177) (lf 114912858284177)) (lf 17114718439)) (node (node (lf 1243039678253408274) (lf 918841536971112478) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1515577) (lf 122604673695752) (lf 1515577) (lf 1515577)) (node (lf 729173) (lf 17181179952) (lf 729173) (lf 729173)) (lf 8523833459)) (node (node (lf 10551960982613777399822) (lf 112160387203096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 122606552743972) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 140748628820006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 139648178307096) (lf 105014166282395) (lf 105014166282395)) (node (lf 55530505183301) (lf 950363985986175012) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474209) (lf 107763280150566) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 109963645616186) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 1062965523690389572) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 1153051260133146692) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593097067841052682) (lf 3187075) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040386703) (lf 8265042157312772997160) (lf 16040386703) (lf 16040386703)) (node (lf 14027432137) (lf 720654015100207116) (lf 14027432137) (lf 14027432137)) (lf 1958095)) (node (node (lf 10268876933) (lf 900812295390167080) (lf 10268876933) (lf 10268876933)) (node (lf 1581241) (lf 14161084424) (lf 1581241) (lf 1581241)) (node (lf 729161) (lf 12349341752) (lf 729161) (lf 729161)) (lf 16980599019))) (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 9297996766251510611992) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 1099000915765919782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 13153894448) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3440975) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 116561655005256) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 639585917098639368) (lf 114912724033677) (lf 114912724033677)) (lf 7315742795)) (node (node (lf 7600770206283894702214) (lf 9664225296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1378164161560985618) (lf 8265006138411358617658) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 51132995510293) (lf 1153035863212032012) (lf 51132995510293) (lf 51132995510293)) (lf 140753462165712)) (node (node (lf 1302679) (lf 918844288233209928) (lf 1302679) (lf 1302679)) (node (lf 1126004372998078618) (lf 1044957718492545036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 882809991307231294) (lf 1007691) (lf 1007691)) (lf 1153060609606975708))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 9372080980121890029592) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 14161428530) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 114361557975096) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 138553498501216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100948774286038799349235726) (lf 8560027915313891016712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1639378441399517260)) (node (node (lf 88520417992845) (lf 13087604776) (lf 88520417992845) (lf 88520417992845)) (node (lf 12416491669) (lf 9298059838636526469184) (lf 12416491669) (lf 12416491669)) (node (lf 729111) (lf 1153049057485979662) (lf 729111) (lf 729111)) (lf 139104664576213)) (node (node (lf 101715631349909) (lf 113259361976336) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 950360686377500692) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 140753461575790) (lf 1663131) (lf 1663131)) (lf 9445881521099734106334))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 1324114368224616482) (lf 112161460944936) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128106595131529) (lf 14966882372) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 130855037943876) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3178861) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 7379535391378320605224) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 8560117987306438590472) (lf 53331750395977) (lf 53331750395977)) (lf 139104127393965)) (node (node (lf 3422740499) (lf 14228414548) (lf 3422740499) (lf 3422740499)) (node (lf 16577405095) (lf 8265069198701746569292) (lf 16577405095) (lf 16577405095)) (node (lf 1728663) (lf 1071947981517602854) (lf 1728663) (lf 1728663)) (lf 7986815033)) (node (node (lf 3959676955) (lf 9371783738148436525072) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 1728672) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826911) (lf 1153022670682914852) (lf 1826911) (lf 1826911)) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 7084306412609045069848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 1071972720797663268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 1153029267886997542) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92919001325703) (lf 3342661) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174537) (lf 123157785346106) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 1062977070374420584) (lf 1679437) (lf 1679437)) (lf 7047274569)) (node (node (lf 113809185431691) (lf 3416479) (lf 113809185431691) (lf 113809185431691)) (node (lf 130853293572238) (lf 8265069178910537269288) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027432081) (lf 1152999579327774732) (lf 14027432081) (lf 14027432081)) (lf 16040960209)) (node (node (lf 954846693886673028) (lf 1144021519011135528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526425) (lf 1044957718224109576) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 1044936279357980728) (lf 14564368585) (lf 14564368585)) (lf 17114816699))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079192) (lf 7822284261949826400280) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 1004410480452206634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 15972810800) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3375445) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 113263388508236) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 747685508200841224) (lf 121509793800333) (lf 121509793800333)) (lf 16846266603)) (node (node (lf 44531361898509) (lf 13087473688) (lf 44531361898509) (lf 44531361898509)) (node (lf 1990835) (lf 9298059835337991585850) (lf 1990835) (lf 1990835)) (node (lf 102762974726248130400632852) (lf 140748226936846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8255332403)) (node (node (lf 31337759301641) (lf 1008922877850550356) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 950349690858405902) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 936856485370658884) (lf 1827037) (lf 1827037)) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069256880132) (lf 105563719991326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527523827993837576) (lf 950363987328352312) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852630117) (lf 17181376568) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 1342130966965346338) (lf 7084306415907579953182) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8781650092566125297862) (lf 91268592222216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104127639757)) (node (node (lf 114909770817679) (lf 1597612) (lf 114909770817679) (lf 114909770817679)) (node (lf 101167016476820) (lf 7822347334334842257472) (lf 101167016476820) (lf 101167016476820)) (node (lf 778263) (lf 765702107344224292) (lf 778263) (lf 778263)) (lf 16980549861)) (node (node (lf 101715631349897) (lf 139647641436176) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819325087) (lf 1004407180440879124) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 91270471270436) (lf 6510321749) (lf 6510321749)) (lf 9408965512754617893054))) (node (node (node (lf 11208417415) (lf 3277107) (lf 11208417415) (lf 11208417415)) (node (lf 11342766215) (lf 138549740404776) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906121) (lf 15571083368) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 134154378182736) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3342701) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8264979106917989695528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502259728) (lf 107761266884616) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1648386740300103782)) (node (node (lf 10403111059) (lf 16912769148) (lf 10403111059) (lf 10403111059)) (node (lf 16577454247) (lf 950340894362599432) (lf 16577454247) (lf 16577454247)) (node (lf 2023623) (lf 101165807632432) (lf 2023623) (lf 2023623)) (lf 1693418338862825528)) (node (node (lf 12550627475) (lf 7822320286348798918672) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 116012436684880) (lf 140750441922744) (lf 140750441922744)) (node (lf 778271) (lf 17181212708) (lf 778271) (lf 778271)) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 9371702677753190219800) (lf 88521357598865) (lf 88521357598865)) (node (lf 112713432342661) (lf 1004403883113906214) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397715736690848) (lf 129753781469226) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 92918464454789) (lf 3424585) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 112163071557696) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 140753327775852) (lf 59928820162573) (lf 59928820162573)) (lf 15638257865)) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381381648) (lf 9371954888128416448552) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206673) (lf 140748226920460) (lf 15101206673) (lf 15101206673)) (lf 17248919785)) (node (node (lf 2080563207) (lf 1135009371618508858) (lf 2080563207) (lf 2080563207)) (node (lf 12416524441) (lf 1099000913752653832) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 140749837697080) (lf 14564270233) (lf 14564270233)) (lf 2072701))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 101160640249904) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 140750642249776) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3359063) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 139651667968076) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707800064226900869260) (lf 936836692550746120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943819)) (node (node (lf 26939175837705) (lf 1143997876692082712) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824083) (lf 9298113878533520130106) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 936826793187737614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846348531)) (node (node (lf 10330573028832560988180) (lf 7822104113566684741648) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 14966439950) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 1044949473497514064) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749829) (lf 116558836432926) (lf 11342749829) (lf 11342749829)) (node (lf 110514274869385) (lf 1044957721445335096) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1153035866164822072) (lf 7852564517) (lf 7852564517))) (node (node (lf 1206973497100812292) (lf 3228003) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15772000427) (lf 9371702681051725103134) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 828737101985349640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 15906676941)) (node (node (lf 114909770817673) (lf 13087752250) (lf 114909770817673) (lf 114909770817673)) (node (lf 134152767963284) (lf 8265096213702441074752) (lf 134152767963284) (lf 134152767963284)) (node (lf 103367511432038938879508502) (lf 1044925284241702948) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023543)) (node (node (lf 6789122479188201341064) (lf 9371657637358869921808) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 116009618112550) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 828752495148138532) (lf 8389369941) (lf 8389369941)) (lf 17249067233))) (node (node (node (lf 22541666164743) (lf 3391803) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368199) (lf 13423181896) (lf 1368199) (lf 1368199)) (node (lf 8560262138234951729288) (lf 15973736558) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 17181769832) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819194023) (lf 7527136365566029725736) (lf 12819194023) (lf 12819194023)) (node (lf 114912858316945) (lf 130851011411976) (lf 114912858316945) (lf 114912858316945)) (lf 17114718443)) (node (node (lf 46730922074131) (lf 878294296917508126) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986675349635222) (lf 950350789967396872) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 127554087092272) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 34636696870935) (lf 102264782405656) (lf 34636696870935) (lf 34636696870935)) (node (lf 140750441873568) (lf 17181597856) (lf 140750441873568) (lf 140750441873568)) (node (lf 1826975) (lf 11140464678) (lf 1826975) (lf 1826975)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 1144008873553674264) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 1004410480183771174) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 936849882931986480) (lf 876647) (lf 876647))) (node (node (lf 110512261111941) (lf 3440973) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 138551351017536) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 630578717843881992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638012073)) (node (node (lf 13892706443) (lf 3473791) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381381648) (lf 1008922876307046484) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728707) (lf 1153022669072302092) (lf 1728707) (lf 1728707)) (lf 1153052362330144976)) (node (node (lf 1253527) (lf 1008911880586788928) (lf 1253527) (lf 1253527)) (node (lf 11585104751532957843482) (lf 14161117196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761883) (lf 15570567272) (lf 761883) (lf 761883)) (lf 141304224768245))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 8265096191712208519192) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 114354779979824) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 129754318340146) (lf 1990819) (lf 1990819))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 828755251310133384) (lf 139651802185806) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 6125057697579801018376) (lf 1695823) (lf 1695823)) (lf 9224444023324234301610)) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416606357) (lf 9372080998813587701818) (lf 12416606357) (lf 12416606357)) (node (lf 9003002017000365523092) (lf 114358739402766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 88520954929289) (lf 102264245534736) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575583) (lf 950349691261059092) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 1062977066146562152) (lf 1728715) (lf 1728715)) (lf 141304358985967))) (node (node (node (lf 2617368583) (lf 3326251) (lf 2617368583) (lf 2617368583)) (node (lf 125905692565637) (lf 11544100904) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035269) (lf 12751364158) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 17181425726) (lf 15638241477) (lf 15638241477))) (node (node (lf 1207006482449645572) (lf 3178857) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 129205167022219) (lf 7379535385880762466334) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523155985) (lf 140746615554056) (lf 44535523155985) (lf 44535523155985)) (lf 15906480301)) (node (node (lf 936836693155233928) (lf 13423370312) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12819308711) (lf 8265069196502723313736) (lf 12819308711) (lf 12819308711)) (node (lf 2023641) (lf 11141382182) (lf 2023641) (lf 2023641)) (lf 2023667)) (node (node (lf 7969822190145161576584) (lf 7822176171160722800656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047669808) (lf 14966587440) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 140748494602276) (lf 16980386013) (lf 16980386013)) (lf 17249050817))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 15033794656) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 2097375) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 17181818990) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583339) (lf 9298023796645367906344) (lf 16040583339) (lf 16040583339)) (node (lf 15101206735) (lf 1153029265873731592) (lf 15101206735) (lf 15101206735)) (lf 16040911055)) (node (node (lf 1243039678052057092) (lf 954870333990141982) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953443865) (lf 950357387037261832) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 11946688562) (lf 5973385241) (lf 5973385241)) (lf 8523833451)) (node (node (lf 10551960982613777367054) (lf 113259898847256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 950360687451242532) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 101166210285606) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 155655) (lf 155655)) (node (lf 88521357582479) (lf 7084261376612771282968) (lf 88521357582479) (lf 88521357582479)) (node (lf 42336097181701) (lf 1004407181514620964) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 114360350015526) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84122371432583) (lf 3178821) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061863) (lf 112162668904506) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772278987) (lf 1062972120760156228) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 1153055658179723332) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593097067841052678) (lf 3219847) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040583311) (lf 9371846801737359360040) (lf 16040583311) (lf 16040583311)) (node (lf 114912724066449) (lf 639588116121894924) (lf 114912724066449) (lf 114912724066449)) (lf 17114718415)) (node (node (lf 117108257235077) (lf 900827139132686376) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515689) (lf 14966390792) (lf 1515689) (lf 1515689)) (node (lf 5973286937) (lf 855785095008075832) (lf 5973286937) (lf 5973286937)) (lf 16980598971))) (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 9371783742546483036184) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 140752454991910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 13959299120) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3457359) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 123158724870216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 121510062301325) (lf 78074452492296) (lf 121510062301325) (lf 121510062301325)) (lf 7315742763)) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 9298023806540972556346) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 87970460073998) (lf 64327135043605) (lf 64327135043605)) (lf 140753327947984)) (node (node (lf 1237127) (lf 954875282128011340) (lf 1237127) (lf 1237127)) (node (lf 1126004372998013082) (lf 1062965519932293132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 1044939577892864062) (lf 614427) (lf 614427)) (lf 1153060609606910172))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 1315073083908046852) (lf 92369580261406) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729796874249) (lf 14966734898) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 127555697705016) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962452104) (lf 139653010145376) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465358) (lf 1153011673687425032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484331)) (node (node (lf 114908697059469) (lf 1409059) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443187365) (lf 7822338327135587500096) (lf 16443187365) (lf 16443187365)) (node (lf 680007) (lf 855771900063236116) (lf 680007) (lf 680007)) (lf 16980549875)) (node (node (lf 119307817394325) (lf 116557896908816) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564859) (lf 1004403881905946644) (lf 1564859) (lf 1564859)) (node (lf 2056347) (lf 140753864228980) (lf 2056347) (lf 2056347)) (lf 9445881521099733975230))) (node (node (node (lf 10134610055) (lf 3326257) (lf 10134610055) (lf 10134610055)) (node (lf 10847144904496058220550) (lf 113260972589096) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 14161674320) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 17181474884) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 7527109343968265453608) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 8707691939896383438856) (lf 44535388905489) (lf 44535388905489)) (lf 1957999)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 12819259559) (lf 8265096221399022469198) (lf 12819259559) (lf 12819259559)) (node (lf 1827015) (lf 140748629737510) (lf 1827015) (lf 1827015)) (lf 7852597305)) (node (node (lf 10671579283) (lf 7379562399781945344016) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 1826976) (lf 141300197744801) (lf 141300197744801)) (node (lf 794719) (lf 114360215797796) (lf 794719) (lf 794719)) (lf 3195139)))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104910) (lf 7822176175558769311768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 140751649669156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 8560226090190170095654) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110511187370119) (lf 3211591) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 138550948364346) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 1071984268823871592) (lf 59928551710789) (lf 59928551710789)) (lf 7047258185)) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 130854635782286) (lf 9371873823335123632168) (lf 130854635782286) (lf 130854635782286)) (node (lf 15101206729) (lf 87970325856268) (lf 15101206729) (lf 15101206729)) (lf 17248936169)) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1062965519663857672) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1062950677867495480) (lf 14564368537) (lf 14564368537)) (lf 16846315707))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079184) (lf 9298023787849274884120) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893181639) (lf 1004417077522071594) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 16375513136) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 116561923440716) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886822541) (lf 87970057420808) (lf 130305886822541) (lf 130305886822541)) (lf 15906726091)) (node (node (lf 26939175854089) (lf 1134990677302861848) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824083) (lf 9371846811632964010042) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771141) (lf 90169483231246) (lf 134704738771141) (lf 134704738771141)) (lf 16577896691)) (node (node (lf 31337759285257) (lf 1135023667417153620) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 950350790370050062) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1062957274937262148) (lf 1810643) (lf 1810643)) (lf 69827243663423))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 11611218085) (lf 109961766567966) (lf 11611218085) (lf 11611218085)) (node (lf 99135754527527676485877768) (lf 1004407182856798264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 1153025970560024632) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 1342130965958639626) (lf 7527028273677414498334) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8191291231262545068174) (lf 8560036922513145774088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104127639725)) (node (node (lf 88520417976457) (lf 12482723875) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768077988) (lf 8265069192104676802624) (lf 134152768077988) (lf 134152768077988)) (node (lf 974919) (lf 90170691289124) (lf 974919) (lf 974919)) (lf 16980549845)) (node (node (lf 119307817394313) (lf 6198817656675055681552) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866527) (lf 1044957719029415956) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 7674593222366639472676) (lf 6510321741) (lf 6510321741)) (lf 17249067261))) (node (node (node (lf 13356032135) (lf 3309875) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 139649252048936) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769540) (lf 15839420524) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 17181573200) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3162479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303820) (lf 9297996775047603634216) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912858317001) (lf 114358336749576) (lf 114912858317001) (lf 114912858317001)) (lf 1648378493627318350)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 1004384089891045384) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1630359) (lf 1310768) (lf 1630359) (lf 1630359)) (lf 1693418338862694456)) (node (node (lf 12550627467) (lf 86871619387416) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 129756533358700) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 8560226089090658467876) (lf 1843423) (lf 1843423)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 954857689203769368) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 14161330214) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 17181261866) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3457353) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128485) (lf 113262583201856) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 140753462091886) (lf 59928551661581) (lf 59928551661581)) (lf 15638257833)) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 167130062790696) (lf 1135009372222488634) (lf 167130062790696) (lf 167130062790696)) (node (lf 8265082710607389065360) (lf 9395634188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 15906709713)) (node (node (lf 10268893331) (lf 1135014320964337722) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 1004380791624548364) (lf 1531963) (lf 1531963)) (node (lf 1008925627771322520) (lf 12751994942) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 14020088513050675347548))) (node (node (node (lf 2483134469) (lf 3522847) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 9298059816646293913624) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 122607894986800) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1044949469739221040) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160357) (lf 116562057658446) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132620) (lf 1044923083607834632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943787)) (node (node (lf 44531361882121) (lf 10603487262) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308986035) (lf 9371900854828492554298) (lf 16308986035) (lf 16308986035)) (node (lf 8117540287063797563540) (lf 140747018207246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 10330573028832560988168) (lf 86871082516496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575611) (lf 936826793389326350) (lf 12953575611) (lf 12953575611)) (node (lf 1827019) (lf 1071971071261786192) (lf 1827019) (lf 1827019)) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 15369314469) (lf 123155906297886) (lf 15369314469) (lf 15369314469)) (node (lf 128107132035271) (lf 1062965522885083192) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1153051259327840312) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3260771) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167038635) (lf 837764099294576670) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 9127198728) (lf 1712209) (lf 1712209)) (lf 15906676909)) (node (node (lf 720655664502898824) (lf 12886237248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416606375) (lf 9371900858127027437632) (lf 12416606375) (lf 12416606375)) (node (lf 1777875) (lf 1062939682751217700) (lf 1777875) (lf 1777875)) (lf 1040503)) (node (node (lf 7969714099905612644488) (lf 6862945479326081286160) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 122606687879206) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 11006246948) (lf 8389369933) (lf 8389369933)) (lf 17249067201))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 22541666230281) (lf 22541666230281)) (node (lf 1892519) (lf 13691617356) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443769480) (lf 16376291444) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 130857722298476) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 11476983951) (lf 7600923341861002149928) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573321) (lf 134149546344456) (lf 123709085573321) (lf 123709085573321)) (lf 16040943823)) (node (node (lf 46730922074117) (lf 864780749256523806) (lf 46730922074117) (lf 46730922074117)) (node (lf 1107989974287171734) (lf 1004393985495842824) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288981) (lf 129753110380592) (lf 6510288981) (lf 6510288981)) (lf 8523849851)) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 950350791846445092) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 936839987327270950) (lf 1843297) (lf 1843297)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 7084387477402337886232) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 1004417077253636134) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1044936275599491120) (lf 942183) (lf 942183))) (node (node (lf 92919001391241) (lf 3457357) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 139650862661696) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713566560397) (lf 76974940848136) (lf 112713566560397) (lf 112713566560397)) (lf 1049465172316979368)) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 1144037462198173792) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 114358605185036) (lf 1990867) (lf 1990867)) (lf 140753462198504)) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124557991190806554) (lf 14966423564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680011) (lf 15839002732) (lf 680011) (lf 680011)) (lf 141304224719085))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 9371900836136794882072) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 116012436029488) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 17181327410) (lf 1597603) (lf 1597603))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 1044936279962468516) (lf 123159530176596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806735) (lf 738665108900970504) (lf 61028331806735) (lf 61028331806735)) (lf 1941613)) (node (node (lf 10035389090457605750792) (lf 11274616867) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16443187379) (lf 7527172407557188288576) (lf 16443187379) (lf 16443187379)) (node (lf 729171) (lf 129751902421006) (lf 729171) (lf 729171)) (lf 8389566579)) (node (node (lf 101715631349911) (lf 105562780467216) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341567) (lf 950350790772703252) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 1071984265401319528) (lf 2056403) (lf 2056403)) (lf 141304358953199))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 102265856147496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 14161526846) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 114362363281476) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006482650996740) (lf 3211625) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 8633913990596238000266) (lf 7822257243650597011486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412361) (lf 97865662087176) (lf 53331750412361) (lf 53331750412361)) (lf 139104127590605)) (node (node (lf 936836693155217544) (lf 13691543628) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819308695) (lf 8265096218100487585864) (lf 12819308695) (lf 12819308695)) (node (lf 1777815) (lf 936839992696242214) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 7969822190145161560200) (lf 9371702673355143708688) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926223028280) (lf 101165807853624) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 101166076067876) (lf 14832804045) (lf 14832804045)) (lf 141304224555201))) (node (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 16912842876) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214667) (lf 1004410481794383934) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 17181868148) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040419471) (lf 9371810772940340330536) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573265) (lf 1153035862943596552) (lf 123709085573265) (lf 123709085573265)) (lf 1958119)) (node (node (lf 10268876947) (lf 878304193193394216) (lf 10268876947) (lf 10268876947)) (node (lf 4362543145) (lf 828737103797354504) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 855781796473192498) (lf 6510288969) (lf 6510288969)) (lf 8523833403)) (node (node (lf 86441664369572064459407374) (lf 116558433779736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 1004403882979688484) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 7674674288259443916838) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449))))))
set_option maxRecDepth 524288 in
private def p33158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0c3b546e18dc207e23e9c7610fa50fbe3eb83ee9fff06747e9c58f03b11f4e2f987d31fa53ff61db8ffb870a0faa7fcc5b30b6a0e927fbc5190e8614b27fac3cb1e753fce3ab83b11edd3fc60fc8f4b07c53fbe3ed86109fdb3d241f04feb8f1a3faa79bc7030be61d8479b4feb8e061f327f4c58f1f413e0e2da85ad1f053f9e0508eb89fcb17bc3f08fca9fc73ad447d4fe18126021c0144fdf8eae3d727aac5e70b0217447aa4875921a21d27eec0c100513f6e7be88f8916b245c45a85549fb31d6c3af86409faf17bc28785910c19220e44288829fab2474453c8f5114d3f4e3c087c69fa301e40db4fcf8e9e17843d24fcd8f663dfc2fe4fcb8a2a184a7e4c7df0bba184229cc1890a713f1e19483508187030c0144fc58a02134a7e1c54f089d3e162ed85090c193d062fa83bd1e82017c1084f418bea0ef47c28f4103ce00a27e0c57f09d617ea7dfc11304653e4643d8881122e233c41688cd1f2207e2795c51b1e553ef67b8819111a207e441bc885106d3eee1e383729f73176c285860e9f6f23247dac8ff10493ece43d8881122e233c41688cd03f216742fe4f4d9e9a07e27a4cf4912293ec62fa83cd1d253ebe2fa8f43879a3d0a7d6c70109993eae2f983c5041a171c3e34f879f0e20b27d4c5830bce07947cb81f89f4f1e2c3c486409f4b147c3c4873a9f4717cc3c683cf0f993e8628d85df0a713e7e28d85389f3b104429a4f9b8a3614d27ccc8cf11993e5e74b81b49f2b06447b340b1834610cc2b940af815e00340584f93905a245c43d83e09f2315142fe4f8f8e061f127c6c32907413e2e3bc87989f130ca41d246f58dea1bec3204f598bd63d627c3c91711893e162fa83bd1f0706941064f598bfa231448b882d122a3d627c0c1e90212082a7adc3df119a233c44048af9eb622ba7bfc8c51efb245c48a4f7b86520dca7bcc5e30db21e9a7bac3c90bea3dd27bbc8c51d213dd60d28e929ee709dc1bc4f718b0617f27b7c7b3122a245c7b6c87b07bd3dae21784769ed324344854f678bda0ebc0f281f89ecb11447b1c8af112724344494f618a3215dc2968f5f9d6e3a427aec5eb0eee3d143d9890b1eb7243448c4f5983f2154c3d94f578cee1f127aac7990bfa3ac6758890a9ea706740ec4f518e7a1e6241ac8cf10693d3e46688cf12053d361ef8f4b905a3d2648b887a9e8f06743b083729e8b1ddc3cc4f4383323a4a76ec5ef1db93d060f4820c849700fc1254f3f8bbe104429b4f3d870216240db46878d0e1a142b94f3b8f1a3ce63b087c69e6f1f3c3e54f3585aa1902799c9031e63233c4144f2d8cba3b0c34f48db9076241c430831890ab236c41d42658cea0992422c6a91e59099e02e8235108a099c30b861d04923ca47964845846a21144238905120e20e442a82490c323cb2797c0670ae53b3e2ad855d1d9d3cb605c82ce9e57176429c4265846a0a04132440f87ee125c2074f2990a620e2445c8c311153c9e42488389e4b10c423b4f23895a1722790c6790c813c7e21980289e3b0fdc293840c9e371a8c3604f19816a04ac06a4f178b1a15ca78ac6cb0c813af60288ebc9e2707bc0f680289e230ee41d04805920e20123f2c7e500153c3e11b867504c93c3642f83169e1704ac18a4f0984d60b12783c1ed07491f9e3f3800a9e0b23dc4744f039df20c72213c3fb095e109a780c3f70ca6149c207482b8b1a14e23fbc1b70fee20aa77fc5c3096d234e43588f710ad1eae351866f0d82188c472890511a51e8e3d185b30f553bf61fd842691db201446dc90710c11fd63fa88ec9093241442247eb8fd62122340c6230fea236a265c3fd00d6132c340843a8d5b1ab435785c89df70f6c18b4ef9908a241442f427b8c8200a413d864100521d8c0d383769def217c18c4ef5908e3bce483885490db058c19047ef8fde21b2401c85310053bc61fd80530cd6108a777c3fb00a619ac2124821846e09923f9c7f31041214e482885290d3211c25dc90710d1001e11d8007064912d625d85b109693bb624284b69dd723ac404c8c310113ba64038ee791ee2222772c23d00a619ac12f4ee391d220f647b883c9dc31aec06782de9dbf0bfc39048d58fd623543114edd8bb2162c3074edb922e20b276cc555106223fc45b4ed7819e172276ac7330cb61d4a769c7570ee23b461f188fd11fe21fa767c5ef0c12181c3e285c309993b3647a88969d9717bc2c885110c1d3b262f7851b0b1615ca763c28b04fe3312762c5ef09e212042674ea38be23a8a761c46108a615ca760c7910f1e190275fc6df042611e60f4802888e711e42ad84729d7b0fec2998667084d1ad635a86b30b913aee2ca81da9d7316540ee4eb7918e3ad648688ae9d6707a40684eb1921a231a757c47d09353ab610b89f89d5708945264ea9872a06240ed454d8aa615343d94ea78be210bc24084ef099d3a962f784f71d4710bc2694ea18bde140c2ed860c9d3f1e1c3d44e9d890212c274dc5f30ec21e343e682ff074d3a666648cd5051e336a74bc82d122e208a74ac5ed03ca1dfc0fd86e18f660e8e41a88cf123d077e35d85c883ab077c2af81d487430e8c2e383a08dbf067c0f382128d9b1b3436f86408d9f1b3c37086409d2707ac1064e918bce15dc2e685fc8bf3173c2f384e9018f160c2fc40c38186031c2e44e8f846a092a746c04901e1) (ReplayFast.packedGroup 6 0x17ac3da47b18bd61ec23dcc5eb0f7113262f484c8898717a426144c78bd2131a123c235048d22e646788b88fdb233c3f647e991ee1fa240ec8f710391ff647b87fc8fcf241c3f3481b920e206a41dc9071075230e48388e6913f23d444f455591fe1552428c8ff10a1230647f88fc911f2434447489b921a226a45bc917116d21ce48b887290f321e447948bf90f2238a455c8791155223643c888c9027230c40947ff91861ffa40fc8f1103d1f9648287e4917b2414477480d920a2032311c8d70c4522ee46c86228b5722fc2d548b9918216aa45bc8bb0b55223e45e85aa8aab22dc2aa47ed91721552216c88f0859002e3f6800a8fd31fa400550af8eae40763bf81e5203942b63388269846e09a20fcc5ed03f142ae2c185fb8bce17ea7cec58d0bbe3e72854c19904191ede2f587b68e9717843a54f578be63d5a7dcc5ef1f7142163ed90849fcb089c7f24fc98bde3f22780c03d1e01211611c8844883f0fec20f442587f6109239dc51f0e7505c6290817084bf08f412f46138bde184a308c5ef0c21183e2f7860e8c1b17bc306453d8a3614f229bc51b0a6d14ee28d853a89170ffc245442187f61082211c3fb0845133e2f884ce8c2b17bc30a443b87fa10ea16fc24105bd13462f884d0899b17c426644d38be2134a26ac5f109a91f362f987cc8f8b17cc3e247c98be61f22108c5f50421082e2fa820a841b17d4106420f8bea083a3e3c5f30f8d1f2e2f987ca912f164444b50138792404a3e9c3bf0fa53e963ad8fa49dc309047704ea18b223a8236fc5f50dbd429e0cb81d6a0d3139c83450a5808e029a851c1a507a2084e2fa8212a14307dc2d384c4818f160c2f381b71f6e031a84fc481096d1fde3fb88d09f5306447d44fdb9fb61dba819c041014d1d2e28d874b20653d5e3af8f56a13b1d2c3a286f48a6b1a4429a46c78d8e3f6284cc6790d3d3e162f8842f0ae53e062fa8f809ee301cc20084709e0b0f240d28372919b1a2c23748978bde176c281860e91131b0c7828888912722cc48848298bde3e12413c42b1d5e112c449889a904b179c7b888cd1192233c47f8903104a415a29ac51b00fa16241c190990aa6153c0db8827105223d44678897120611343b984010e7a14d2084c109021e00a282bc589070601f434890568bfb179c2fe509b8ef23d52812c1912049426628d858907061a4484b87710aa2240448188f5119e225c414844d036210040b98536a12f16241c1807d0d2206dc7998770a12b08640ec490b8af61d0c3b788fb121a242c3cc509391f61daa848c38903123ffa847c5ed032207e2846c4df205d3d260b981d887bb3d241ee508b8f0a1e0c32050898b6a171c3d4489591fe2252843cfb70361420e36990828f431f3c3c085e30f41410e2ee9042a10b17747e55057a0ae06da841c6c70c8142063b886e70d161c9283fc11302b940ee3c0903a8f431b643d087470e9a1bd27f9c5eb0efe3fca7f7c5ef0bba3fba83ec77111f2245648b85eb122a1eca83dc7db20bd3e3e2f98f8e90d723dc4354f599eb241e62a285430dc141de2908572a0eb08540cc85f50226057410580870126079c23c5073833217d42da811304153f2e2f7821d1f9541c63c087cf1e71205e03d8816a0df1e042f987611f1d41b62f987010f8a15b408b8fc4a0d716043bf83b51eb141962fa9064a0d31a4403d840308a114e62c785389e7317d41ea8f38a0cf034c24e506587ae0832831c8a11121418607480288a571464295505f8bea17742c982190c2141762f786110c1a416e28a8228a0b301ec66e4ff18bda3fc282bc5530ee141561bf83e2902f410409f889511fe205a817c42b089d20b61d9875706fe17b40c88589205e20b23f8c00b11861fc281bc3cb206d3ef62f68fbca0070ca41e381b903da07bc80145398e9e14e2829c6590c8141460c881b4a09f144c0ae504d80ee06da152c2a105360a9465f4ff58be63fd2825c3c70371412628c81730a5940ee1d6903aa08f067475c5045833a15ca7d6c42f1f593e262b781d69167233c45948858bde3f2a40cc8851031228648b88a083731e1c7c441b1837215140d850438fb63f5a7a1c5ef04323d0a81dc5f320753e7628d8f9c9e7f146c79f50418d22161403d842b09c2113a81fc04d01dd40f644183e4a0771f3c79c50398bc61b643d0503786523d1a81ac28319a940ce20b85349057146c2f0874f10553a4e1e481a503d617d47498fbf042514e628d85e10a713a666fc82a51d3140c646688cf11020f92817c91710f623e441183e30ee20a8c0db502d89f23a8a814c1eb205140ae0f5878720530f347c450278db2178c3d450258ef21d5c80e4f4d8bda3d327a3c3891e8d408e28d8538a0433d143b7837186e2242a7a5c3af03220f7c7a58f6690fb3da443e4f3b8bde0f2c3ea8f3aa03f0f2c0f58e9b202540761da86e0a0370e143f083ec8dc317ac37050199fc61dba7b7c5eb1edd405e80a83510e921d4432050158316060c01450138bea06940f58212a0230e14806500f8bc21ea2806c7dd07d93fae3b085f307963faa803c7610be61e041e99006a017171425c50098be60f2c3e78f3aa00f1f3c3e3500586aa0d5c1a95003833a0e241b783730aba3f8413a81db030a00a27e6c5e70ba21ddc7e6482d905a24540fc85a90f650dc648688fa86df0dbc2b88370a003)) (q (ReplayFast.packedGroup 6 0xedc1948ff8a3d70e1450c51e9922a23128f3cf87237d47961c180770361478e2f186d90961471e1db91c6a3c31d0c3b751df8e861e628eec50d02b1476e00780a8a3b30edc1c283eca3af012c07751d5819600a28e9c6590f45473e09184d4a09b0ef41c290130afb0ca41b782f7074103e653980f9043e29244f98a7b239e410c53a87d315021d5c2be904d14e115f62be8519032217b43bf913903ca0ed44178831106a155448f842908561ee453c86e709fa133423d8481111e174c53b51d189fa1c1439251cf949229fc82687e114e2241454083bf239b1d848e2504d870a1f848d450118b62183207cca7301f229ec3ee87d31502413452483bd2021413653e8e91118a3b6c8e74a19877640324a5c3832099251e27984d082ef011c77e417587fe172207cca1914e627cc53d8a7d128e252c53f85190b9a179c8e68a810eee3a4446288c7119223447be8eb51ed2230440c874321ce1d5c29687970ede1dac3d8817702ea06ac35f8383035e1a2c37388b5087e29d439084d709f214142898a7914ee26ec24b80f8a39f0e144f99139235229c28e6ca7f14f61f5c1df87610f8e1dd48e5c7431ea947263348752a38f0e2c1f651c58e061f2a8e1cf4f1d21470603d813ea37f17342fd51bd8e0213328ddcf871d2146e61e187070f9546de2b88212a36b09d401451b39f4e1f127bdc55f0aba0edc7bd51b18eae1dba8d7c26b057d46b613682bca3571984355c6ab0c8146a61db83eca34f3cc40db51a58e0e1f328a0c0fd2282131a8d1c2db074d468607e813ca33f03f40fb519d9ed217543cc519b9dce102a89cc1e5227146661dd83ec963b0a547104a199432285c2c18b1c943315f42bb8a18a32f223442151958cc6108a8c9c5091db9464621d8572a31f03f487950e18ba63abc8708528a31b14a47f1cfe30ed5462e3bc88b6a313164c8c3c5db0a12183a8c2c39503b9460e0f4811904151fb63f68902a303149c228517f814a235a8bdc0a50a1e1a742c9917b08e63af48a7517d8cce107a8bdc69d0a1e11da8bcc3291f7545de2c0917592063e642fe517381fa34aa8b8c78d0f9945be2b68476a2db10bc26650b98bbe3e8429b873d080242e2363c6d30d8d45ae23e88b6a2d31b642868726a2cf013421051658ae207628b1c5c5096d45863338424a2bf03f40fd515d885641aa86fc5cd0aee139420190dea1c7438c296515b884a198c25b51598426455e08c811f00514556279848121d11e863e787a09d3b13cc74e500180f61a44800511b8dce446a8a9c70511dd454604f81d4a29f156c2b781daa29b19ac77e514b869a3b541aa51498ae207728a3c8a7119545160cc81dca287038c01451418b4e07da89fc063057d44f62b684d49ecb100c2e98f650a5544ee07e88f2a2730ed48475137809a108a89ac48122671c14266513189863f543d8512f9d8e0b1a896c571041944a60d29128a2572254225512987a20832893c40102e614da87fc5870e7a14f4200845121fe112a892c551036d448e2e184b88283011c05440fb8ec20f543e640f9827a050407d80f9062e1fc4432512180be02a288fc0fd1d3544764538832a0931cf4824511b8eee1ec288cc5530edd445e1c390baa22b011c02084b48f431e043d087c4a227170c25b84b1009a109281fc4b1018240fa888c75d065a1cea2d2c5a50f61443e2d487b2a0df1f448374eab8b163aaa886c641090e1bdc26648c39186237a885c7770eae1ec2884c1eb0425441e02180a8a20b10a445a5103808212ca86ac1a121a9440641888a51d3543fe2a88767036d43f63bf90fb8eae1eca87cc42f099d43de20190e6a1eb1d5c7e650f388561312878c047084143be051869d02be0574239804d018203d2754c1a71d5143b608b84d0a1d7045c0ae50e98e0a1342873c5cd0e863a4475bceb70a5143967bf85fca1c73ad446385fca1c3227c45850df8a563ad446385fa917322e448f50dd833e00a286dc75721b31ddc3d950d78b8a135286ac32b02e1434e3338422a1a33f8c29450cf89021332866c47d0989432e2d384c4a193192c74750c7833e05c27b1cf63089543161e890bca18714f47788354a1831d843e350bf8cba108a85ec26b062142ee1358376a17342e43b550b7836e3ed485b50b98a9e112285bc8c90c0142d676d90b3918a1802858c5890c0142863c087c4a13b42743e2506b88fa130a834c341055a0dd2812c32906dd3f1602884229f83034c24d4f619ec203627d9c11320253eb6135836e9f23197420f4f618fd2201a7a0c42f08dd3c6e0568ec78086011c29b4ebf834e01942b94eab8bb21832754c1a100513a6e2f490a0902f138440b4e95834a3d0248bc5e71f6524362f38f90920f17d475f490583ca409247fc1e520d523f62bc906891ef17347b048f5878e3a6a479c3b51d2923c627c8fac91df17c47e248e78bce3f02125c657049502c62fa80b091c7191478d440f8c9e103a46cc2891d8d21b611d886c91af163c75448cf84323aaa0fdc5ed03f5098e11b82628c03179c300432584760c92191c23b06450c9e11d8326864308ec19042cf84720b3a165c23905950b3611c82cc88170fdc205440d87ee1032124c2350491093611a824c898b17a4262452d8a3214b2294c5190a5117fe2f385fe8f6717ac3d941ff8bda07fa0fbc5ed03ed07f62f681fc8f6b) (q (ReplayFast.packedGroup 6 0x186432586550ca22e4417282cf185a2f0c61984af0a66483a5c8cb911919321e02e8b0e83c7018c01441658e5a05940f186e095972b8c5658bd187662bc25c8cb9117a2324c6438533251946be5878c18a16b017413450ad90723c364248262962b0e240ee4b0f8cea09a2586c0b9253d2c2e060812495db0e1c8d74ae9911a300a573c05d2159223644682e1173d2b4e1c2837695a319d494c488d911a2e7a567c5f10bde2c3426e8b08942b076c116488d98762f9c12785f1111a28545698acf15a21d5c47992bd13ae054c075814515ce2ee426d8ae895a317c42f98b0f13be054c075814515da2c2a567c5f10bea2b444e7815301d605145678aed89b62ee2569c88d049e17cc2f78b150eae17d42f78ad30be62c542dd85b911e62bb250ac88d1856093c78690b5142a311e3ab88f2942b07942f885f30bde15ac2ac8b15161e138c95d88c511a23b6c40c81fb03ee04f41d78399032201cc57f8c47142a0e1495fc34103b54aee2f985ef162a47a62c08600a16b093c2dd85b90be642d495d8af0a16b093c2dd85b90bde42d4576d2bb15d942d6173824f04b608f42dd85b90b6e15a42b590b5075a0ecc1d38ae312fe0e141b98377065a09dc32086f90d7942d62f885bb0b7242d42a981fd1db623148f492bb15d147a62a184e30c0142d62f892bd15d2138c85a8aef0ba21ddc8f485fea16b17c457484e30b7216b43d4874f15d616042e690b50b52482295ec5bb0b724aee19483a89e1b17d41278a46911b30ac5f3824f0bea22340a78f0d148e17c407e8a66a57317bc2fa822e9eb3173c7ac4f0d85ce17bc2fa92b9045d22365f38c2b111a0f6405c82e7257204bc5c886a7059e214c78652b987b202e494e86a718e122362f785f5045e0b9c127825b04b217bc2fa85ad0ab2049c0a980eb045a4ae41a383451f3e3bf46388b8718d231e46328bcb00b2124444652b98ace15ac2ac81db0312483c2388c71170e31a4632844309222c0295bc7fd10c54ad602f8124a53b4a7418a52b3806e091a957d2af18aa30dc14b8bfea563164c30852afa55e310414d8bfaa55f0a4c1508c0aa55b0a5c14e8cd4a5570d3c299834c81af00e42058ee901ad4aa60188e8ea547194495192a79dc61b0a952c0b7253d4a8e01b8e8ea543117c778529f8d520c6494ecef3059d4a6e02e929a91db0c6447680d8a53719c494cc3191df209a294bc6170c3a1b0a446c02f08863c04040888d10014a5605b82ce9f73164c1118fb8a16b03f427190b503f526a621584df0989269e4d489a700514a4e0919012a52308841f5528f8082050c93046fd8dfa10d42664eb3883612c208dc11b1d654a36232865d008e10928d0c4dd23414a2e2bf84df0bf503260b480c9005120c62bf8830a51315fc30047ab8c8a1eaa943c5010e413e1e2a085510bf63e1c0fc5285923a247c4538f99098615042fd52838b1e024c0c381d6a503011c32e8465084549be170804b01e933262f085e31df932fe33186670f4532f665f829705160a8c65e4cbf997e0a741428cc8997f49bc65f527f802203c2006c00d0032063293ec2850516375a93dc1c3014d49e6022866504bd385e1cc8e16a4ef20644685275842e08328f3c57723cd49ce278860c9f9308947e44f4f9e9e1dc2938c08d005149be1488dc8a4db17642c58610a4d716042fe52698b3217ea8fac69d23e9499e2e785faa4cb01349305263825e34b2930c0c101e1497e17b82c0a4bb0314078525b809e014c29b51b389e646ca84ec7a7213a1e92418c5d10bf5167e41988a7106217b407e842b0aaa167c26241b58b1206d292cc6df0346084c48385c5086e133a0d1c56f0346133c92bc4890051495626984d10ade17141094f3f8b1a3cfa357c6af0915494e024804d0a6d042691c8108a13b1e04363909c8213042423cd2390422083c0d18478a4a33f643e5524f82160444014524d812a022401451b38e02120439284cd0d2e1a6c2b691b2a497160c2fe524981460572923c693248b22fc4214fab84363eaa8dfc42b089222548df52438efe4822920c5c3096148fe0f5820ea37f23248df523d8c963a3c7938268a4771f747bc523983ce067c10650e38b9a438a8cbd1970815431e0f390c6a46f0b4417752358dca1e9a919c693010223863ff88e0a4630104078522f89b611f4263522d8db61e9a915c2d1074148a62e187c8887f10fc29450dd83464372911c5db2445489e2bd858514650f163ec83c49f570f040898210878b0f14308855d0abe3eaa1e2c5b50b660f1489683c50f8d40663a19018a3f3176c8fc52258b22144430a52238a16184a910c5910a1e185290fc4030e863a1a90ec4031b65406680c8528a4370f0c3e5521985be0bfc3c587cca42f20f440352158abe1842909c6db05e5484636d82ea9f2f06447cb908ea41f014477e520d8b3617f2233cf7f0bf5115e23384570ae5482e33d86790ae5474e32d91d2a41347a42fd452b880614aa449c8931e893f6e3bb8fdb0f65481e3b78f4f9e9e17ea902c58911823ed43b885530369480e07e91f6a1c3100c870520189fa184a8ffc3b923fb0b441d351fb85a20ba28fcc5090c253bce7798860a3ef341465181351a4d47d621784f908ed411e052838f208d47ce1a082bc82ef05dc23751f18e9a1e8a889d0430bba142436c91131ef147be36c8e9ca3db) (ReplayFast.packedGroup 6 0x17bc2fa8bc1081a0e245b74bc1875a2f045f18bd298170b4c8da4be38ad215ac5f18c0b068e0cfc3a6874706f208fc13b86410d9e0b541754c0b8b7216b45fcc6db0f512f8e2dc85690ad616b41bb8373047e09dc19686cf0f520d0c3a68f3505d52f4e2f985ef0fc631f25e3c5bb0b6e17bc2b585f50ab208b41178b9103b6061401482d3021603840684b918b7616dc0a78b9097872a7c1da8a82978317cc2fa898f13460ed44bc49e593aa0ebc4f24bbb907a21ac126861b8c360c925dccf2904992ea65d28c3717f60a046084ba5974a2fe41498c14974b0a1c13f8bfe934f149c24b89a697371a9c1674b8d978e0a1c5e04b7782fe43525b8cbd7050e2f8a569c5690ad62b4a5b2cc5b050e30924bfcb6512fe2e325b2c2a3053e31525aecb5d18222dec1418bfa96bb2d7413f828916e52d765bb829517f12b4635186c292ff0a841518b828c8717bc2fa822c862b0c543218bf9052e3082321c28b04fe302a18acbfb18820a1460840b395a202cc06983150c860ba4127825b04b208f417785b90b7647fc1ec8c3b18c230ac1c280b707da25fc09c871918d125fe2dd85b7253a2d74350897f16c92b4618a8c7d07ce2f9a4bfc10b01a1190e321831507b202cc63082fb05ea0bf44bf83e717ba2eac5eb8bf10256263602e8ad092ff310c64b8bbb184e321c77c8f0a92eb16b42ac834106863e7a321c2d305aa16e42dd831523fe02cc069864312ea2dc41794975862a0eb4321838505aa09042b4856b0bea25fc4ba8b9a92ff25fc18a83ad0c860e1416a82410ad217cc2b583b5131a2e6a4bfc315075a16e42dd91ff0c860e1416a82410ad215ac4bf8b9b86e60ddc19682770dae19025b8c241062a096412d838516cb0eb42b4856b0bea2dc45cd897516c92e6e1d685690be615ac1da898d16c92dc61d685690ad625fc5b2c37306560cb413d4b5d8be617d44e789df076a275a321c3ad05a60c54127839107d6190c2f885f505ee0af40a492b48c8702cc18a8391049e034c179826b057e1c241884315862a2d74321838708192d762dd85b90c860eb48fe8b648c872dc405980d305d2318417e82fb18ea300c5da8b5d25663c9c643440d881a30ea18aca6116e202cc06985ef0bea0ba416983152572190c116809f0ce709ac15e46438bde17d41ca822c862b17c42fa8bd317ba4acc41d8861062a049c09a8643256a19ca5cbc5d111fd2e2e90b80d496e32dc495e82d116e3093c5b28c61049e2dc45c58b970bde17cc2ac8a6b14de23fc2e885cf0b9a29b45328a690e9e3e825cbc5bb21aa093c11e80b301a616dc2f7856b0bea15644ba8be7045a08bc1c481db172305247f082d301a12e2e2fa80b301a609641278b71047a16ec2db85690bde15ac1a2834106ea2ba417a827704ea03441778b8b12ea2e425c5c5690b720d041a5873b049e096411e85f30bde17d45c5898d172300a40bf8b6e971717bc53588ff128a17443678a6c96f3173447f4b71849e297a5b2c5f30bea2b2c2f985f516ca2b341da8afe96cb17cc2fa83af07622b52574c5690ad60c041ba4acf8fd62082446c05b161d19ce2f785f5024e08bc5b846438bde17d4093812b045e2eaa18bc83910a61a9c94a40bd81720b3a059c88d15d230ec05980bd0062091c41d8861062e0c640978bb505fe31d218bc2eb18ea0c6409d870d18d102f60598c3b15d2223405e82eb05d20c5c63a40bf8be217d405f4317862e1c246364317970e17c42fa870d062e02fe06080be862f192c124883b10c219cc18c40bd81662ba405e82e517521c245d2864b049220e4424831705f22e6a18bc67104d2017417f8b96817b02cc61d8ae9062e20ec43080bc862f09243288c70817b2f0c18b80bd18ea0bf463040bd87b217bc2fa840d0c862e1a059cc3b15d217c42fa8b9f172202cc06280bd17862b3c092805f170d2b3e5748c3b173e2e4405982e5017a2f0c18b83d90bde17d45678b8716ba1034321c64317cd2d7660c82f518c12b3e6388bb50ca2321c79382488ce72ed40998c688c870734118440d87b6312a05ec0c517222f0c0188247107221242f885f5063204bc5da812505ee015c8d740b395d230ec5cf8b91111a0bac32188391082212442988bd11162de405980bd0be217d42068319024e04bc09d8bb90182049402b8069161e307a2f2c6a9059d10365e185e4817b01cc2b3855908e21c5c23a40b398ca00fc32b86bf172202f4206840b081a17c42f78319024e179405984e109d61b745b245e58be217bc2548516816717c42fa80b2881b17c42f785f5091a0c640938517081a02ce6178b8b0d5221141678bb901664ad2206c5f10bde13a426e84e716b902fe0a192b4817b319421e840d081614642e9848d18561aa442282cd059e02fc05e85e50ace156418c867309ae2b3c2374673893a226445088b70efe1bc4376867309892b3e274869d159d2de6321804d095e198c211843d185a2de2321c2470c8609225bcc663009a12bc2118b790d5220e442982cf016603c45e1c12706312de66188bc316f130b6325866f248e09225e7c66f0d252f0e22e8c2f02760c625cac12701e12de65bc846518612dbe1168be68c87195432586570c8600ac018803b18ca12bc2118b6f1d7a32449408b9496df2dbc2328bce972308d4431885f107a214c12582470492000c018803b0c86)))) (q (q (ReplayFast.packedGroup 6 0x223a042c96512ce00a2041c0830002021258ac19d16291db63b685430ee5439e382916ca1a343443b950bb83ca462a832c19d013e4612822c3d30ec206741c790baa0430e548a84fc9879a48fa7b2c3b11ec9083e10782110b6a48527aec75707663d727c9c4fb21f13dee3828ea29ecb1d5c2e987431eb93d062eb840320313c5e0d28f0b87a2084264bc55b0c1d324e2899248992313fc307855b0abe133c2e2820a8a57174c2954c2d852e30b2646c28b25353206065921898ff1f6c889494b8b12252a63ec57f21ed31e62bc8f6498eb0e445cc4279847e09e2636c04324f531a614d92ac885b15dc87343f987f210b25bdc66716f531962ed927298c3066493a411b8912046a62dc0c524dd31562c4922698a30e147bd48f1834a4192125c5f311e108d611a824a881f00e42074b878b162e1a627c5931f910f1610f83c48e9716343a54c4b8efe0ec487d4bff8f0e3f3a43bc39b10ee21d441a891917fd310e7c981fa9883134c268843724ad2e36194825704aa2e3261dc22524d91f263af875b1f4e1bd43e44c378a363c5a619c4df0856130a618cedb0bda1de47b381e50a9222da617c757204130ae0ce917e984f019422a843a984b0d541a687330ea5308623e89a8983f39641ed8e44983b15741ba4c1992323da43cb4c158b1617647cd4c1187f6301e2c781890a6d300e3c985c897831d5c9214ba98a262f0246cccbd175223646e88295199d2ffe0f28bfb876a2fc63d98be98aa607e25f1c077018d03d600a802301de03d45eec50d178d2f662f9851d07fa2f5e3b09044979b0ed48af4bcb89e62f1e1fd83ff23c52f061fd83fd014216542384bb58a020ffc1fe91bc97571b6c3d14ba9997a336c6ed82831bf12e968f381f8973f06941bb4b99849e0b1a5c8c38103692e361b7827104e63c4c76083a49717043424484ce971313e47a04b878bb214da5c1c26b078e0dda5bdc53308492dce33b86b30c812dc63458aec96df166c2d48fbc884f137c549440d809a198c21340b3816610345394b19811246b257ec6ff0df21902574c26b06e92b5e57c874315f9268e1218241075116ee35e8640881b16ec20685690ad645e24bcc05d253116b603180a68acf090416f8637005110362dd83d917ce4ae45f38c7d0ace16b4135840d028a053c186870f0589159e56b856b0ad216b413583750656090c20680b30ace031417d82df17ce18dc4d1814f00e20af402580288b5b02cc52e8be707b210340598c7d0b5a2ba44bc814f257116b6957804b04be199433485ac95af02cc56b8c6095d3197c56dc04b04bd2b3e0a7822e8b6f40c4748455987660ebc513440d8b7616dc206855917562e645f48acf06022dc2567c2fb060e0c045ec8bf117ae1aa433a929512ef2b3c42b4559881a16ec2db83d9176a25dc2ac8c6115b60d045744adb92ee02cc4bc8a5d06020af2206c5bb08192b5e2f985f515ae2b6c1d78b1895af0ecc1d88ad696cb1aa41664a15870e2972321c0370c8516de2dd85b718f9269e3fe885693470f6495c498f83ca423a4bfc65f16dd16de5f3898f01ee0f642db89a30cca4ae405985ef0bea269c022897f04bd269e95c871902b115662f7856b0bea156450a49a397ce312c07b83d9257202cc2f785f5180630ec1498a5d045a027c4d145b787b2269c2db8b6496df0ae45694b658ad215ac2d6834306e916de95c80b30bde15ac2fa855916ca0c0c39081550b6e16b25b2c71b0cbe0ab40ac8ad3808a097a4d3c3d9257202cc4d189a7257202cc2f785f506ce2ea44bf8a5c934f0f6495c80b3134617bc2fa834d038608b24d1c15912f21c6c1638a5c931f1034630497f813e08b2420c0810ffe21022dbc34b142916b62dc85ad0f5216da2ddc0b30be617d41c3838914ba27cc524882d150116de2f985ef0fc502fe1698028816716ec1c285bb016609f42db85690ad616b405f92af175208fc4bc806307760dcc1f683eb06561c5417582f305a601040a7802901560fec23584b101e125e64bc897f17f60a645bd497f853e0a4c5b94979986e2ffc14a8b8292eb11ac05540bf84b609642dd80b30ad215ac1dd8ad306e60fb413a832d065625d41a08343187625e44bf82ef18960a8414f8c6d170e1c3c05f830e92ff16ec12c825b07762b4c13a85690ad60dcc196832b12ea0d041a183ed12f230ec13b83eb047a02cc78a83fb04fa159c2ac87190e2a1c2c4bf846f061e05240554979847a0b5416982e105c609ec1fd85ad0b6e12e45e58b9f18f231c44d38c648b7716ec5f34643971609322ddc5bb0712190a2ddc643016616ec1bf8c4a92ef052495c45bb8ace15ac2fa8559131e25dc4bc85bb03b64ae40bf8bc704ea044403845bb8bea25e44bb85bb038643545c8498f81662dbc5e08bdd187602cc2b4856b131e090c1958b65189e0ddc149829f04ea301c5c4897506860d045e3928d133632045e6852718fd263e2b4856b0ab20dd411f8275131e076c0bf8959178d263e2b5856906ea09d411f85bb0be617bc2d68559038643545e3898f1346267c47f83fb0b9a14dc4cd4b65816615ac2ac824306ce0cac5d2897506860d045b281db171a4a345f18c51050e30725f1c52713362e425eecc3b18960a846364b9197224ae25b8cb7117b909e6319827900512f4e031805f06192f0616892bc96df16ec2dc83ad23fa) (ReplayFast.packedGroup 6 0x104423953b78baa3e2a64bc5db09e2325c86753b5831e3d229d9c5811eb64ea29d8c5930c1d4ebe20d8c14a75b1904364848305b61af29d5c59d0bf94ea62e885fca40f17442c09206a6ff4dfc7fa53a78e0647129d2c8c10ed944663ea91f89e9b151488c487f90fe3d329d1c70723894e8639f939f864a234c167539d9fe62a3a9cdc5130e4d4d766bd8cbb052a356a176c2d105d921fe43f854526b94e662658572a72f0f1c6d553958a2a1f5430a53938eae0ecc3bb8f6ea7230f649c3538f86fe0c4c1f1538d89b643329c3cfeb0fc54bfe3b083cb25fd4c9e9939386a717100c9c34ed187663b429c4c395261d4e1e2bd85d30a511aee35d85c8a2571d5c62588f32256407269bcd1b19ba04a469b5385878e42f29c1c0a523e94e062eb8f5c9da31d5c93985451da14d6607e847d26b103ce17080f2a6ff1f8c389937d8ec20f2c8b8537b8be606743b08389186e115475d53798cc6107a9bbc7431cad4dd60ce838f03b53e267c484cca6e7175c7c553718e9a1d1c320536f8b0a174c20185290ece1122895c91b0aa204bc895536d923a229c8c7513b8eae44ea9b5c7db09fa3aaa8c6c57b23194da613582c0a0cf0bac17486bf20cd4d660fe911d26b14d9e3b0934787a64d1a768ced10edd4cbe1d6932ea58b03f423e83b326c6247448f88a7106a4d642a881fc90fb0ebc7c5887d07bd1aee3c692c5074e122e35d848aa6cb137475753638766436a9b0c0fd08fa175c2f681e5075e1de40fd929b105e4d7e2a4888ea6bb230488c535b85920e7260cc74318314d6626e84c4a31f139c23e918e9e57162c79553578b2210bc27b8470a6ab096c1754f1f87fa3c7a7b8c7db24591fb628c85891ee21dbc21487eca6a70e1c1359218a6a3162c929930aa69f1f6c5d5534d8eae49ea0bbc4f7085e16440bb8f6a9ee316243b788fb12063ad479885291ee206da9a5c2d50d792cd62018b34a38b1d841e987cc9e671d841e991c48ee71dcc7998f3ca6230e042c4875707664c429a4c26b070e0af29a3c7d523894d1638287209d9f1f5438084fd24023b3c306534384d647f294dc5ed25354d06966928126614a6e23e80fd09ba4a6c0fb8547111e20ba99fc7d51fad4cf639e8c14a6771a7439053398ec20f4c3e553378a2a3b72005c00b103f207c0bc5335870e093c58c533388fa43da998c26b23c54cbe194922aa65b0d543308c24a6571c0c3e652579db63df492b53298f021f3c9164f0d8106016c78687f8a64f229c4585325a64a2c941d98b3aa64b0ebc1da8b58a5cf1c04973532396aa0ebc599532187023d2a601c63b0c6e0ffc601531f89aa1c4c267531d833a0dda98dc5ed03ca1de496149b5941e01ec4da531987160fd28a6c05322994c5e03c8cbaa62b32fc20f53138eae1dfc1da907c873f0c7c164839ea6231dbc47c8edb1efa443c84750eb89f643aa987c24f06a9189e31386290f251b3e3b1875d0d9d4c361a58ef118294c2e2c58f2b21a62e1a984c45f1d8e108a983c23d04820ba2861c74f21854c162ae855f06e94c0e12782f2a17f117485f53018af63fda97fc70722e1498e65d92631af54b662af855d06ea454496c52fd8e621e4a136c26d05814bee07e84c4a5f3017c0534c198eee306297bc6270c6a1d4a97ac04d1df94bce0c8919e9833306486d4ee18be63b8406285c90f160b7a85dc5ed21754bc68a88fe0a5df10cc23b52ed80e60572975c4db24cd03ce06280f2a5d3045c0ad52e78a021342972c7810f4d2dc65b8876aa5c71d5c94e52e18a0243b638290eca5bf17c42178c36a5bb139c215929aa5b70b441854e578d22174c2018e56a5b309c401452d78e0a134a96ac12100514b4e15f804522413ac67588f8a9ef713e47bd47c98f92471289fc25905e531d663a824f227e02a2968c3b521f90fbe1dd83ea877f0efc1f74c0b8622302c18752cf8d3a4b361278aeca39b0efc3eb91cca1cf13e487352cb87860fb2964c06301554b0e7b48eb50bae15ec3a18529258643da75bc4e508063adc2fd52c787420d5c18552c58be61e3476b83a6a187430c7cf52c3891e1e5a861c58d21854b0611e834ca57b027412a82bca57716240db877100e61a2c16252b984ea01c213dc2db05b209ea959c5cf24954abe1da92429f6f41447db924aa55b15742af8b82a53f3b1c0eb437186e21db294ec19120393dae2c884f71ed53b4e1d992730a8a3b4a94dc47d01fa07dc88e84c4a47f48fc6b65217a42e36127b6c3b31eda49be76d8f7d24dd4a6679e812f03f949ee1d98f4d0b523dba7f8c1e5075e3fc293ad2471b3d3db61c08f6ca4e71d5c1d983e31fe221ec2d48914a4df0ecc92bd0fb0b52423a1eec3b107ba312a923ce7b0c1639aa91fce1d0c16388274bc3af0322263c74b8f3ca44f3b6c7be81fb0b5243ea90cc3c72049485e722860b1c9948561b88796a41f1a5c34d8fa6a3fb1c0c1e98310a3cf09ac75482d30611478e1c3824f057946f672d8e15073238f28dac3fd0a3a15ca8d7d0d109b62a8a889c0e101ce00a2853c58f0302429a868c4d909ca2ae272bc57b21a139460888275222534767288e57092e34728c5c32f22fd4616313862f0d3d45fe0cb8170a2cb15748b25179833601c28afc50121d54546121823f06e930760ce8c1d03b93e262ad8f88a22710cc03850f98a1e183a87bc5190ba6)) (q (ReplayFast.packedGroup 6 0x27da577c91b148323043b54a3b871206740ea916525e128de286815e915f436c45793c0944b1d0c84d4a1b8a0e10442594a1380d63cba4f1c7492221265e2e88fbc925f100426b8eae90ff17447db43e1870e4f12191c05f005105f62bd91e0805f16147a0400b864605f4005802f2122411c43f859320ca46249a983b313962a3c625892111060f843ab8a8f215e23cc2a28133155224c4895464787663fb4625402f801600bc32383d902fa1eb419183871b2a1f8c00590910b262c4c8239187084236247f99353125d24c65608aa908062aca497cb2d166a2cc2323c32326a605f41918387001609ac3238ff31449191e3ab819124de23e441192ba8c47483487d43e383da462a191c00b132a0c8c0be83b30eae002c1f183dd24e63b44769887b110215140c881930c8e3df49138f9921f61edc2cd877d0ef617f431183891ad9188e33786e701ee29045098a25125e24c434883290c4628dc3f7850f1d4a0c846c084bf14750c8e0058323132b0dfc536432382fa3fcc0be8323071221fc1d98d8700162bbc0be83890b2628e40bf83b31b0e2c540058313078e265c4ca8b1713c63f8428a810b01c2056a191c17d1fe605f40058323105a29b2191ca13144a0c8c194922b143521fe0be87ad07b221fa191c82d277d0596190816506452bbe1e38aee9673456c259417d80162b243b0934702f92c4e04c818503a928fe2858edc82fb002c0be8b6b147e0dfc1c08b13208a290251fc00b02fa2dac7f58b39075e07947a583df148221ec4398b3c82fb002c51f817d15912cf61e993a71e8e1dd418f839a82fb002c0be837f208a29b20bec389001605f481b8a8e947f002c51f8a459fd62b2251fc00b147e29149908b3c947f28fc0058b83075e280c56091bb131d2e0e0058a8e947f002c51f817314062a3c1c083af1f5128fe005802f001628fc1c38a8f02fb0ebc0be4a3f80162a3c1d78a0314da263c74b8edb00fa231455492b31e7e2aca49ac5c7274d00be1c08a0280170f64005802f0f5a21fe3f18da290fb021c889815a8fe717543acc7431f1505ee43f83de805f05ec0058ac7005e05ec005875906fe41145354759805e0e2481b909102f6002c3ac85d50e8621f4546475987b24c8c0bec3d31b0d05ee017800b07b242445c1817d206e0ca43f18d830b024ea44638eb50ba206a40bd9301158505ee436816310de1fcc0bd8179007a10b20becb83005e2a443ac837f170605f23accb83212216049d488c91182231c75a85d115161d0c980876d02e628e42ca8a850d2205f68228a5e805f28fc1c08f4b005e05f454883810b124ea44648fb520a205cc9d385c721aa06447a5858907024ea44648fb5036e01cc2e8895112aa29c45e68a5f104a252c54289bd0a2605740af8111222505f601783811e96002c546402f87023d2c2c4819106523d4c9d488c911823ed482881b7005e24d46ca8d8302c621b443788710fe622fc0be8743085a371c3b6876f0c920d1c22287591ab60a743494f5380164e447fa8ac69b5b07dc0db80f725d9364e4118f3c88371d4420d853c98ab1d2439d4a3f801628fc50089f5170716049d488c71ed223144398edb0ba207945c14bcda74e483c9664a3f9b4624d69c8800b8016164c49a936312323ad48c38bcd0baa28fc9804bcd8b261d5c9b189191ed221d43bb83b321222abc2eb8bcd0c1e315454581e5203a23cc43b839d1f161e6c0c980b90d4e4e8262ac329078e3fe25e6c51509fa271c9628ab6926b002c2c98935179a3154291859314722a440c287d5244247e45428421243a2a1a62ac7430baa3e2c43e890912220dec76d88b31ece4ed49804bcd926a002c848838915162b0c1d7904507a629a41bf8d8697070ebc3bc8f8b18623d9c1ce81fb07361e6c39f86a5032602e49cf49358016164c49a91870baa164c81b8b15071228e455a8173260222b44508b83179a411c0508a6f139a0dfc1898d6c979b28e40c28ab50a46364c555842106fe100c5378dad20ca139c4e64b838a2a13f428789cd157a463c5554a3f82e628e61c48f52926b002c49a9037158524d6848800a926707945e6400b801624cc1c093929267002c4998935232627fa49ac00b126624d44ff8edd09fa27ec4d892c513f924d60058933266e27fa499c5d508131d0c7ae40bb93e6093c4f8400ba792225c28491f91dba1f545c1800b07023d2c548400b98aa24d44998a3f1472289c2ea874303ca0ebc7c5890912223b6c61888b31ece07ec05d93010a52064c0ca840900152e0e9e485db0a12183c2af855d112e3b7462a91f90faa4f3c0c88ac30e862aac3b98a6f070e2e0a3b9c38100fa1a443b953cfa79247e43ea8a04a797069c1bc53c9a79228141c08f4b15220ca4540917d878e48aa6c9cac30e862aac2018e5714de0e1c6c9917d1b114f269e489fb07023d2c79d8a868fdb16443f653c9a7920e047a587d5244249b49e58d94a79b2a9426c8ab6a7973fd41c38a8515164ddc52f532788064c9c8ae5253a4a603c202ac4191d8e494c92d8054a7931f54910926d13f227fc20187431b6645f46e34ecf9d9e1c0427e85b10b6613342b687c4a2bb13648ae53c78dea47129e2c26b0ec20f4c1bb53ab8b020ecc3ab819124de2dbc46293ab0dc14f0e2c093a8a783175498053bf878e28929dec0eb09694eee3f58b0ea773) (q (ReplayFast.packedGroup 6 0x139435186c511ca22f43788b4d87662cfe57283de965f27c42c28691165e28744f94b2f940a4c4c4fa477383da03d403a877314d64eac5374773905a01f474b8a91158e16140c8807d036e3ed446487730e7a20b441292b30b962ad436c8e9e8d9b444436687a8960b0dfc1c089f087c701f474b40f58ab203d20dcc17f07c503d60dc8b3101e92b962c08b04930f1d542b9498585a20c220dcc075037203d45728093010e027c1c48d8506fe26144c38f1320952c1643d88810c473df47cc862295cb03d40ce81b9162a0e24194855d1f7506e607a8b3101ea01d429c9007167e0dec1bf8ae5165e2c1404f81a9024e09ac0dc4ae595ca027c5a5d02104d647cc60e4b3f80ea03d48038539150a2cbc7f98b62965f2aac5bc8aa4963f24341ef4a35875e0ecc59748858bba1f6c4424a118766284207ac55901e92876194917c8ab301d40f7c7db1b4503d607a81ef00ea40242ac8a11878e365a4ccc289111915661d683b3065248ac58f41ef81ea266403a81ef1446401c52187571fe623cc1bf80f7192628420f7c191070207b4990934d167507b68038074837332c47868d5c81eb156451a899900ea2d2c4688883118a2cfc76d81b9168e03d20dcca1d07bd03d62898329078e06e41d0922b03c207b40f7824103f603dc827815b0116025c07a8028943b0ecc9978a1c968f0f6c6b74559946a266403a8b4b118a23447be8883200e2d1c2ac8553169a0dec1bf8b53189628125a9cf7d144e282c91387b7014609ac07b86e702ae057415e830d0a0e316a5a6c55907bd2d2e2c08e910bfa27fc2e7874f1f3a27ea5a3cf7d1db63d9c51383b321f616a40fc41a78116069c7284a41848609041d04a35933228d403a8b3f0b020e049d58b471696144c5204b4b9d222b0a520c581070223144648edb1f6a29040f0904a968f1d3c4158f9d02e641447da8ab511924aca59fd00900e92cf63a7900e966b17848614a358702144c51a8f4b16574eac5484a35870201d43e7878120da36ec7bc8f4b1512136c543499993322a9c03a89f91d22231476d819127563d9c54290091555266603a8999146a2d7c0c883811e962cac5ff87cf269a2d8a4cccaa500ea26644cd8b2d8bc21d3c74f871917fd2be63e78781207129060c88dac933301d42f0874f13321b6474f899b93360e044fc499b93f23d2c542499980ea2a844fc93ab15561f3c3c0906d235e36ea465c11722a501d6005807515390f2e76688ca80eb01d459a8fb907962664005899b152615ec3a18af914822a0c81b8a9f0eae470c3b54a418af61d0c2ea8a2b11f6231c3b5928b152e12045204af9871214344ac868b0d22298404f8b13204241940af82c702fe038c1a092d89483045c3ab92e7153d28ae3bc919c93372cc459a4999966a42440058a9893031b74179407580ea002c5968b3d130228ac5a38999167e164c9ca8b4b0eae15ec3a185d520ca28e457a81730d223f8c7fb49998b26028458a49838d1629024c0cb2d166a164c28a860f0b624e5459e800b16d641942eb8b15147201cc0498087014205cc0bf8a930b0a26647fb840311623b3457b899b021a2be43488983130200a257cc585231a153c2264af788561364225499b96a62e0c57b49998b0a266c4cc8b5715f200a43ab8691021a1dac5a6890109b23b348174b838d221d5c8c64b6b967a002c3a18a98821b04348744b3da66e2cb659683ca966302842ca8b14965b2cd4596800b152a067400583891fce2cc259ac075001627da596c075001642444fb4b1780920632497c8a9106e07da03ac07500162a7243fc6bf09611fb679f83491f3901d643f807507961fb488c88970322002c54f87571526425c1fc487f8fda01d41e5911900162a7c4828a828fdb01d41e5851500161fb454f87d50c2648846dd8a950b662a4c26c906d152d1fb603a83cb0a2a002c4828a8310fe002c03a83cb0eae3b7454a8589032217b42eb8a990e863d043f68a928797002c54d407580162a741e5800b00ea21fe1c183f9a6a6298203ac589275223242fb81a900ea14341e588c1118a3df400593871fea2a7c3bb875721021ec21e5c5892752231476d800b0bee06a403a85d103222a0c4c781e511fe0eb40fb8a9f01ee1d8499585b30b7e171c381850d061e056c0758ee08643444c1744075801627dc54a807506422a0c1fc8a9300162a5428983cb07062984051869d173243ba1e5cd951b161f8c26d878d07961d848d28a9687f3002c2e89353162d0c862e8800b13ee492c4628edb032225644ab81e5215e263c0fb8a9f14e60eb407b93a70b860c8458b8a6115260e0c7c98bdf152e11f485d4321a78a4cc404a91e680eb2cb41bd85d10b02002c54a89f70322492c46388c911823ed40db807300ea2a643a1842d26361db43b7840115061a2c3ab847326fe2a7a03ac58106f6002c4fb81910ba2492c4648fb5036e01cc4628f7d10fe05cc2f6892f0b020dec7da81b700e60e1c530807515060ca44ac8957087a144c19087611fea1e341e5917118aa1c3c37a841708e50c8646085810fc62a7c5f98dbb1b061d5c3bb87b10aaa136c0b183210ee219bc25d83f8925f16342e8800b13ee492c463889b118a3b6c0c881e5215e07dc54f80f7274e43ac2d9815702ba2a5c29b80d3125d2cc654c8c7d15252cb60058a930ba20e1c58bca61104a) (ReplayFast.packedGroup 6 0x2ba2613c08d26e930762e88f4497ff1b6428284b097e709d490c4bdf84864b025e8c08f1d752f3608b84f5173312042684b8b83222e425c1c5cd0a512dee1898a5c96e3029475d4b6b8a0a1c825b1c69d08dd251e240894696ab09ac5aa836e96bf107429b4b598902439a5aac73d06862dc25a4c4eb00f242da592c04f0579047608e92d4962b15b40384b1381fa2c4a43fc40110fd2c4e8a0855109912c1603d844e94771204277916c946f3204185499f90663b6c45388c524d213124cec7612435114607b90e88397054c393410d885e232a07ac3cb205d01d603a8427021a2cc421e8fb901ea28dc51d899f133a0e240ce85390bc6143436c8b0508a2038c2ae81cb1fc20cac86a837506e617142588303251a1c82582c09316720ffc2e2848508a23f840e590d4947703d421380750a72043454c85cd12ae256451b80931662161421e85e30a1a11442ad855d03961e8454f8757160a2ce42e2848521aa28ea582c95901c6050c51d81b921aa2a0c2e292af099e137c54b4a37884e0e240ea818502fe06745bd9151162a156c03a810d0a1a2f1c51b80e3005204444484afb960a2462448c27522f114ae1ca8b1288a32c5451c8093010e05fc014848501c62ce2061c5650336030a1d1c2610dce0c320f6c4350ae5043603a8885021905961d181fe821b03d459881ed16be2d240b280f5084e027c57d869100e601d429c8b55133a267c228817302fe31e47f084d709b22d3c244810c88a3109c1c4819d01ea01d429c8b550ba6100c5ac8757013e2bec348918d0e7a01cc2c281d922ca156c592845111223df47e3852a964b0e240ce899d133e135c26c8b4f17163f8419590d506e60dd42e28301099d14ae5ac932521fa2c920b2c0f503da2d7c5ac875716622d2421380750a722d542018585087a06741c481d516f605cc0c2852b084222c475a8ecd11f62d8c5b5816515f52dae2c286910ee21124228842b053e2d3c2808e3296c713645b54b5f966203d454a842700ea2d7c07a85850b9e13942fd88c9112a027c03985391532100c5b1845096bf109c03a853901ea0e245af81d496f715748a44b6ba2be2d3a5b1c69114c12d7e0b98a9521be2a625abc19702fe075a598c0f5084e2cc45494b53878e3dca5a5c7810f9e3de2511c74f15f1156639e91b0884f01d42ac80f513ee0644511827d084e2d2c54f4427910a2a6c286895912ae1f3c8d991691b762a5c34e84268ab303d42ac8a9f13ee0644511827d169742bc1fc8a82931f3e7c29e858d1de115662ac80f5152a27dc54d92b3118a3b6c07a8075131e4024541498fa076263a59dc0f721792c1643a839c95e3198c77e4a438f9e1e048364a2383da01d444280f513ee2a6c5308a23153e06442c48757215e425c5418a930f0e144c6cd8a43152a178c36c87a90e7a1d3c3b791c31531290e2c4819101ea01d44428a9b2566136c4648a971f6a06dc03990ea944727dc1c18a609287356c13f8d66927f19dc18547c58ca209223bec05116f51dce0c793c481eb1f1407a416584d61df207ac07502ca1dcc1c0900701ea281449f935313e924fe3ab892b125a2214500858511fe312c47985cb0b9a173c48f80f713fe27ec7cc874f0a1a18040ae815b09be022407189fd202a12047cf855b099d188e47c862312051dce3b987c582ca027c1ca8b4a8efb0b1483482bc8ee705949a987728ef7135c26f8ab5157a1204876477383da01d444287730ef63db47f98a228ef72cec7a58a428ee707b43b993ab1fe627d23b9ca910df73d2c50246c586323be4131468d90f2213a193c3af17a107e629b90d31f3d059603a80f50ee61b1457888850b0a1bec1cb8b050eae29ac0fc83272512231446388c91efa3ad4460889521f616a42cd877d0ef63e1c4a1893f0a720ca4534936f14ca178c28686d91d3e360439e81650ed621c4347868d0d010c9e3c3843d09ae137c27289451282299c532853909021bf42f186d9096e12c436680e922c107e65828af1110a29ac3ab83970b0a2cfc3e2868f0d1a4a244628edb1efa489c3db90fb01ee1b9c2d4877d0ef607e40c98943127e1a041e388711b0e0c4419383571afd1f1626b8585167e137c272868b14ce299436c93448df71dcc03a88850d8a1bec5378a6b14be23fc29c85cd14d11bee3b9819d00ea221436280f50be61e043e7876120da1f1437d8b531b822d5c1bd876722a2371c3a68747128a1bd25abc19d15e222142c28d9516ae0f7c4408f990c0229aa5abcbf5088e110465d8db303a6309c2b94b538f9e1c446dd8a6b09be299a578c3ad075e0ecc5788b05a01229ba578cf3715e11b1603a8b0501ea1b14442837f0d2216145ab8b53158e1d5c3b888f914fa3df41e382d10f6e361c37392c696a72d5c1bf86910b0a1e545a98b3f15020b441e392c71b561c3c6d34b57910a0ecc563837f0d221e545a983b3075a2a041688da31b3a1c3c96346c580ea2214582837f01ea1a443b9858516ae1b14563931315191b163ca86c4967f1d5c47287710b3645d2472c75720f91b161bf8691071236546c6871b0e1e1c546c58d911b1e137c27286a30d8a239445e8b3f0de12d5e5828b2f875e0ecc5484b0580ea03d4348843d0f021f3c6e08f5723a61a7a3b9c075110a2c140f680f50ee62cba5a9cd950d22363438d870f0e2a362c6c88d8f09be))))) (q (q (q (ReplayFast.packedGroup 6 0x17843c0909ca5db143c75552d9894a42fa96ac3650ae53c7601e8f1ca58b01840e080a6a58310f405452bb844601d276cc2751db14ace10e920ea53f455c483528b9dca14ea939c215241d49be1e88f82a4d308747ba523b8fc230ea916c1891e551ed61d987b489ef164427b901122d9153648c882f0efe15347b35229871a08941f9521d8fba48b290dc8f10b8e03ea907c1131e2d4836119822f033244228f9d0dd0ae547c693b8f0ca3cf138c6b651e18af63f6e3a187571fb547263c19110a1c70b4491b8145061d109e1168426a0d71d0c8714fd59faa41aa8e1c21b07d5470624b879a97230e047a68b908f9748a43e551bb8316015287fc0410152005c07841b3831e3ec20d6d0ff02e606c40d98767035946de0cc83cd221143862c2874321c146ce04c81da9c67100c71951af83220e0493951a583ca265a8cec4a524c943960cc90e48f1b090c11f836e879f07ac3c683cf074d420633a86a92101464e1d9819126b11ede3ab87b6a31b0dfc34887571e9d462e2ef8411096146261eb81230f9a170c2e384d50ade084a7efc5d50e863f7a8bed15705f648e251bc26b26861c0c51b5087a10e17f28bacfd708453ba612182410755343e6878129195d037677480dc81af111406b4bd78be62f5a8b8c23f04820c32061c197018545ae0f4820a9cff39fc3b38e748da71b4c8f846f78dee45b20dfc1d1037e15ca7e8c58509c222547da902f0eca3f428b4c8a11efa41ac2a787b09b0302640c282551b0145863f09220a2b71f848fc48778efe07941da8876a1eb160487a439b918a3b6c0f283af1ece063c1cd5153926a23c2872c2190b26439475c510f81ee3c5a872c0c9041924362c090e51895220643d8881121a3df42a1910ea2931d5c1c08f6e9e5f3cbc5fd88c4a28346dc3e64d8f8aca14842de8213096212dc026915698ff142436c87db0bba1e9c3d18c7f0b86363a89ec3811fe51b5636a8640a2573b1c0fc50ef8bb23b1c9854fbf81ca03b40144b47834a27b2519c4db24ce2f3446249ed841a3efc10949dd9b2e2d1c6c245bb8a3a147c2de85bf0b7526d64da89dd00fa01dc4f649b5936a28ca05ec6a7017943b622e841ea1d7164c30a50cb9b2e0e646b550c38cba4bd2860c6dd096941461dc922a9dc73b8c1264b4f88ca41425a1cb4309c22d3a85dc2e312fd42e66a88d6f04fe3572696c12d1a1d34566bd8d2d0256345285bc72b064942ce05c88450206204c42d400f801e0b4c12f508f909e2174840c269000a0b3a83ed265251e11c283cc1a5099241b62e38212a0d30f5c383906582464952828c65d0d3d413e2c8860ca097088c9584fd18b0e3f4281dc5951e3e00a4047847089ff079c105411589fe0452087c19b042a043c105503983aa4c2476e502382c605e2141c283052a37ea807ccf9088a399a0b4c16903e140061dc83ea9fef17342e78aae9feb0a246804ff18d163d3e2c08f4e9fdb08747654f519ea23caa064c1dd03b2017c02180c89fcf0f041f94fe38b1e061c94f4fc783323eaa074c0e902bd3be60e680a6971b138c77c46bba02a3caa227c3cf03d61e342f986ba835b161c2a881ad089d0b762c7902280ab163402a4271876e2e3419483a106de0d341a7827304e240543a8874905ba19025c6c3b717193ef614388209adb47a4439cf7f18950e6e46288d110e6220c1cd83df063e35b2263c8a11efa131a7ddc74326213ede2c483810edd3ea61de83f09f2702d406c4f8780c60aac0564f739baa378c1458dca9db31a1c8c84ea58f0217743e887a49923173c27485fe979b17a42e7916a8b4b0f6403a44c18a8e130444744c98ec21f32263c4c9098e153c2d24115822a324410e85b10b6a133c2b7820a9627196434f45a98e0a2f322d0c7e1244507fe2d087b31236247c2aa88350b4607fa2d0c5a90b423b640ff492f89c62c4c4628ea5125d3ae60cc821904213a5e373932699270ebc0f285811d2e423c6498edb027642ca62acc5506a13a5610b819d071a3ae404d8e949eaf07941d781fa9ea70ecc9134f419f4e4f1a797c1e50efe41e43004b1391423b6c5894f0d86264702497c5ff0c0216644974ef98ba217fa6d6c3b31b4f138c6c688c51b59324610e8c9087870f0c6d34b838aee2e0a770c58521712e3611e8b8c9da31614800459f89c2167a0d1c19f0345209e26c88268f9744f43e546bd89061af2758c5d11d624ea25fdc1e51efa3b6c3bf8bfa974b154c5d24dad81fa138c6d686010b3a16642a081fb223a4bea497c545125d3a962ce85fe925f03f449784c69ca313ac9444dad89c617fc6c688c497d31c6c38a84b496071b7448bc505096d1ed676d8f7d0f6a1edc2d48be891030ecc43d8881122e3df47cc920d0a9927764ee8079160534d63bb879a9a17342c09a8d349b231e1c91d482390463ed476d88c91b21369e3eb90c09b23492c2ce908e9b1f199c2584d8d91423b6c07e81fd03f615448654d8b832207f26c4c5832751361e32e87208c4716043114b71872a2dc265dc699197503ce02580f284f70f1c135924f057a0dbc1628309066e197c13d4d838abe0de26c0d14b058d35fe1c382c49adb0dec1b94cbb8d2a1902366c6cd0e8e19043a686cc82eb14740ba4c9383220e047f84c818dba12da63ec75506ed31e60e182c498ab47241a64b4189c62d02574c19d071e) (ReplayFast.packedGroup 6 0x25ba494c221071a0efa442c0ef12d518ce10b83c10c651f4e3ac8963124e1f4c8e6893d227625ca3e9c759042e28ac319c39307d50fc63bf877912e61f4c4b740ef8eb21f84077822522b645844b087591876313c610895c81df1d643f089630c7618ac1f880ef044e48949118515110a49b430a87530abe25843198fab12f918ce4ae83fb09b2100c740874312dd03be4968b63002a007405480ef07e21d643f086331252087c49e4929802a007405483fb004e008c936895d010a249c2018079196518ce4bd89a51252087c98b43f18eb2258c1f8822716c603bc4968961032207944ae92dd124d0fc61f880150eb245840f989630046007431981250152480c493463387e21d648b087e1002a007428a815f263202b21f8c0150eb21f848b0915b004603c428a8759002a18cc315801d26320fc434f80ad0e4a0c1c0ae4a378fc24ac2515c3c10eb328ac4ac875912c523363a187988eb32f5c60188cd0b1a17dc00a80270046007449680850b9a2f1c9ea890d127a24444b990710eb225ba466c5f7087a24b41c088cd0ec24f44116893d19262cc449348cd8b020fec1fe8973146e0ec459f851311992d8e1fd801507fa00742c88b630a1e4f9a601c3fb002a0ff400e896b125a16445b1850f070211c40538f4b127a3fb410e85db272a30c44b04bd78a3a0ff42ca8ba917ae28dc4b58973208603bc4b78c0312c128de49391e712e528ae4ac8963146e2574515842b002a008c00e892701de1384078896108fa3a244b98c4b180624744b788a70fb6463c262893d01ee417c054892d1a6e01e40958ca09d1303bc2f783970faa3a242ee878121253a264b0892707f600746108b872726441c4968e8780f233e2610c96f07f618ec31589670ea6487a515c39707f618ec315851514561f548758eab125a259c1c08c2112de1d4c3a18e891d0e4edc2208370984317bc6104a2b945630c628a89731896247c41a8c0312de42143ed893d21d644e44964c03989624647b483fb002a009c011801d1eca175c7a2933d010928ae09385ef072e005428e8027004600749ed892d0b0e25844b985db14560e041d88c0312de3f6c0f893e30109308684285dd0f024c02077c3fb002a0ffc01180ee946f25744b58a3712c625642bf92eb118a22848ae86e7184203dc7be85cf08fa312c4b98f331efa312c4b987cf12de30c483c893ca7d701ec6774a3792c625644b593eb09be15fc49386011ada23244b98895208225141cb8015003a41141e9876104d602a48f18a36a7d70fec4b0894d2183143407590c0a7d314741fe858f17ad4f9e0538470a7cb141436e918aa7c7087451f53e18a2a087476e53df8bee08b283cc3d520f1424e79c93008f331e647b4909287c306941f040ef8bb6142425880ef09652d8e1fd83fd0b22143c5b140ef8dba03ba836c3d51e7206948364eb78aee3ada979c1e525e54f7609a92a49bf70a7c1468dfaa537064494d53db92c23ee4493480381b2200c5cd439b87a60e6a9eccecd15ed4f5e23e8960978f3e5476d88c5178d4f567cc8bc79d2225aa0bac78702e928ae2848bc691f705f43a18a2b11f54f4e2c7853682eb17d40f58174a0d7160483553938bb23042907c58f2725086e10d920ea7a317d40d291b4a11b16fc2dc85728de715fc84646f18de2187437953cf8bc23e6a9e4c5db0c193c5636b8f14a5e31774306506f894a03c264dc12b1935418e215840308fa2bdc83184c49fa706247e94f7f8efe43ec7bf926a9f530eb487a4c8b9916223a78fc2370cea1a02769c2931bf51f7e53f87df1da5105623b8473082a3c7a769d06f15011f7e3ef8a7e9c9f048c8aa47df8fb63b4c9e492b313761f7c539838107a240ac53883b107ba4bc472747df83e61f7c7d453c994923b4c0c8904314ea1d5c94e909714e229747b68a730fbe471a769ced313e54f1e3ed8828a5e30e1c5bd51c98502387a83dc3610ae5412e3a391c89da7412c83d8ed325e24f069a98a70a5e31d5c2c985dd11e603f453c87db09fa1832769cc4f14e6412c83d8b7b14ba29cc1bf8ed320861a4453a507ba0f62922825c5dd0fb6412c4dd4fa9a5e23ea29dfc7e11f5149ee0c8927a971705cc5c553b58b8a12c29d0d1cd126b0f540d2893513d93b3e3ea8ecea73f1d7419b8372a727062429d4f778f6a3dda9c8c5930432461a9c3c59304464e529a6c1231e2d41961e89064a33f4e3c87cd35314b93ebe53a916114ea467c9c38faf14e6410c0054faf94e6225c7d790f90bba17649a68a7ea70f29d4910937f8faa2a0287cc59321f13ebe7d78a48a6df3f7c4e3534d94ee29c47b28a7aa68f044c105519fa33e29d299bc70724354c260918fc8a33f16448cf8a732442410c28787d51dba183c4f98a7f15020e042c48a7b00163f6c52483ad1f05467e53a83d90b471f84984459f8fc249b22aac59f0aaa168c8cf51938856464a997c8b5115a4e2a00dc01b004204948b841df83be0eaa8f7c5e323dd0fce1dd83f29bc34cbc70e8dff04fe3782997d32f1bb20a1c6e7532f85020a4c6fb532b99aa332c13f8cc0a64f0b6c1d5532581823a32991c09f045d4c2e70082971be5209e20188269f2f07947cb5309a4423f5c2ec80f8a603008c01381f102e945b627c916ca5f7196c3a992f58c621a7a978c21f149143ae11190eaa0b749b482d8eaaa13b)) (q (ReplayFast.packedGroup 6 0x182c3f147f18592034c63582ef05424a9409c8c7b0e32319a11cc23d016e0b2411c80d30b8216f428f851d0a36148432085bb0da22bc45e48c5f18c600d40b183f70fe2015c817802892ef25dc52e82a1053e31ac4bf8b8492ef09f415593dd170921b605b86a110da25dc2f2885710b6312440480b7059208e4069851b068e0aa45e48c77006a058c5078c63229a3b9424682ef01b2128c09c8c66941f1cac43583f7000e1fc24bbc2cb0732235662f830318e521b635082cb07322ff41ae8c048d431a84600480385163022350c31f016e194c1a38bc9182e31dc0b190b70fde212c42c8b9b0bca4a546378c730c3a1c24410828b18d5194e2b1856506e90b2e05b8bc910da1fbc42c82ca859f00dc149824684c7235420080d30cbe16f428d85af059e12e41318653171e125c350825f1636013c2938b6c8d43034c177465381a60bbc06985af080216f425c851b04be2974027829f178a3dcc62b4263859e30a446a8039016e2e1409a826318ae125c401426391aa093c5c2851b0aca155c13181730a4e06bc0ed8a1684c730a432f82ad170a09f432983f7047a147c28e8b750cee19043508c1700b64a541318856859f30a446a865307ee02dc11e851b0aca155c35582cf04fa0ab41278a0f16ea05cc29381db142e06bc5df8b930cea25dc2f24b75855a09f461480b718e61aa42f2885d17022db45ba83411e3e1cac5be4b81816e3adc60b4a0f9702316475b8c12859f312446a8c29141e3c041678a5c9e030a7c5c24a0f8a4e05cc2ab856503b6146c6248b851e920a7c50748d5985208f480686ab11aa42147804bd397a602aa780c0b71e02221c42985e518e54216249871718cd40be18080d091ab40344bf8c29059f02dc11e86ab0ca60fdc11c851f0a3a2f2463983410d523114167872b10ae23543368f14a01b30a42b18565205e2f241a0900ca0af070c5f2502f98de149c05b840f110e40664298b9aa01b0dd432f823d0ac6159433e85bb1fe30c0c1b94ef9808a0ad477c4917a29a245c7774fdb82924be27e4c51b0ac2155c23a8477094a45327e3c04715e13eae32582850ce21a4a7c3c43d015d1aae33b86aa9ee7149c24b8b1a8d57147c28e86590d55020602c812f01013dc60218e88831b146c290804303190c8e020851d0a420304191418d838606327a4cbc9035e2e125dfcb75035e2efa797c68d0ddd3c86643884d1026040a161d30d0585320e24b8c82990b12546424f1d8b62133275dc8c11f6a415a75bc6a9111a3bd41674e998eba3c82744c16b0319119e2e8858108ce442a461c74327152206322866f11c6230c349454b87662202260c54b09813a1e1d78f2e967f160459f4b498b0e2d223d0cbcb0f4137be2ea8dee997b00fc65e4e8183e64f7a71bc58b21dd383e2e78eb68def051c8ce4487890e1bda700c6531e3937e60228f8689171e5400540cf819e122a5dacbb501dd2f2e5e580ee96ab0e1c5aa46cd8bc61b32605d171181537de1e392c69bdf15ec80c4dd983124dea4c0c0eb13012d4e3b18b529437177c50d4dd18bba3dc26e7c5d926a1372665d85050e4212c42098afc9b2b0afc0e682c09b0735ec6ca82871acd239e8f888e699ab09d48894ccf84ee0dda665c1992506042265ec657232e08d2659c289050e4caa5afc5df16bd313e6278cb31bb20a2c6f74cb3850a09fc71b4c4f9c1e37dc14b8dce851b0a346278e9905420a7c6674c4f851a332c6f982a31c010a361468c4f05120a2c6724c4f851a33541488e1e851b0a1c147828d19b530c66278c311ee60a1c1478dda989f313c9858293053637e2627cdcb1b920a846e84c3184fe0a148e44c218aba360a608c6512551098e3f58262887710f421d4c038e0e46223ddc3d70e0e048c3e591890f7645025ffc70703320f5c0919189042615b486b4be3849e0e5415e4bdd8726005431d862b23da0ca46088753069e4d4c50e825e97af093c8a54bc78af614642f4842b265d2ea61fd873d0e86483c4b34b63a6a62512598c7df0bba1e1c7b84a2b8bba184c97889a58b2608a24becb87069230523e9c37b1e9114de7cd834b0a6d03be3e980ef12a925ee1aa81c32661258e3bb91ca92530e2490c48858eee3d523eec329070a31523e9ca1d12991ec60508eba8eb301cc345902e8c6f4a243da88c48a87173c23e928522d21ec446285430bf50fc69068fc885bf149c6a440ef81de25ac3e9875907f600541ff801d125a0b7c2e585cf0ba225ec4b0896f124e2ffc3ee895d01523a1a16fc7d3125a1d644b18929124e138c85588c51db64bcc49e83c1110a249c49684e32156231476d92f3127a0fc44648fb5112a23047be88a1072e005400e87570f621b9c0d2897d01ee0b7c185826b014e25141c18be300ee41042a88cef12ba131428293d685bf0e5c31b802305be0bdc4d2896f0fba403436d837b1fe21c7a4d2c92d215623244608015003a0e141b783eb06ee15744d28383128a478c96780a8934b0fec00a8027004600749038f4f02fa1cf434580850a764b346368341197a25124bec1a507f6005431b802700460074187831104260b7c13585b50b8e251490e838300ee25bc0d8920702fa05cc39e853d010924a610d893d11fe22168e689728fa71d644b187d3175222142c0895d09be24a44b9875712f64abc7e3893c92f7173c2e8896117ba) (q (ReplayFast.packedGroup 6 0x3bcc18c47ab8ea23e7a3cfc5c30b663aca3b4cceb19a60e6466f4767a19635f23b2ce5d1c2e38fa396c23f04820c2a37ac7890f161bd4928472b8dba1c3607584b684e709cc1bb46a18d0e0de2341c65d0cb63e6a337c011015519b63b091b88cc308649584655845a368a326c67d06e9190e523821914d5187618990308a4b066410c820c8973094c17482eb0dc603c224ac5c711e10fde0d281130425099e18989ca84af0f4487242378caa320c64440d98ca23b8c36140bf8712076a01bc209029a08ba007c00f04ee08dc133800f006e30a435882410a3e147432086612009003e60b80bf001e08dc30e8257048e20e442480d91e1e20843388c8e817f00dc614823704ce02fc33e866d001e187412b8247107221244108c168597147c28d875284cf003c12b80d904ce31bc16583f7081f125c63142cb8a360fdc24684950596319a1fbd2a30d4631ca133cc6f001e08dc06982f30c3a095c123883b10c2210c3fa80d9006e30a412f865114ba146c6398c6b17661a8c1338c2d2546318c21e848d21e2497a165c65d21d9098e22f90f084bf04ac18c4257980208de12b800f006e30a452e82e318de00dc614800f04ae297417185af046e03642df825f06760d1c3d48bc918ee31cc6228c6b0e56058c11d86a30c9a146c33782630e8626243408871216d098e4c587aa84bf003c12b8a5d04b608dc12f851b0a3e0b2a12fcc490b5e16fc01b8c29001e095c52e82e30f520d0c3ca80d9046e034c2de851b18e62f246358c450eca22044718769047610f44748eef1dce12e4631840f07ee125c29284410f561cb46e8921d26522c2457a8ab507b6482212bc38704be093c06c85bf0ac615942d7825714fe1ea41a183750556098a12bc38704ae08dc28f851b0f2a0b2e3a982ca84c7034c2de851b0b5e245c1314317825625e212fc257046e036401b8c290a3e146c2b0856304be1a2415483170ea61e7c63d4317846e0b2e6358c490ece31da11bc0d30b5e08dc2de82cf0972003c6378c63092e29941278a7684c731bc5c28c7318c604d4016864f092e099c475880901bd08de00780371852090406985bd0a3e14742d786b104be0b8c85d869719761c5c77284b3170a318c633844309262c02007c037185209f40078289046e098c171831684c708dc007827f0596098a11bc00f04fe3004007828b050e08dc06c80d3179231246378c7318d60cec1a386a30cea0b3c6228c7718c61cac326852707ee22ec445840e862f49e45c2400f801e305a133c6a3092e1b0a05fc2410a3e1474133400f806e30a417b800f180202fc14a8b84817f146c6008bb3052e02d40958c6b251a318c32b8642801f2f2413e80371852090406985bd0a3616bc05f825f0d060c5c169800f1dca19a425c8c6f18ee3dcc6314683970a1a0c01b8c29017e097c5e4829f054600d40698c6f18ee3124635833b05ee0b3c6228bb318c608ec0b180b500b20fdc29387e5110e103a341c347170a0a7c62443178a3a148402281e2859f16f428d85af229a3bbc22e84b684bf090428f851d0d62199432040bf8cfa02fc1518c6a817f2e14312827d006e30a4120851d0a42011403180bf04bd099e358905281b300dc61482ff01b1098e13f880284730a2c57340d9806e30a411c80d90c3a098c13f8c0084c730045d9805d215a091a126c80910dd036606c8347067600dc61482410d6e093417f82f9188a31dc5e48c6b1766305c0b1828b15ce21a485b424d8a3e147433b865f0c8108e617c8c1681b300dc61485630aca0be417e8376806f08e41218263059e1a0c01b837b01b20d543508c0104ce31ba06cc263006e03641268238859f00dc06c823904c60b3c126c3430e220932167c0d3006e0dec06c826305920ba438882bf18622972133c317059d093663b876718d500de11c803718920cec6004037806e0364131870d0e26325201bc037016e1944133824c8c3b00dc01a8bbc81b32f2413180b7006a18746338c6f18f604e4353849501b2202c38787f518d6191436146558926321230ec2630e1631ea11cc2391889099e80c883884c708e4622861d0caa0d0c19d80b70592146c60b8c7318ee312414382671d6e31ac5c28263251a318a30ecc0101a60b2432a82e91096285401b861d10720b3c123827f1825187605b884910a6179462c8c2305264a5430e88208cab2f2411c80b7006a31143f7833b067e31cc6008c770bca19545dc47ef847231143f787f1016e31cc6248c010bca3ca416747f1868631da3f7c23f0592147c28e851b04ce1884635867d055a197c13185bb0c82318c8a686d11dc9188639e835485971c5460742678ece312211ccbc9047200dc05b816304ce17945dd885684cf1fbc11c82cb0fe231cc1cc82670c4231341838bb08c43188412282c901a60ba450a462184fe188460d426784ce212e13f8c1684cf099c60b47f185960e6462f87ef06060d7462c47ef8472091418f837b06991a8628f851d235518861838bae847321b411c8bbd02c61a845fb87f10fde0c94310861f252a3bd47de46a184722ef41658399180a0c0c6068035016e179442d8809073230141808f19175908e616583990472235435047f1909621647de861d252908e643680b70bca215c3f58239182e0a1c7874239816e179442d86e705960e644bb825b04b208e433e87f092ff) (ReplayFast.packedGroup 6 0xf0692e82ea841f066c0ee41659d824c9c3204109a31e447449940c987d2042410f9161154a1f840648aaf078228847f3820f156e4f341c580f7022611f453489c721e6229444a9040821347ac52a810915160fa43f081651fae16cc2da91ff14f505964ff8191154a0fa479d8ac30fc227fc3ab9097238e29a2084cac102ca271c1e189ff07d21f6408443c394aa07943bc80c9155e175c4ff929b156e24143368ac282cb295456089ff03220fa40648aaf044e1f847f2851522c218542d885b30ab605941e18ac282cb07943bc85d70bda0ed43ab90db02ca246455b93cd08fa322a510c21f0782048c10749ad89ce33ba1f9c3850fc2089c1f949978fc20e148cc45f984560faa1f6c5c30b8a0e921f4c3e907b2287407c8ffc8643093c58c832087d30fa48f58ac087d32a2c1f68abf13fe259c0648aaf0bae1e541c287d7132e2b0c52a83bd0436271c27485f908ce232437388c114f60fa46428a6887db2afc4ff8a8b070a265c52a83bd07d90e6e27991ef197e285a064c0c90fc20e6c2848c51279126ae2e185c523fd0e6e0648b61073603248ad821f15be28840c887e11d422ca428493c90abe15741c291cd07762cdc1bb875704d6425c57543e9a6623eb496683e79ee22f5a064c39b091a032459983e71b2206e41c989ad13560ee40ce83291f1a0dbc62c43e7891a03241cd8b331ffa1234064839b1666413424680c907362ccc51e822b0a1a47641f483e726a63e3481285a916220be417b8b67070639146098e4a8737315c1cd8b618b2608948c3439b98ae456c62b821f0736315c11389c7239a14243f093c91d42156c5b08e6f09c244d45b44c57891a032455f4bbf87823fea084c10915852ed61c283ee873727fc084d2e314a9032655780c9164903a61dd9290819325944b38109176a1604064907107aa2b0407485d10ef2271c9d488c711923da444a8f470f360cb435f93a71c9e41142d985c30f162adc5348dc920822a92064c1090b02032454c876112ca0e6c3d08ac0873729543b0877907364ea25dac0c9021217dc4ff893501922a645df8a548213032454c8ac307622ed4625891f12423e644418109138e39449c78d6d154a29a42718595014a47d455b410998ae29540848bb498af2b0c3ab80c915320ec447980f718ae271c6d39155156d315e5da80c915322b0c1c4875711e603dc743819d12ca259c2d48ab709be2a9405087b1034e47740c2817f22852ed60648a9915860ec43bf914913fd04264b28967021103265da8a55077a315c1c6819d042e259c4b28c61042203242ae837723d62b0474a8aa50afe174410d89c709d617ec46488951c9e09ac55b904114d12ed65da91eb172e2b0262bcbb523d62b044ff899714aa0ef42c185d112ca259c3ab821b138e4ea446288c91efa22547da83851c9e442c55b86e709c6328c62b8a6904d63eb495e90bd0656455a62bc385077a259c1c180770362481c0b9873d18ae29ea651c9ff138e2a94412807914d21bcc13590bd0d164b4c1624997932e2ed68e68ac2932f07941da899681d32ed40744c95a472455c1084c7d81da096490946d5833a09ac63e86d4991f143436e90c1251a1c9a644c38d143132162c1838300ee421c8d881730e7a315e3c6835506a20964195915718151bd61ea86f51e712c965458a1d14f525ee0dc832906de3e341b982d90eba315c04246d596aa093c4bd41098a1a41d2074c2150a1a042404980e884f709ac9568fad013e0cd413d8b2526e91b2636486d4990703b489f4c7b845e368a62cc37305b21d740148c57830a1f7226ac4d501dd3136282933a985b3bbc4c04c238c821b8c9aa46d18da20b541774c1b8dba1c7a609c4bf1a71303e0759236981b038c8304c09894a0bca602c6231f6d30067fb890c97fb08747e585150b6a18542af934697ef3f5c2d98f3897a31f841dd9228978b1c1427b455581fa06442f6858700f2138421591011fa215525dfc1a907b23a046498075138d2cc63ca8b30977b17647f24bbb9de214da5dcd25b225d2ec62c982190332075a5d7c24104863c425d6c4e525112e6e0ae804102b52e4e1e8870524a92e3e2c19086970318a497a4ae785162b9a5bec05b0ce248ca573cf0315cd2dd62d885b501a12db6578830a963b09fc701428185023b4a40ac8151bca377414f8cc6902b2054674829319b9205614c8b1c9023204c43246199022205441e88791d1e185e30b86190ddd2c7e1fe83ff099a03ba58dc32f1e0d2c261fe83ff01de14048994b0195e21c7a57ac7230cee1c9a578c70501de2bf22f4c5e92665285e2e186fd2115285614a8e3a941f18f43ae87ef0051262e19c83789287250c6bd4479a2ae11e24c4c12301dd25de24086fc83e3178429e416f82de07c248bd20b0d3d242e2b2856306e523ae09d812f1a15238e3c4872f0f99235600f927e9177171c2da92349117066c5e8436f865209d41b7488191020a6414f8dda9103387c14a8de28f730e4c1a84165899a133c37380f702ca1ee2438c7cf175521be0ed81d5033208ba436c5d50eee0e043ab890a90d30e548d9485983ca0ebc58f484b834a0f448ac4821a02a3cfa405cc151f8a3caa225c587112a3ed4892844a90132024099813b1945202665781311a4d200e325829d1d1d1fc62f184b68fdf0ccc39d435f86be15ca3f2c12f017a)))) (q (q (ReplayFast.packedGroup 6 0x43860e68d9ea1af491411a4c118d4619449538c10a19b10f421148e1888a2382797c13b025e34f2446c6751e5e2232865c1531b3d215642a9092a15b0164098810295a31fd4568509d8cd22bc2843c05f210d425603182b312e941ce0e682329f5729dc26d8a7886b30d6483948df8c9619c47d588dd11be212441d826900023a3a470c0330c9202044708bce88d34b14055845908d24b524bac04102a225d2847c6710d2622fc8475093825e0c6206ec03901ba102a843c14b0155035e322849701ad42163319136a0eb26e44f8807914c541ce1ad8572a0df10f428b4bc3978627fa77bc8491ded417602092f88f8f16d42d983d70f8d403e8078e748f8f44b43e3500d9cce403469148efa5c2045c38288ef0b62156c82e5063a3c229b269ad1e115652f0e50291e114052b765288a4f0806295256acab508062aaa51ad2e31401287e5978bc294171d0c54c43718e860dc2504c3b1149527461d889d093b3175c69a49d58e7a4dca193c32713b2282c1d88ad513aa01dc5044a0b95ba282c4e849d993b2281a193ca1f064e28d41d9807d1411287e4ec8a31076a287a466c7570eee2332830c5932099414e5918743164d40e65c3858b0bb240e2826c19921293ffe1448dd29de70ef48e14ccf8ec6333a579c1871de50e361c682212001279e3f0882893b32bcc4ec807d13cd2bce03c807715e53f2e3f08fd69e0b1d7419b8f048d4313e435092de9f070f440cc8f831f9534e610f859e84e71d8c1394c95871e163c69c8ffe84f70e3c1e3827a984f0e541e88c270f1a1ba2613c19907a2445c2ae886907121e348248c95184d41260bf832b218d40ee66b81291a65309e613929e992b0e241e88199030a05fc65f8c9522ae4a7c2b681c311212dae374929e8ddb1b745b5468d8cea09a434686eca05f46541794c79838a31e277ac1c3058d1e2e3c585b327d2163c0c48ef4a0433e8477850198a1a1b64390500d892e39ea7fdc7db09fa28aa75cc3d10f1a2622692ce8322ce34924c4ceb91312439243ec87d02b90dbe1b7918684df09bc5b64fe7a6a6287452e4fd18af61d0c2964fcb9fc632560cc8c949e733ce44194c9587a232527e2c58b278d3bb61d988e4941701e403d8a0a96772cec5af4ccb842a332a2a1c4db0a85239e27588e69b1f01348374c41963e3102071c0e31dd9224e10a88928dd30ff43744a37844a28da401c03110050fde1e883f68597196c16545a1844e168254cc0c91531061e2c781869b03013496c448789f2121a0d6c585035931d62d78d8e8ad70e546c04271870e09c20ffc5eb03fd0e461c88c74818715ac061454d876a15327cfc4d921c1343e120917c993747dc687812f19353e3e2ec858b05e60bac06292529f031d8c350436f8dba28820b2d3930bb2162c0ce82dd03120e243a88749017e3b1c19483c706de2d4c0b28a411e25303e1e88ade95fb3b0457e93ac944f48ac168832f181e0c3a0efc1eb0bb2162c2f7851b065206941e48a4103be1e3c4f14a09944e0ebc5044f738d0e2db27b8c2ff14413d261e68f028d4315b43ae910c83bf077c3b186a09e73229c5af4f29825632a278fc70307ae1cb205fc19d017d3c463ad8f8e9d3f437474f4f078ea24eba601c76118053c0e091870509fa4952780c3d11cb93bd63d586409de71414779918a9ddb143477641ed8be21d8c0f64ef3890a3cfc2088505030240ea5afc47d16bd1ba6315863b0dd13ba63e7909c89ab0ff41ff84d49dcf422c6e84ee396a6077e76081df0c8105961949219078e08fc0b24ed381de140458f472b8a1a1caa759c2771e292d7e26c90f2830f061c5af4e9f83d60f3477491589d2b136c74a922e8833106429d4e95a28e17fa725c18122fd391626d85131b35133e26780ee9c3f105c29d4e178a2a43aa594cb290c1d2ec62bc84d920c5224e2c98892821f043c5d84c2da182225c6164aeb8bb62baa701c73d269d224e28a90730c1d0c8616881b9072a0c82295d02102fe0e5404f852b1126457c0ae80ef249d2ec611181991f0204540778bb084af0e2412b4cd3a62a334a6f1c70509e12ec67f08029030a2ec25fcc5b50b8e2fe2642cc85069d376e0c280f09b9316549c14d918db648da69cd32326e9303e088924f222609648fd46eb8dba303a374caf107fe473c07746818dd21bac3404cdf85a209641754cd38806399a65fc19919470f441b98377065609d494f4c8b830a322a190c09f11260c82645c25906a932260d2820c990b41241a644f189e2433a640c0e501da43748ac4c61824646da62cc2331b45142e28593bc968f0f445a34893847e08f415e452d912614b262bc1eb079a27b2609c42b09b222848664bd98b262f640ce876122a20f548724b9f8faa20a2434c18510d12da63b083d5173d2d9e1eb9337247203bc23c4b378aba157c59b4b6187ae0c4259bc7c70b8e0832599c5c104152ca62da820a892b125479c45258cc216d42924b19a0964dc48418e9e96231b5c34d872695d714246404adf84d60e1c9668fad0d2e1a6c196864105aa2db251ec6dd0e412886390860b0e3d25ee135838f013e0b12336c1f30452122a064c0c90cda18cc52a466d8192322433683b7019206741c6897a8cdb2a2c064838d1582473456183b514420fd43f0866c94430324112866da1ea2afa1f4c3b706521f741e1c75d06e5) (ReplayFast.packedGroup 6 0x4b8419880ef22ae289a3fbc58303221fdc92548218682408429d47b986824a2a383cf8d14820ca45f982d905b609dc5849016864b136c6298bcc849b3e4c1268324844306741c983bb0786333c848822103122f7c3838f150ea22bc432082d505d60bbc187825924c11c1e1c9819d199e06245ef83c30f7213261aa832b1fb910660ce83c303122f7c2c785f30a361a1c3c584c9017e1d8475f93e91e8241143838751168a106405541a79e7e069c0c18821181a121450d4f41999e3d0279ac2f305de096c79a51818aee13ac7688691230119be00c866e9fbb3c5412d825915e219045be82d516da0bbc13a8fdca44b01140218354a44708841c983eea43f163c46b886924e14876835817303320f241c4832924330f0c62a520d89ca20c28dac63f11232cdc824819907a231d484f929f0ada023c448518180f64602058c5f5236a427c94f82130b8202c2904c243047a0d3a1e0c3c105e5481e34188d8a407090c316823d0c7a1d4c1a747f18db603ac3f8502f9de240ba8d1c63f0f1a303a1e1c32d0785455e385935515e1095608f8119213e405412a835483171e348d181830316455a8d1c78d06aa0d4412c832b22af427c5be512b870a0d42842c2f905ee41e282ec75103160d524e9c73d02e60d524e8c1272255259e2c7896691bf27444e946c78f9e1b1a234c2af08d1133e14288de87370e6c7bc41a3899e068a6a7c4cf24b1238615188e0997f08646a745ad855616b2651c14320b91ba625790848c7f18fc37446d5871e1b5263ac389197d302e8a88ca28a3b147463a4b7d89aa302a1cdcbcb07350a461488b7c9d2b173c74a4c2d947e30b2336c3d90cd9283e31d8a0e8f7306243dc4cb384c232ca84fc12301de455a81fc79123453a9e345868889df12042778ea7207e427a8ffc44b11912cde2ca8b368f431d843d0454b8766152a8fbd155156528ce55d8a331565457e36e80eb0a1a45025cdc5011196045c8af8b9b086e02b28f9c3d91cad42ae07b86e7270a2972805caf10e413a0626f86f3079642aa5f8cabf14d616760c48c948b3716d4805454b90f6152c76d8f7d0b3a166c5f844198a36163c0c484191db1395e740848a911f14642ea888e9c3f2a6c2458a568837062420d442783e6109a20cc58d08312d162c68e1e8837177c20d4ae19cae29723e5c3d70e0e048c3e549e9968a27a45708a2ea3e31c1c99c4b37871206740c2809b03b51f1e1eb87c7166e18428f7c967017d304e6098898a0b344ac83a807b13f10eae1e383aa904f15e44134f2986264162650cf29194133f667e8ca1092e340a895c1a900ee41d286cc7770efe2a3a7c8cf9126f21c72826c42b231e4d644538553123a43624b3c1c32255259671b80be84af25944b382569fa33f446178f5d02e60dec8268a50a3cf2b0c8e9cff315152d460f28a8295c32d442aa8ae0927f09dc49f5103834a474a0a0c1412205469e5478ac9227a280a762c0651d89341e2ea8d0683c745440f184f0a28b1dfc1ce4ec980c201947644893a576224c52c50398b120e043f988fb1222154c8d349d58bb2275416e4eb982fe45fa466ca930a6a0fe2459c3951d7110fe2f78b871c6e115461b41ab8a32175461787430a5a470c46681ab1212244445a88b3087d35d62c985d903121eac81c4a0780ea281a6a7c59322890dc61b891c295f732bc6ba829d1a9d27ae3bf8afa93c327ac4e9c9e113a5477e9598ae088f348e423c45038a064ee2770c1891dc1471e1ec91c693a30ecc4e851db8c5e18c43c951d7a6a629b21b0cff3150d0d7e1b0835ea3a70f4488b51cf9fe62a128e5cff313791a8620b86a09b7312140728aea9af3062405f48278ba6209a4f0c3b513c132e66dc8d79027632e2683c5d7155d14b62bd87430baa14b264cc1330272326209bc1371a0d4726307856f1e39471e501866d13dd470e2ea91dea37328147ef89fea367134c268855b0b62183a8d5c7df09162922617c5d50e8615ec617519d887a1a7a68fc2e31dc933b66768d1ea32b0d8c96a4e69830620aa68fce6919de111472f44ff9a3e46548ce419f833e13fa267c3fd07fe133a68fcd1f1a114676699812d1c4d347e68b81331a3d465e00b91daa32b04e40958d3ca21b443461c50a1850e0a2c7234c9f993e335c68b81371c4d1b1e36390a0a1cb43946eb8cd7053a38a289acca7226a335a880c2ad08d60114964503b845a367a58ad10120751a36351868c8ae315c458a5189829e48c28bec0c505c2475a8b3c079196144d689a8e2698cb31946b75163829e367a8b0c5b52769450e3a7914c9dff16cc77f51238b66448a8a0c5b522c51fc67bc85c30fe13c8e0cc82129cc3127c7914ceda28239842238ceca28311042218cf0a27f1e0c8e98b7281af02d409480d6a07740ec68b5135826234ca892c1cf037a15ca39dc33b0e75099e1338a9c993f449464f509d847a4272897c5f523e544b686e8212a24b04ec09a8d1ea23b0de4875c75d15e13cbe39a8792994f3cbc6778133194d31968758d288b5b01142d644f19d520dd206fc4f10ab6319206dc0db0006037a886c00f1739327e64f813919dd44068808c9f0256329a880c12f026a3422877c067024908c61048230a1db31dc6318527179142064299080a1d704bc658446980c601040a88468a1cb439466182a31bd1439614b829519e1)) (q (ReplayFast.packedGroup 6 0x24dc5278a510a260434529868109b6219c18d8e1c83ef1a2c76d85e7227206443fb8a8500e60a8c289858d08ee30d488240c7a786231476d802b0ba247343cb838512e6296c4b88a91032207943bc81f7031603dc5378383018e1fdc289810d00e62af40ac80eb064a2ad21dcd22300550e361c283f3071a0ee21ddc50d1479031e52d8aab032201f406384e50ef50cd61c283bb0f1a00ac8ec9001135648ac9708335066e03bc4478af10e161eac91b8cd51309223e915833725b63acc87143f387e600aa444cc5314bd1f660c88b6f0dc10e361c6802a8f2f27d44f788ff14090046008802702d613c236aca91140a469452d46a58f12278a310cfc518fd16ae2df85b92416422a1f7c021002603c4983402ba3d600aa1f3c3831e9a252a1c8d38b13a6437a10bcd37194204bc09a8d0c8057085c4b7896d031600aa10bc02b070a085c1f3858b0bb2093c1f78c3b1d56279c1c88f8f0e2e2ee21f7c7e1042d0f9e0158217049e0e141dd8fad07de2bb49a4822507cd0e4675585d90b16093c4f38fd71f1e1c5c1c845299dde12c41738b3881230244977448f8af62bba107c08d041d106e04691ac842f00ac5f9821712d6062a10bd1cd00560e1410b841b085a0ef48d1442d84563ea41f5441b8056473410b85d10b022ed487a926b075a232446086d4842f2fcc4b9818b87762b7a06cc35502d60d3a015c02b14da0eec80d802b176a106c8e68a6b042e27c42c193a9118a3df41c283bb034a333c53789451282442c37383c31e2a258c064818b0ea2190416a830f05d6080c06c8fdc883700ac8e68a1d1d2d102e4d989df139e4b8c4eb422196d241b4182899c830f0e143ec4055815e3f6c636805480570e1401587e1233104f64de8c09139900ae5da838507761e340c3822104560694667863f081643641e18f151e6a034c01589cb14062b1420d80f702462aec27191e924ee04f220dc3830b0606941c283bb078618fc667878d04261b7c2e28fdd083623244608fb52362274c8f2441b9ca232447488aa915664f94064402b870a0eec3c6822b034a333c31f83c31e2a3cd420d802b140201dc1c1842d19463382216c38507760e0c3ab858900ee1e340d28ccf0c7e0f0c78a8f350dbe3f7417582d50c8210b44608fb51d7646c40be91e5154e1cf45a280c8885b069410981e10bd6246c4448c830082013482e8ab119c6339c5bf8d07091e16aa015c38507760694667863f078600ac10193c31192230444a8fb5085a160c1c283bb0f1a0e0c8f280d9236205cc7ee8620885b048c101838507761e340d28ccf0c7e0f0c78a89fd20823ab406c8fdd05d60b5417b8cbb1861036686a8173030641ac064402b8ba20e141dd878d034a333c31f83c31e2a17ac10986df03c23f7417982eb05aa190421680770b064ea446288c71efa3ad47b4888900560104024905d06aa032439e888f0a521e5c352848f01b20e0c66048898dbe06946058b7d0eaa446a216c5eb07760e149e188c5118e3df488586e716fa320c82e89fb2586032220dc3bb070a27244d885830eae0e0c9e188c511923df4460910b236205f4373873d03160322205d013023e046431f838507760694667878d1e0a48ac19a840a8443061c8e68bb5042e28745cb8757044229645628a8f11fe23cc2e780f701fa3552110c757083625ac52b8a8d25a223cc48c80f701fa2ae4382894704422ac498d80c888370e141dd819d199e1e348cc93c3118a23247be889522161b9c1e1841b25a224f478a842d17a624f478a82eb05aa0bdc3208c310d321c6c47e8a4e885b24f40ce838507760f0c667878d061e0b54320825b05e622241c283bb033a333c49e83c30f1a0c3c16a864104b60c4413a8b7d1f7e2cdc82e8add085a032220dc19d070a0eec1e18ccf0f1a46644aa8f1508362bcc5e9cfdd04b62ddc32085c50b8e4d2a579c9551e2a0bac16a82f70c8230c434c871b150a23f62758de0883725540ce838507760f0c667878d061e0b54320825b05e6106c444c17f09930cac1a6441b870a0eec0ce8ccf12aa0f0c3c6830f05aa190412d831104ea2df47df8b3720ba2a1c54288fd0191102e1688f15005248dc02582ea830f0e141dd878d239a2ed44b989cd15922b1c0c3822b140a06942c18ccf275223244608fb50706252c8f28f4d02e60f0c39e84c92255061e8e68ac7159227344b9838507761e345da8217033a296c6678a1d15220f0c78a840b0192163c1108187083606245798af10c82076c16a8bd2881707943bc93c31192225446088c71ed2179c2e8874320d610b498d9181111e1e5c01e864f08161a944444b97937a26dc4e589c9172e27327a0cec725f11f663ec92ca9d2f29ac5368a5f14de2e5c5234d55a3ee2aea577c7570e862bbc86d4cc789024c7a65bce9714cd314e4f892e3148d2d160b98b44981b19f41414c0993624b8c4db4bf38042004c11e8241260e03c436e82ea95f717142da84b305ce12c250dcafb143632ac1518d5497bb0d144c7428397e62f741418ffe97e72f74663827f19a12f7666e82831bb92f362518c08975f418c537413d80ee04f2513c7570eee1d0c90a817c94372bec14b8295196d1eae088924f222609748fd4393872606245ef858f065247b45ee80bf069a1eac1388ad28f730d543dc835087730ee45d791a9200226ac16890510456) (q (ReplayFast.packedGroup 6 0x30cc50b8a78836729cc0d985830c022344441822587020f7a0d9c1b3150227cc8f488c7206e3da4538900714fe17443f98f8b14f61cf418d41b380aa06cc524822524e627ca112c5830c0223147be80551f6643f453841b38bee015421381b321ea29fa0d9ca731d0e29c406fc055129a2524801405581be29f402a81b3018e29cc117833514f6173460192931502243453841b3844a2a040d991f100a9089606f8a7d1376089452480c714e60ecc9d5854b13e64e3c52e904714ea13ac6b693c0844b1d5c0d980df14fa160402a8949018e3dd45398a71076224347e685cf14fe0e6c53b41b381be29f41db822501be29f44dd81b314ee13a42c0926711a2220c46287cf150235b4538839314920ecc7a987b5271e42aa1c9d30900a9089606f83d900aa29fc3f182250916486c52441b381be29f402a89bb03660e4c53a84eb09e6366a1c9c0df07b2015451d82250bc61b6427742258e021f8a0d9c0df076e29f206fc1b314e61f8406f41b380aa06cc5248225150241a499b860b0f9508961128a71076203e607c87de844b06cc524929300a906ce06f82250fbd03e67ef81f881bf26ec02a870509fa037c27b8eab14ee29d453d84e708063e44741405587261f7c02a8a7301f229241dc8a810cda164c5cf83b91502015453989bb01f2292453c83930fbe29dc9b081b28773015453989bb01f2292453c80fd07261f7c1d981f90eae4784479837f21f229c2112c1f90baa1d0c7ae937e81f30894540839301f208644f9805514e61f7c43681f8844b0e4c07c821913e6015453989bb044a29d43ea8bf6844b07e43ef8079207206ce79d8a7081f301541c98a79137606cc7d78a730fbe1f5454081f901f229dc8c393910abe27cc7d88079207229c20d9ca7907263ebc02a8a730fbe1f1c9368a8114f647e453b80f98eae1d0c7b28bc7036629c202ac39300aa087c9df4055872629e44dd80551f5e29242aa8bd113e501564dd83d90726089402a80f8872729f41c983b7818e29ca1c9c9bb14fa29e427191e9118a3df41db8a810726312c538439394f226ec53e83931492138c8f488d11032404c07b83b914ea3c3487c43b9834a0f6462b894d129222421dbc9bb14f229f41c98a4907b225344a483b70dce41e490d91c501ee08cc3c09045112229fc52e8a750ba2239a1dbc3d914f226ec53e839314921c0c90d8233208a2dec7164393925e36b46d386e715020ebc9be8a70871b35041048e5c870b01e472884eb23fd0cd62fa851b14fa25344a480c7046614e40cc8a7f0ba24f0c4638f6906361cf43a887491f1629c40f583c906523fe4771431b871206242c7920f1f420d543dc8c2b1de109c616c8e9e83f329ec02a81f904e208744dd42719dba145402a89ba83f329ec0fc91ab0b3e29ca0fcca4914f601540fc8a73177a26ea0fcca7b00aa1f7c4dd822313e64c8453881871fd62a020c3d3632622246c39e8fb517163caa02ac1871492015410c8faf087a17640cc8fe30b164e440bec18903f10156093858b0bb209c47d7831b14e60cd44f9894d14ea0e0499f8a811fe629c49a983d120263e340ef8a5d02fa047c02a82f7240d0cd618d82711f5e049c114431b84e23ebc0c385d9043e3f2c56c4271830e09c418d83c514910c6e4f9858b0bb229cc29a8a5d04e20e042c585d90faa183426b8387242d09c65408187149227cc2c585d91a7229cc1c0853514ba3fcc9e04187863629cc0c3831b14e61f7c5408757247627cc0c8890514e209c452e90970b4629d2138c94d129209c2192cf3b15010c6e18d87df09160f640f9812704522a041c4876107a6067420c8376863707cc09387df0f2a4d8c1d9891b123e24847da883511064e3c52e831b064a471c5388189072a42bc7ab887712662e1c0c780f7063e29e49558b7122aa3bc2192c7df26c60ecc4908883233d0c6e1d98191253246ba12ac45508c615ca115c27706e9088698280be818f0e1450c80c7005629fa063d1cd018e032411087430aee0c947484221818e03243a1802b076e0e148128f8d018e03242bb85d11d22231c75a935305ee0ca46428f6904421e5447b8b8302e61f743148adb15a605648ee8513183a2b52110c0c7005608841ec863301f22efa110c5f7070a088411583bf0bee08841158ffd070a0cd2110d1cd033a031c0648743018e032474888c71ed215dc3ca88f702e60c6c1c283e8818f0e1411091cd1de6095401585d1018d09561108385076e1c1c8124221870a00ac11091cd071a0ef44a4894d150216043ab93c3118a23247be88c11f5a2d54885832b0dce095485e4221870a17440158a5d071a18cc11089bb150227cc2c08077070620942fe8b8f14ea23240b9858d118215643dc438d8ba21e5401585f7239a031c1c2802b076e0e4c2fc42218fae088219ac5f7045610b41f583ad0da90c964638f69063730747588a9084371ddc2a141f788221414238418b868620820becee50a6d03a62b68376818f29c452488ff150100ae06383f3239a2b1c015821b14ae0cd454683b91469031e015821b018e00ac8f5838d151e29640f28385239a2b243ab83b50fb203a450140c78056049c1c283d90ba20e348e683b90b021e5c9e188c511923df446080c70eae43d488583ad0dce1e34769818b111220941c191b102fa1dc43a0873f01921a2c1dd81f71276) (ReplayFast.packedGroup 6 0x15249ed30300a924ee8d180548fe31fc402a4937a2be0152176c2ed00a91b3e3678054926736e402a492f97f20152376c6ed00a924b660d8054924f364402a4907a7120152340c68100a919063208054920b3e3c02a48fda68201521b7c36f00a923ce66f80548c7718ec02a48e79916015245dcc2d00a90c8619080548dd71bac02a48b395d601522fdc5fb00a9224658880548da31b4402a488f98fa0152444cc8f00a921f69878054897312e402a485997ae01522a1c54300a9212e86080549083419c02a4821a5b601523efc98100a91f7699a80548fb3374402a47d7a66201523e5d2cd00a91f265be805487e70fcc02a47c7a3c601521f5c3eb00a91ee65d580548f6b484c02a42e785ce0152128c25100a9096612c805485c30b8402a42e585ca0152076c0ed00a90b8e171805485ab0b5402a42d785ae0152169c2d300a903960728054849f093c02a46cb8d96015236ec6dd00a90bce17980548dc71b8c02a425384a6015236bc6d700a9097612e805484b7096c02a42e985d20152070c0e100a9039e07380548dcb1b9402a40eb81d6015239fc73f00a91eae1bf83dc8f3f287402a420f83320e5443481d9041e05fc84f8797a2d600a23c6c84921011dee127838706991d060868b9a8d6f210474742718d6e0e2a00ac01504e116ae00a85aa8e7f005479a411d802a0472383c0151f7d1bd600a8c228db7005490f46d5802a3f720d3c015034d078e00a81e288f3005423c46a1802a1a82367c015181d1b3600a913e8d8f005436344f1802a13c2364c015225d1aee00a912c84f7005413d46ad802a3e0a343c0151f011a0600a887c8c83005477341df802a077a31fc01515f918ee00a8c808c67005463a462b802a302a190c0150641180600a8b188bf7005456f45f9802a400a2f8c0150d91179e00a86f48b470054425459f802a45622ccc0150f9115de00a8cca8acf005474c4543802a3c52295c015210513be00a924c89ab0054774442d802a4dc220cc01521b90ffe00a8d0e8187005406143fd802a1aea1fdc01519750fd600a86cc87e7005436743eb802a444a1f4c0151d510f7e00a8b72878b005478943bf802a422a1dec0151fc10eee00a9014877300547ec43b7802a3e9a1dac0151d810e4e00a8906871700543204029802a00a219ac383144d0c6e8f08aa885e3175460c42eb8cba008a168c2d100a9092e3438374844f0bdc0ab42258db601520bad21100a903be45d8054810b090412183ad07420ec44a8402ba60e0152013c2eb00a9008e2d99240803b005412091d4802b0ff407788cb002a008c0ba808501de0ffc01383fd003a08940158567165a44ca015c225002a008c0ba8bcb01e203bc042936b0bc217c40158d910e0a18fc90984d5260208bc17d82270f3a368a113c08502ea0fec0f8834513ba2562112c015004605d45e580f100aa1b6c177417592de2c2419280ef002a0ffc00e8927044a25ac2c085d102ea089c4aa890d1d6225cc5d4824b125a08cc1784227864a25620bac0ef25fe03bc0ba8c61044a0c94584822f12b2122c49e4175844a0c943f18b09124e03bc00a83ff003a24b411990e701520c6a042c225010a089c4b0863f02ea0c941fe80ef11961c141ff90e7072618ec3158753066a0e2c3f1439382ea25ba1c5c96b0716160458f84d70bf6231c7b493730726383c9be899287274df44c8438b82ea17342e889ae810b05d400a8027004600744b7874301090cd61178dc6864b00ac02a4175844a05d41928015004e008c00e8973010a24f44b580c7066a249c4ac80751eee1b9c58f814d09a90cd62e688ff1d22255446880c7110625641d9938f16c5089607784fd044905d68f5832501de0cd44b585dd022a05d4493897312b225543ab83b11896246c49088c111064e3c02a8945071622cc496438b9c063eda19ac325002a009c011801d12e602142e68959121a40ac4aa43258f024e8c077431ba62e2572178c0a922ce2572177c2ef00a9089e07784f3044b1c1458f41f985e201520d9c4830d5a12c20d6c3c71f1903e62c1807909d6394446488c1112a3ed40d691b081bf0ed44f590fc80ab037c07c8a7300aa29241d983af03662a0202ac0551f66015407c8a7301be29c41d88a8102261c0c83c41b39fd629c206fc0df01f303e40638a7c81f301548f58a7f177a089c3f0915b14f63ebc1fa8a770e860dec1c58ae081bf015453980df14fa1f7c07c81f90a2a06cc54091e107020dfc4f98a5d044614aa0d9c0550a2a1f5473740f994e6037c53e80f914e206cc5248055257627cc3ef81f91f760c920d9d26900a903e606f8a7d00aa06cc524821d022a3ebc53c84d914ee446407c8a80836729cc02a92bb264227ca06fc5f714e601540d98a71063629fc19a82251492037c213422580aa49cc54089f315ca089219ac1b314e20c6c8048a7e863706cc53885f700aa43d4540901f149240dc21341b3836629cc18d89f3066a29241c9839b14fe0edc54088ff0b9a14e453d43b780aa290c5a58faa8737174442c4393833a01541bd837f14ba027c46b8a7b0b9a24349e28a80866b49cc02a431b8366135c2fb8a7300aa06a41c0842714920c6c9d98a7e8637160402a894d129241c4540862321fa3dfc59f91b1123a172c2cc85cf0b9a1a2c39e88a714ee29ec36c90191f3a1ea43738a750f3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86405483ad015e094476382f30d7e13fc17841f58a3204dc27e870501d21e6c3f087db09a2122426984370ade156c4a391b31ef63b3c12084350a4e07d452d8a5114aa3d945218a3d14960c9c52341f58a4e3b3c38280e91ef613f48d9894709a610dc26884890f361f6c09b8519086a11ec214831b04460f8c20586fd13f228140fa89fe88171bf44fd431b8e0a03a44a38ecf1ef613f48d984d3086e1344244879b0fb61f8409b8519086a149c683918900e611ec214856f0ab609043708ab5155e0ecc205831b06fe07945328327150d1b863708aab154a3d941688a848dc31b844e68ac309ce16142018f6311851b8627f81f5138d149e0748f7b0e0a251c09b8ecf09fa46cc269843709a212243cd87db0a3210d48788ab3155224c429382231396139c72f452794b20f8c2934435848210d2293c6fd1405146609b84fd0e0a03a43cd87e10fb646cc268847b0b62134c21b84290ab6251c7bd8ecf152a2a7c5498a9d0eae149c52681f51532259c78d89f7253a4e1454141f58b0a1d5c3bb85eb0bae146446188ad1efa22dc45a81f521b5149e27e8b92886b0eec71b431b8eae1ddc2f690db0dc24d7c48c41379d9e1c14074894709fa134c26891b30f361f6c3f08137043a088c0ac8f7b086e122418d843507c70dfc39583e313f2281450185850d221ddc77643e3905a2aac1f182d115210c6e111821d0636149c395ca5d13dd149e12086fd13f627e45028a0326c6246475a88c30a4e27fa37ed3211eda2a449c28a6e86371f5c18d45278776373a21aca9f149a27dc97182d115050c6e5068aff159a4b8c293413789fa1c14074879b0fc246cc26884890b8a134c2ad89471ef604dc18d84351372428c09882291bb602fa21ac37f08690c6e09b84fd0e0a03a43cd87e1128e3dec18d84348a4f0b445714435937e2a54549867314c10c6e09b84fd0e0a03a43cd87db128e3dec767843506360eb478182d10d0d0c6e5d785270636102c339c07b135910d627e870501d21e6c3ed84d1091216c4269855b128e3b3c21a8673075a3c0c343832907d91a1e5978a4b0e562962339c13709fa1c14074879b0fb63dec76781310a4f27044dc89cd13961614348877711c910d692982d123cd102e69a8ab486370c6c55543279e9208a40dc8869005104de27e870501d2134424484d3086e15b42ad8241026e09ac1c79375002219cc0278028826304c467789af0ee6329209bc4fd0e0a03a43cd87e1236613442e290a3045104c6098813685971d2491640e9848203a417d85fa8243032c120801d07d2262a074c2d1064a1f7409182f705f6045c0908705048203a4165822909fa1b5c34383270a860cb461091c906f10c9e27e84350dfa1a242d8871524010b2e27e86d70d0e149a074c0cb09fa17bc12087230e420bcc3ed83270b26067449580e90596102a293c19d07120dda165c65b059620cc3438f8481d3067499281c501d2433a205cf2b0712452a193c32504520bcc81984fd0e461f6c390832501963b3c76e8c971d1a49949ab92fb0816260419389b51b4a351c2938da8930332b4657827f1955102e2058cb915ae471c5348a5f14da41d481c492b89fa164c8c3860f251e3a342d88f8891d7260454c42f19396273417889c68fbb13f438280cb0cca0bdc17d812104821a1c12c801d07d20cac1bc46658cca26423cdc4d309a2156c80843c5818201a401443a9878a0ea23b9c8eb193109c633b827082f707941ec8e57140207cc3b98ff302f628143a18a3e8ee70f6472b8a010cda1de4495837b06fe27c405d87dd0ee61f7c48489fb0fe6175c4ff879b1ea20eec35f80e1127928fe4ff87d520b51dce76d8bfb1ece1dcc502472b87b21e543bc8ff314b628fc52b858127523d54468873d0e86220c52a83e5274e16cc16e89ef045a36143958387136e0c4c5234a3f9fe6296c3ca8ecf0faa294c6d18e4d147e164c11181cd173e26dc67c8a5109ba39bc2878a4f00f60e3c5234a3f87b2416c1148a4314a928f61bf8c2f14791d0619480548e57292452d872b0b164e52395ca59147e295c0d48a4914b60e046c28387274e291c3a085b30b862094529872b149e39145284a3f8bae174452b8a3f14a1297652d8a4987023fcc3cf8a4a9487296411189ef10da28f69b38a5a947713647414a3587120d32513c2ff02b5287602e8f209067196c48b414190660504054483380be3b122a0cedb118a20cc45392eb0a824e3239cc7390f25286621e80ac942f0edc3e649e38526336a10dca9f153a2a5454d821b152d03ee07d87e2935f04cc0968c9c826304c44d741379a1604ec09b429d9102278c14e8dd493e70a5465e49bb93760c3a4f5c76106f1278e151888093bf0c1488e49d79ae6344c0958d2a93a71b5c7b98542939f1c0c18749bb86ba0c324d9c171005126be4758d0b025234624d5c3c9074d082e20c820a933b0bf435d43f7926e0fda4c9c7e30e45264632f8720930b1a241c54981953a0bc454f497386960d0c863496f868a0cec863496b85a603423bdcf5f170501563bd80548e1b1c3402a43ef87de01524b0cb0300a9142e285805492bb2bec02a45298a5201524acd22b00a925565f980548e0f1c1c02a494d9906015237ac6f500a91cae395805487830f0402a494b979a01524a4cbe300a91b5636a805490e321c402a4945a05e) (ReplayFast.packedGroup 6 0x1f22048c0df0dba2534499812712aa10640fd8509144202448a082ef05fa084a048c6dd1442037c9c88091129a24cc0938955083216440fd85090bde428c1e885c103ce1464058841321d5024649986dd03f6164406f81270a121a74048895504a2081e01483d10dbd07ee06f81270a12081c10486dd126607ec4aa825105b2164434e8091189a00a418282ff09722db419c89de85b3037c09386dd03f625541048203040e142428e82d90c121c8c17f82f1849e009a16cc0df2722049c36e82512242255449985ef10520b64182870f09960bfc162857309720d6c4ef42d981be047c7279391024e1b7412891210a1217bc39082d90d2e4642128c0ed04a10b6636e85090e421a6c093895505b2009c16a856685b30ab418582e1193d07ee06f86dd0406049c2ed85090bde25540fd860d1d421c8c57a87270aae1ad417f8b810de907ee06f850927221b7420a82d904de393c67780df0c4206049c8832f09c22aec0fd936700fa0bc44fe432f81be18849b3818127222aa40fd807d065e27e216cc609024e037c4aa850927221b7420a839d01da0824101820705b20e6409380df040608249c885090dba10544aa843d073a03b42ed848d0bde427c28e85c90906127c23884730ada0fec3f7833312e6431c1a4866e8733037c2ed85090bde0dec28e862b0b9215b424f847085b3049c06f8203041225541ce863b0dba14242e1918b0046188409380df040608249b38181272210544aa82d90c4e16fc10385ef02c2106c31a86b90d664bdc01386ed12de3b0c5b683690732338466b8ceb0ed233dc1ed905287330e9c2408e191c46384c7168e2f216e0e644698b64890304ec14f8e6d183e2b5a20dc6dd0a12008c310812701be080c1049367272210544aa82d90c4e16fc10385ef0f261ce439a8ec313be28821d3ce1b0276485a16cc6dd0a120b643c780230f220fec2098af114410b6649983a7074a2c6c16b82d8882b44547ed42d986620b621cec39d0dba142406f836f04b208f445984831dfe0bbc17f909f0dda25cc88883fa873b037c1b7825b116616f436e8509096a081c2f78eef0b16245c7b882ee86df1b7417942d98a1216441fd841484df049c82c421f8c62189413741fb952e13845494181843e456a06fc0df024e03a45ac83250dba0b64013895503f6176c24088b301da1424294851b0dba3a7433585930bde378c8aa87050ade04741b78181122e0ae415b914e85b3142409385db064d07ee3f087050452325a0a0c4810bb605020d5c7570eee17ac2c381aa81bf0b6409393670c4217dc4cb80df14b6293449c85030b26461c0ce879f14963fcc1d8837b06fe3f7c3218a551266093c36d81890991037e0fd80df01fa4d9c54f8c470f3e2a0a0fdc0df01fa0b649b386210f3e2cbc0fd8a9103ca1de47ab8c43105e0c4c43a8a6f0dba19b41ce41fb965e049c28190db244e311c48f887b12a21b7441a938f03f6297c0f0824f08362ddc38382f281bf0b642858997152e0ecc9b186dd1242220c3cf938f1512299c0f280df0cdb093c16480268a174d9c55e42d98c422aec3108a590a1603f44cb812726ce18845548ac9112e311c114866d13422c9c1e381b9166e24a47c6827505b200a2336cc4707662a3c913887b271e475a285c50b0c422962285c4e126ce142431080fd0a162b2462383b3151e0f1c72c450b81fa188428585db146e4d9c5ad8c470f3e2c9a285c6210a12142c21e8127132e471c4f4450b81fa138421e812700f233bc8cb92b51a79106e1c4824f0835140e33691c688232adc2708aa483ef1de41c091c32072244c09d903c830701c4014407d8bb61884502850b00fa225c0c18ac303ee3fb452193210dd62a420fbc50b140a1bf453741839d4216444b8850303ee3cfc2088be90866060c383407d940a29bc2ed8aab00fa162c29a407d8c42142c5378a05155601f43488cf115862b245378aab140a1d0c03e92fb19ed142e5028a6f0a121aec0578aab0a163aac444450b815e176c36e850b11761f7c30485351ddd1aee1ec85091d42225c37086dd12662a4488a8fdb0d761bac11446bb952225c40f583cd0d751b863108ac9072e1b8450246fd939a01dc3e989cc85e30bc4197c3f7065e0fdc37e8ea1015d077e4de81df138d0cbe3b9837d1fe60cbc3ee89bc865f1dcc49986dd03d61f7449183cd065d1f7603b87d38626335a3b9c94107023fcc52f83cd03d61b74499832f92b223cc20c832f0b3d077e78381de85e3188452e882d0766061c178466d8cda297237ec3f70a121b7488a80a700c24be43bb9149075a4424370c7d50dc20df403986fd15223d2c52d83f7015e273418990391c361fb456146fd8faa1b841be886d105a297437e92b3015e1fb48e946fd8faa1b841be879f1c360c4c37e8a91139a3d2c9598a5a8dfb0df470d8313105a297495991ca8dc329bc1c08ff30f3e297a337cddf1c36390c4f98ce08a4f0da476c451988e611bc819856d1d7d134602f801c886b275c21a8d050272349a21ac1331a59102e4048d731a5604bc65a43e39d4619bc62043278c1a269430942f193e20e04178425184a20bca18dcd731aee12446b842f1975e29a20fad1e10fa622ba09bc3fd0ea2077a074c4fd1d9e1c140748f7b09a613448d989470f36156c2b784370b62171424487db026e46240fa81150426)) (q (ReplayFast.packedGroup 6 0x2aec625902b151104f60ef813d035a069c55b886d13f9079e8a681f8835b02149108219027a077c7eb85cb0b62439c55b840914a504f60428fd70b96143c82180df00aa06b473784dd027a2aba0d6c0851fae488428780df024e0f6402a82291e0216cc1d881ad20522a1a0efc0850a1e410c06f80551566069c55d81ad89ba39ba0d3c085178904a645893d91162227c45688a10806174c9b2812916bd061e2018a3a81bf02143d6818701be385c5fe872a81bf061c4db8085034e26c41c08ff301bd069e2c9905f0cc214940cc8219139617641d681f5138d061e0c38f6d076607cc04285151d56385c4ff805513f60f640d39043262a27e42018e8309b223bc4fe41a793fe3f7c50141879eda0ecc0f980551362270c0d389bd0efe07945fd854d121206b44e589d5030d06b602a89c307b214e47fd89c70bd227120d3cf6d1362164c02a83b3010a2cc40c385d903123f5c4b24187a6de272a0bdcf391b1505963c1852a826f14ac087c3bf0f4d02ee5d8812b104d02c60c883b324ae364a048c26b043e2db42a18253004d021604887db00aa02c4042922d03021cf476e82190176043c0bd917b026e0dfc0b2417d8a861cfa0bdc1890bb2164c8f7416594da4e045234137a1b21eb434387571edd043e1c480b0817702c40b280858162164c3ed83d9010a25b405d81b9026e145495d82230c1e29642da810e826f02c405d87db010a04dc7a18a58826f1f6c04289cb0176024456085d3076604dc55d847d09ba363443d889905a24e3c420824f14d904de05d80e9035902ee1ec87db010a2b042bd80b1012217ac54790d91896246448d891d1136225445380bb139605ec09b8a5903ca43dc2f48c4708f6114455d417b9582174c02a84d709fa143c55d8aa9126211f48798af702524d9209bc0b1033208643ed808512da164c5948389197e4184021817f213d02ee3ed8892810b02c405d80851fbe095a042c3ad010a0e244c440bb81760ecc52a8a3d148e4d4c50440bb81621f6c1ec805521b624844418fdf14aa4aec24589c7271e29a41ca824f0ad60f0438a8ef5265902c6058817d026e02ec9f089ef076605ec0c340bb826e02ec1d881878f3e27d205dc17d016204dc4d880550122436c48c89211ed2220c9c780bb120a1afc4ec41818b16176402a85150e32143c5dd8904826f04dc0be8777229104de05880910f5a0ecc04283b114ba4f840c093e1075a162c2ec851b0bde069409b83811e062a2436784dd14be14d41898077150a48fc28791bb12fa3b7466c8255082e029c7ed875d00322bc43e44181826e26f20bec0b10fb6280c3ed8381273a1f6c8eb83d90fb60e043d6882d14ba4f8413383dd030102c63ed87ad02fa02c4501818714da20b452e81a70f5606020d3ca6d07b24acc133418794060e043d6838726a62a3c625891f106a3e5452e83d11c8102c60be8fdf02fa1f6c3d68ac113fe0e047f9879f016105f61d8818102fa2c920c0c7db0f3e2a3a0bec3b102fa21b44fa417d8a5a05cc1d987db065221b461789ef06f63c1462a40918fb601540488aaf1566341c09e886d13f504f655987430b263f42048c0910a1e3b743ed8055156604f44fd82230432270c52883b326c62484441922d271e29941ca917a827b01543ed8ab312be0e040c38ff314a22a1c09bd013023e046409b40918b1617643ed8055156602442458a51027a27ec1c08ff31eea2a1a09ec48b14a206647f1817c812301542c585d90122259c6bc409180aa2a842c585d913f60e0429a8ff314ca4d4c543407d8e0a1e6a02ac1a700fa01540d4809126ce26fc4f3818118a204f20d3c07d0bb618847f28a9d03be01540f385db1fca01f40d38a990baa06443ab901d0a122a0c19483c707f20fb41c1833510fe37ba0d3c1df03ce01540c887570bb63f9480e807d0b16255c54181a71199079e2ed8fe500fa079c54c93e11499079e2ed8fe500fa18848ef81df0bb63f9403e805503ce3fb452641e783562a4a0efc07d26ce05061928a9e80fb01540d4936703be01f40a08a5d26424d4c54841dfa6ce01541c08757028249ec52e4141a56601540d4809126ce18844e589cd0a060e044368ff303bd01569b3862103ce050402a81f71176280c502821d0e560ecc0bd86eb13e907de0fb80559266079c0a0809126ce18847dc9391136e272c4e683b30eae1ddc4918fdf1ede271c1bf819d031226e402a832b0db507de04889b083cf02442ed85a1146e26c20a0c09113ee3ee44df40df8f3e26f2048c50901223b74310936701be06049c881e7028228b451785d50e8628c43ab8777112e28a48c385750aba1e643489103141905060f38091112e142406f818127222a4c44b812700f2366c65884e102822a5a0f3c091230e157c44b85091dba18849b380df27223ec48d381e7140a27d41d891b883cf366c727841110da07dc54840b195162a444fa838123c1024606f9391012202c4093850903f644d4054805700c6079c13e826f09fe0b8436e848d05b20cbc6988d2f04d234fa197c1331cd6379c70387c51072210c42487f5252e42d216cc05700c61b742468dd71c5637d4134c7c51072210c42487f5252e09a20f3c12703cd09be36e809103f6037c9c881270a12009c12781e7815e09bc6538cd681631b744a6409181be1b744a68ea103f6024438783d10dbe) (q (ReplayFast.packedGroup 6 0x11e220bc2951966372a14ec29d082d14a68a38bac831b0104060818c84230bfc17e82108a3b2c746f24519857602b2285c22d07ee08ca284c7270e4622440fd4503833242a410982f71b2912e63188629077e409a259c55d22dd043e2ee810e87bf196c1ef4105820a00140834497a29a225c7774487944e1c82240c2f702b111ee2b0851f130911463df939888371c14943441799ca31a466044158b9e49aa07cc0f70725031e20a89bd00aa177c2c6858f150a27d40ef8a8d152203e41c080c7150510568f5805507ee292c29c842688230bfc4ce440f816a040215ec08d057910265a88a4c87db027c91843dd8c9e125c3618eeb01b50e9e1ea83a6878b0ee43e643a7834a27aa1d2c0df14dd08c60a68230819b033476b437987d20de21cec23d0482009a1ccc73d0f710dde3e892e486c31f6c3d1434b96ee168a08ec11d18810d2646f89e513c10cfe19f8378866f1e743c9433587120d3a197c7050246134a191c55d0ada11c484c40dd939603744e642d9968613ac5a042cf99ae345c7158e291a66035c71242379baa40d46f9422ba6ce078e06f89cc831b017c01440dd8ba21e7c48689bc81a307943bf88b925a103260468028816f08dc5d08ba709222e8a01ec0c91645003e28d800f0cd6147c01e80b70ea6003c28d914d0cd608f42df80d10dca3de4387832e807b146c007803d016e19ac1a280d1221a103411e851f15e20cba05bc00f0cd6146c8a6823d0a3e2bc4376403d816e03747e4803c81bb02dc2b180dd0b7e16bc3d483250a36003c8a6823d0b7a14842b2845f096e1c1c031837700aa1bb439387c10fc50376007851b0dba453205bc0b70a36003c1a080dd081a443206ec00f059e0b840078557016e146c9468341017e45342d7845d0b7a1c3434a83250a364534335823d0b760154387823317e9034617082e3059d02de28d800f229a02dc11e851f0be2158c2b2822a816f146c007914d047a158c2b2890b06ea02dc05ec2f505dd02de2b1856506ea148413a8706807b146c007914d0b7a16bc4b0400f9872003c1a28341016e312435f825b047a147c01e82a1050e31ac60b867d071602f416a85ba817b0c0c485403d817a093c192800f0696146c01e843d05b2003c1a280b718921afc1ed8c6318be193c06882ef06922e7406e80b505f62eca068cbe505c203441218c290fca2eca068cb85031a2f9205ec00f06820d1432985bf001e0d2c2d787a905c60b9c11e851f0a56013c2b085570cfa02f205bc00f06820d142b1856512160dd405b82f5185102de00783451872312400783410592158c2b2834506ea013c21e823d0ac2155c63782e7016e02f623a846f066e415c2d640b78592158c2b28375121617042de85210d560c0406881e318c62e745c28c73176600e405b829f0bca269c040403d95ae31da007cc39073a0d0c21e823d0a42003c19a8c29221a0c8c1738361073211ac5e48c63176631bc633803d0c9e02f4248919b10ad0e66173823d06462f246318c6b188a2ecc637803d0c8a02f435381ab10ae305c40e85ad0352408a007c00f066b0e64886400f873a155c2b0847108ea003c5ce8669047a0b9c19a439d98ee30e4631910d087a2f248768e01110e214c1ce83a502a62f921d2c23d0a4215842ab836108e10e7611e851b0ac2155c4e3839d08e2319c191813317650e761cc8c29047a15842ab82e704b631bc05e833517660c8c23a439985b2316a1b0c08b07d50d262078b9c866f17042de85210116052c0688028866b1c44197c6950b750b6628285bd0b5e12c417384b285870b0c55084eb13850b0e27484e513810ad66fc830c84e3022c2cb8ebe84df3afc05341838aca1584290818280e3156c2af807084d31c5c17942678e021b1a131c3e920ee00a209bc62f026d05963d281650f4504de31a813683db121c28d858d25be07b43ae86a107f62e2209ec08525da04f2110c3890441005612080148023007c00842578a1a1fc212acf1f0bcd090e0a29324843f08fc1e241fb848209c20fcc4db0d22100c2c091be83ef0f1c52083b5074a40fc19b838a83cf090c399838a83bf1e043e78fce835b015416141ab8516423a0d3c6a50f1502ee26e8403017604d40978c131d5d04a609e80df010a015409484fd01d2069c4ff89fb13f2100c2738d251d06034c9bc81e6834f04a427e80df024e02141ec8055034e06ac0d68ab283570e0406f80e909fa04f4093808507b201540d58aa9035b01f451541ab824e01e42738cff1caa02bc87f82b505d1069e094879501be049c04287ad0a0601f627e812300f904a609e80df00aa069c0d6812903be2a840d58aae83bf077c1c08ff30f3e2a120efc75707023fcc0178b24825327fc4fd89f9080615e409488c2835b069c06f812707b206b411481df03ee2cc48e341f7827a037c02a81f71542155452841f7827a037c042805503ee2cc455441f789ba36ec98b919304c62b746d941df81be06b40d3813d00aa077c0fb89fb13f227d408489ee835b069c09e808500aa06b40ef81f713f627e46698a0283ef037c09e8055070207dc5548ab3151e01e405d83dc83ef0e0409e808500aa4c541b080df070202148e7840300f202ec71a41df93fe44f454541ad879a0ca44ac41a7827a037c02a8aa3156e2ab44fe840309ce01e43ab8381089602c4017891b14a6) (ReplayFast.packedGroup 6 0xee13e8031047a00cc02f8045015600ec060818d1c5603ec738846b006209f401d8e2b018208f40c680fb1ce20b8407140fb806609f402292f900be02ac2ca8c6f18e20a841458e491c160c040e69239232a10bc95a40e3806200cc02292f9047a06340cb805f015616543738c6f18e2197c22d8465241605fc2b9907d22c2008c8bf86bd0e6e0e2a01dc031007639ac690803304fa011402f80ab1c560bbc09c82f71c160a2c73884651cc612d407d403b806609f4018804500be02ac2358e711c560bbc1458560806337ac018803b01c6041c679805f05e609f46378c7112ea39c4142829b020a382a083c2951c55038e01d80311bd600cc71582f31b3e041c705867501c633cc02086f7251e398c2468235197a20e421e884922423ef40b0c1cd1c91038e08380e31c15041e01882f7004d038e1798e2b007637ac4cc8f27020d00ee01880e319e600ec1798161055e00c40718cf300760bcc0b58deb1ce2010401990e1224210f4267416b857605868708ca2807737ac724803b052638aa01dce491bd605846a4803b004e091c01882f70472382a0b0c24d1072009c0718cf3008600c402f82f7003a382c0b0816b1c7a3c3c42382490976186a126c0311c9237ac424802705ee09947054249849237aa123c2471bd508e66f5883910920992071ce2b004e37ac14a8e6b027600c417b8574806337ac69f8e2b01c633cc14a80311cd612fc849886310be20f445e8617255100c669f8e2b01c633cc0978deb052a00c402c82f3047206a403f87fb1076041a11cc4d700660c946cf92750465041e40182351ce2360473140e39bd638ac08380631c1609fc02b8b0f108e20ec07182f3004e03140198d8f046a398a083c0e305e6010401380c51c560e746f58033005205842e58e71052e08e40548d8f0352398c11a8d9f020e070c6a44239852e192c21e845f179e435c73141078076207c41f410588d23922071c2f3004e38ac69f86e7006639ac09984bf01c62e644e240e3818a155a040c43d0ef901be1f189da80d30b4c1f4405d8cb6079a02dce2b1ce20a2c18c40339c56017467980691cc601bc73584430066016c2d0812701c634fc0ac8081020e39ea040ccf300b2398c7358443006639c423987210546020418182f90e061fe472d8e15160e203405c810507660402083c0590e1e39dc25f82df01021fe440087ff101a22f44558865020e42b437884ed063a02e45a683db0baa3852071c06f00ba016c2f3824c80df01a4731805d19e6172c73d8e710e2638ac73b88e11a7e05346cf406987b239c411c804d00ba33cc02d823f0b4238ac151840f00d211043908325060a0c0c17c870306c60d5c72d8393074246f4565406980ba33cc1ec8e711c560a8c02d80e3024e01a4037806d1a7e0a442898ef11bd600c4310429199e631c4148440f80ba33cc1ec823900b6038c0938c71081e01bc0368441052312046f58291004d1206778914d096630da220d0cb0471103e026823f081e009c062802901b23af4264440f809a08fc77880e107d6144c259832b07d23fc439043d98472179c11c865d1cf631bc638805b0b420f64387867d047e0fac0d08f2d06da159c16a830e87b309d402d42df852a37ac17090b31c2908e602e805b0472093624082ee8473038c2898ef105e5017602e81551b3d017602e805b047e038c0938e6b0e4219f49408e6322c6348417982ef092600e4022866505ea0bdc16a838b0f920cac69f872902c2093471e405d80b60be48b182ee80b7038c705805b19e6017473192811ce238ac1458671024e25e42dd41f182a24a84179405d9c1607c4738805b19e638ac02e8d3f028605240a5848705dd017614586490ce2016c679812700ba08e4573884d109e0f6440988bf0d261104735815102aa348403a840e83e3382c09381f11bd638ac13f88db046907c62e58e0b00b633cc07181271c5603ec8b18d2081f70c947358401092600e473d870f1cee18641438e49068e0d1416f8aaf12fa483c29e81f10aca16cc07d461991da0c6400293bb10c50b7e1a3834505be39e202dc05b051238aa02dc12700b61b1471545a181c6049c13e824f1bd60bcc30c8e710d361a742e591371cd6398c32b803f0b4233cc2218d9f028a34fc02c86b68b43093c2d04619849e0bcc8b18618855f0abc705461999e6186469f824f1bd600c4715827d0c4321548644619849e179c17945cb8e3639ea2ddcd3f0292367a2abd1891b3d041618e92b70101038e09380550a1a39ec73580e31bd616ec67980310aae172c2b281a91c56009c14a82910e1e04142f3c1451b3d041673b8d3f00b212fc03f87f90ffe212440688bd10ca321c08286f1063a382c1d985d585ea396a2e5c0e305e5155e07182f303e6038c6f585bb19e600c42868e6b1cf6049c71580270b960a540a28d3f05221c3c73b84bf0c320412148c0311cd639c439084470c960a442ab45cb8a1a41fa2ddc0e30b43458c17940e387ee08f402a884b126e16842dd8e71251a177c2b280e305ba0d0c0c4917f077916ee71580eb05de1434093868b0e420bfc69f8c8d0aad168671580eb05de143473d812719e6477476f856b0e1e0bdc73b85759c163bdc4cc456b851215822b2c3252075158e1358e0a8ac30bdc705455785f2382a296c3d90466002c49a89b688f7158c23d452b87a2)))) (q (q (ReplayFast.packedGroup 6 0x5d43a381530a11036e06d8ac701ba038a079c0db158e038c06e832501b6038c2138ac7158a03cc1908a8c81e70c941d990db12323da40f98ff30fe60dfc5f840db864a038c21381f301b603cc56493c3118e3da43cf8a9107361fcc1bf8ac30b3a29ba079c257044a0e743d1873d01e603ea06dc0e301b6037207dc5f9152103ce29c8ff7121a2b0c1c4819d11ee1dec0b987b115a9038e19281f318f503763ab83b301c603741bf8a6b0b0243d4311899507321daa071c325084e01d41d9868b01c643d4079837f132a39fc12b82250e9e29949cd81cb262a4032079c3250766109c5a680e38d1629ac151869105162a9c28980a10e4a33ec1818cd081bb0ecc59f80e326260372071c7570a8a407406ec79f1519036e19284270766188c3ab858101b62cfc345897a81b7027c1bd8e5d049e2524163868b0ed61cf41b3834e81ab08f412080bc81930e1c1aa40bd8db2009a05ac2e90952009a041c37f070627da037c4390ae601b4344406b83d626aa02dc1b9077901663c48f1080371c0c00d86c6800b265c9b3800480770efc1db87e2807349f4714827f1bd100de0bf859e80671a8c004c651254e1f12001c1b9019100060018033064a26fc00080030066037c00489cc806b17741bb40098faa39ea002c1e3137d00061928d9f1cf600140008e7700661c3c7158e7105460a2c14b800919e6382c2d68dea800b00140018033006a270c4dc89c9006e0b0c26d8595014a47d44e240379cf6000473b87131cd500d6019823280130a8c150816119e500160048005006608cc01a8e2b00660a8c1508cf320e6392201ac003006606a421e89b9014a33cc04187fb1076200c1278dea801339ec00080091ced001673d8003000239dc019800500121a444e0403181ba2722002ce2b1cf6000473b800500131c3c73840059cf6000c0008e770066001469f89c1046608bc4df82091cb61c4c1ed8e6b1c92111c0e68cf2800b03dc1ce8e7b0006000473b8033138208bc4dc825113921c4c73584df191a271470583031a9d000e0008e7700061c4c73d4003800638ac73581391a4204cc69f813b19e601549474003800239dc7158e6b026634fc09d8cf31b3e0c1c72d8325006639ec8398233045e39241ed870f1ce20a8453080a509960cbc16c4001800639ac0048d21000204e47154001800200c470540018012348401a8e2b0632218c43087eb100a2c3c000800501a900c6018800900b100c60048d21000639ac01a80310dce00cc69f80b5097e04b450e8e0b006e33cc7159093102242b201bc23d008a0aac0374009800639ac01a803105c238ac70a80091a7e04cc586400980620b8400186e7001233cc390803100060ae40714009806238ac1708e150d52000c735804b006a04ec18c885f10a61e341668e0b0602087c19591bc8007000c2b1803919e638ac01d812f1a7e367c004832509ae491c01b40099c5600e467982610dce00c401d813500123482001c03919e638ac01d81351a4200c4373805b00060026170830a800700e46798e2b007604bc69f82fb1c2a1aa46cf820900b6382c4cc8847103604d469080c1064a00d40198eb7111a000c00484bd161643bc03580bd1a92090c02a8036817b31bc6388179035206bc1188e490c0e41ea02dc05b064a00d4530405b807233cc715803b025e34fc17b83011cb600d437383db1c920d5c6fb91bd14bd00ee01a803313720c9401d8033137d00ee73d871b1c5600ec72483db1cb600e46798035006200cc73882c5060234fc4708e63017a12940798b0d1c29016617b82ee807700e46798e2b006200ec15b82a91c162664424885f00b500ee01a8033137100e61928031049e0164705803b00be38ac01c8e150d520bbc0188045210e25d421e845f1ce2398c32481aa80b300c411e803905de00ec0c680451c5600d40198c6f18e20aac2d692c908d216540cb84591c9215cc18083691cb60e848de83db15c500ee01c8e150062011401a80331a7e02e41d18e0b05564b24880843d08be39c47318649179e237442985e4807338ac01a803105c2348402c8e0b0cea00ec06d8d3f216a04ac05a8847100a00e206dc03300be03ea02cc03105c234840228e2b006a00cc15592c9220210f422f8e711cc619245e788bf10ce097c17b8d3e807700c41708d211c5600d433a803b062e34fa01dc03b1092217c7158e49006a0bec77d8e5a807738ac33a8fbd1c9100e601880d501b600e424692a11cc500d60188035006645f402c8e4900761b9c4dd4059806200d40258e2b007609f4373803318de31c4150829f050e39c46798e0b05c216b4964830f0b2a067422d836d0ae500d67158031047a00cc177805919e600d472482a1050e39c470585ad0cfa0bd40ce83c30e7d00d6018805919e6011401d8d3f1c56348413e8033068a0cec6a48e3d02c608ec01a812b124a02d478c8807103a1fa481180570352029a07dcef91b3d016601d8d3f1c56348409582ef0062016414f82a3051200b47248e711c16197c33e82f5068a352401d8d3f1a4202d4018823d0dce0c9416882d507160d5c72d8033124a38f411d81630fce203c08081f30692238c7d2403b806200ec67980fb1c5615ac17740fb9c56012c060827d006631bc638829f05460a247248e711c16197c10f867d068a0d941b190d50d3e115c761916101e1) (ReplayFast.packedGroup 6 0x17642c58bbb064a00ac27e8edd0452046c022841903d90a4613f804500561c2c27e805505223b742ec81cd037a070c4b38f2b111645b41a185c5091226ca148c27f008a00ac38586d7022a13f402a8177049e02ac02f83e2822b09fc08a870b09fa0b8c08692e9022e088c15a427f81d20ba208ac325022a385c4774031864a00c44df4267873a12bc015426587d20f0a12fc7c30b31003e28d800f1ddd02ce19280b284af028400d40c9849e032212acced04a311cc00d40a5814a006a124cc31031508ee1928b4684734d9c0da4231846233ba0fad00f0e3233b20dac3e1064a06d411c8b68836b07d40da867d1626421401341b5864a07d40c581b51c5237a41498e4704730e2449a421fa30a2e0433e865f071507d619281f51e3e0f549d3893504ee1e2482486d483eb2da419d83a6836b006c34881b4835b0f2c379418f864a2a5a096c07b031500d612c82f280370c9400d8a4f0476063c01a8aa9035a3b3c5ff893480370c9409681f5003607cc11d822f09162aa2096c1f5003607cc0c787cf025907d60fa8a850476006c55383af006a087c55491a513f1087e01a823b00362a9c554839b0ef20dfc7aa818b0e86067404f88d7154900d6803818e8037063c0fa823b0faa006c70b899a803707d45428005031e3b3c55180550476006c55493611541006e0c78ecf03e6006c01a418f831e2aaa0fac18f04762aac79d81f4831f08e41248aa70bba063c11d8085043d08e611d8239031e3dd45088a4e849b02146d14239831e08ec5548a85076208e47ef808524da2a92123c3c71cb9063e1238a85031e08ec59881f4831f08ec1238a8504922a9c0428aa9078e39741d98a4f00fa063a124c23b0bee08e2123c23b0472091c10c8223138208ec1d88a4f0a9a21d40f2895b0c8e21dc8a28313063e0b240c58ae90ec61d742a182f0848f0c9411d83b1048e04a40428f0120b5091e11c823a84870c9482d423b864a2a4a11cc23903ea2aa45538a850efe0ec411d914913f108ee5428c4b123e3e6429c8e91154908e60fa8aa70ba224345424233878e27720fac1f503e63fac11941f5949e07ac0fa87bb201206b455441f5864a07d452783cd07e2048c0d6902b155108ce19281f5154e2aac52789c1045e4eac2a583b313f24e3c1e3818b071e27720facfb315560c94553895b149e109c1d990f50bf22aa20d6c18f149e06b419281f5126a2aaa0fac325154e17444868e93150906b655385d1033206b45558389121a43d454283ad0afa44220d6caa7035a2a942c7851b033217d44ad8aa30ec20f5476c857716d227041bd838f171a18740c541ad954e1e5429181ad243a2a120d6c74321362a9a0c7c5ef031e293c552823313f2164c10c8199035a125478b88f12436170422841ad833208642c98aab035a07d41d6852484672a940d4823302522aaa119c381203e2a143bc87f311f60dc448889130aa63cc444183811e7a0f9415181b587c2062a0c7c18f0bb227e44ad8a4f043206643308fe316ce06b20c7ca4f031e1f540d6c0851555063e02a82330b161764308821d1382146c55085d7031e243c0d69373150a113c7a28aaa835b162c2ec873d1f36202c0288ef10dae0f020c7c1730702162c2ec851b0bde23047da920523ca2e440da81b10d16062c39e818f00e60e1c5dd81ad0a4e0d3a119ceab09ae0e042c48b871e56100439e866700aa373c7788233118246c412a8aaa84672a8c550847d0bae2274487849926e61afc1768a8483c70c94119418b8472062c537879f14be21cc121823b03c629ac748853914d1090e1928239031629bc3cf8a5f0762078c5358a6d0ba223fc52383d10fc6397211dc23913e20e0411c89f1031629bc3cf8a5f07623d6c0f18a6b0b0608e40c58a6f0f3e297c1d88e91216217f453485cf14ca08ec5318f9d0e7a1d5c602423b83c629ac72884df137216a4533418b864a08e48038a6d0316078c5358e57126a291a0c5d00703c629ac2c08a6d206e0e2452f8eb10e7a1d0c534858f0312483c1a883551bb2062a11cc32514c108c63058cf8843f4ac4936812883c70c940f18a610fb6410c02a8a6314ca161410f8a6f074a1d5c2738e6f09fa299c215847d0fb20894598877506c2297c898873d18961b9c48d89830e3d087e02a8a6503c6410c53189411d4a00d426a86c704ce1cf465b8a6883c708c40f18ecf14cd078e1928a6114da08c410f8a5f00aa1f540f18a651c9a0e044f88bd9270e291c9b089b884630c9410f8a5f14da298453783b10462299c02a83a5010a299472e936107a2291a118c32514c229bc11889b900aa021409e84fd14ca39bc2738a6284630c9453081270749087e1928a611e7629bc10f83b314da01541d28085027a2994531904d09ce299c27e8e6e843f291c1928a611e7629bc80992691e8626e44f8812903c6021409e838113a217642c58f4119d108262018e5e83c70dec1928a610f3e297c9b38ff314dd072e38a8717020906e666b8cf1051633320d7c041008a0bca0d5c0391bea0a5c6e64179864a2b3a0b5c325028a090c437416385ea140a0b0c07b19f104e670884451c1904b61928c7a820f38c409a8d22820b399c67c84431cdd040617c802681f70c9462c40f3864a195206ec0550faa021455a40db832e05fc0ed4075864a038c03a80f301b6093c11287b90f6a)) (q (ReplayFast.packedGroup 6 0x2a3c562831b000a0b7c1d7835b157625b419280f7274e47f42e3878916ee09dc13a83eb02f90c965478f570a820c94559435b822e0d6a1d7c10d159201d4323435ba5ce170c9d3431b958a0ebc0f981271b4e324c1178abb14060c6c5fd8ac907a60e244ee431b90f623149c78e510316372400d42d980fa2aec564913b01bd0a5e16a821085231a5c34d829101b1007e3ae80450032007c19c84f1068e0d1450785c721a90a3e14b828f06b638a2159c19103520b7c0028b490aaa0e040c741b19f6a112c89381b0854b0894127869701ea10b214ec595003509c612d86d7004d05de1c583b502ed067e0c58691033d08463658026833f340450a8df081eb0b5401340ad853a0a9444089e31989016e17980eb004e03148c4821101ea0be4387805b014602b20a1c42d0f71016e10880f50e1e009c17980c501d646241ce82f900b613bc056c9430315016e1ce802705e6031407380f504221c3c17c805b02a2006405685190a120364397873309e103d617980eb04224a0402d928f02a2009c0629189024e0e7416f80f504fa492427782b30036067c5288a57063613946db8d2b131a357a07ac05b05e6054439182df01d60844940868b251e009c062918900e6039c1ce80b305b21cf432d83f10032022c620909901ea1e7459e859704e2050c5f58bef17da124452843f183160b7c17980eb251e054401380c52312039c1ce83eb015a067c7518a5114ae294c18d858109b64bac6a988c905264e9216cc18b05be1a2c075928f02a2462407380b305b20fac0568521033e036422d8ea308da294452b8a5306f6173c26d8f4f07d2261a16cc2df00e600640458c41003603d4844820b14a2295c52985cf10e2296c8688e81231a0b6207ac01b0b0a043411c8a5114ae294c52c920d21a203d2108c2f301d6054401380c52312039c1ce872104220fc2124c2bf0491084620c821087e30bcc0a8805b05be1c84075928f004e03148c4812707e234ac6da8d73191a0be46af43f194ae0bcc0758a5109b6106c529405b85e603ac9478151004e03148c4839d0d022ddc01382f3018a03ac8c4928f02a20e74340817f01ce021c1b8805b02de28d211bc417046d0ca62c0857b157d000e04c800285b70fc452d83b11496295c4b18a590b9a24e41d691770eae15ec7c6832926a60b6c7fc818b0c020dfc37f876304ee2d4c3b8856f1d4d0fc63cf8b2e87cb32a46a184451a8904e609c8cd084971d8c12542a39ade32c41518d9c87c711d400d43db8d2a006a1ecc26b076d0f36135818a826b04d468843cb8a0a006a1deccb11b3a11146cc43b79afe062a1d4c3c502190e9e1a38bdc874b056c21a800487470bec174439b821a368a0abc1570735089e11382f70737326c00242858ce20a1491e41ab83560d521ccc23b04590dde844810c85330ee40864295852a0ddc66b82991bad0dde14f829319850a566708ddf052a386a1b8c19904650db60bf838914720cac982435ba1423822147c2a1051e37d214bce471c360a2c6fe41ab86b60d4a0a1c143033e01042fa80e107d610645998ebe807300e40d58e0883eb354414b8d9c8397072c0fa436999ea39942228e728693333470284451c110c16289801a8467067c3cb41b59dba125a018c42f00350016002803081f71f5c0c54031836a03ec018422b870e062a07dc0fb0f0e0c141159029071208bc119422b836a0c144e480fb139a26c40f193ab1eea26da07dc9bd036a0c144e480fb138e173448689cc81f70c1429c80fa836b0c140da822f136e401c00541b5860a27240da8feb137a08ac4e381df139614b42c08eb10e7a3764907422ba0e23fac4de89c9144a272a07dc9b1070206a41a4822b01f61f3c29643499fe62732198c59100350c9e827801a864b143436e80eb1dfe4e9a074c715004d02de00780b680fb03a403e40a9809a0bca03ec0a900fa009a190c219276100ee192803a81070c94041431d864a142a18bc32511d50c1e1928408860b0c944df421b864a086a178c32513250bb61928e1e85bf0c9421342d9864a281a166c32520a50b261928a1e85870c9464a42c1864a25fa15bc32513d90ad619283f8845f0c9411742af864a255a116c325045908a61928228855b0c9454142ab864a2c82154c325153509fe1928a94843f0c944fb41ed864a2a72086c3250fc504161928a4c81e31f6c04280dd06fe2b249bb8ac2815302a427e807d268902a603e84fd00aa1c1407482ef015240b42178591021a41f2054c0e90e0a08f4054830d055a087a054c05500fa03a4177870509fa08f4025811d003e045c078407d80fa02a438a81ed0e1213f427b801b00aa3aac9bc810483db02a438484fd0b62133421b85dd0e2a07b427b879b1d56052413f829b0386441a14dc2b905760a6c1aa427f89fa02a438a87090f36015494781ed029216c4266843709ee02ac022827e85370aec15c8ed506990a460f3834c80fb0c9427e80a90e2a18342ad807d11960c9a0f6c6150c26156c78e411b847e08f408ac8d90582062a054c4fd01523dac00d8055023604520bbc3310751045608a827e82373bc4676411589fa02a47b5801b0dd233b2054c4fd00aa02a402091d10e16045494788d512aa310208ac143029e46ca054d1d104fe0b8c022870b0dae045427e80550522046c0bb80a9224210dc269411b80aa) (q (ReplayFast.packedGroup 6 0x44c119424b949608240f982458b26122c7f780e28413027c0c58257010e024c0398951151a0e241048029065605fc1a68245049642441b68a8b04c23a441bf869111922144153424b92a2024c0438209005205fc1c4832b06a243542e28521033a02cc12b814902aa053c0e7824b21d205f421d872f2249082612b8093055605240aa814f03862a341698b7505de09c436e90cd150e4f4c272820915150aae0858da301c2056c169871905dd00f601e82ab059a383a221c2df0ae511061128b3c887b095c0ae4439881e00c420b443780ce0014089822c884f109c08b806688670c4c7184127824e4b02055c127015510c6093906e814f049c0534125824e0492117c1271f0d08a6093822e83c7049c0f1415f824e08a2002c15f0009056e0ad800482bb057400243f987f200121fbc3f70009025e04b8004860b0c1400240a381460012045c08b0009095e12b800481d703ac002442f8a1a0012213c4f5000910962808004828f051c002414d829a00120a9c153000905160a2800488471454002414b829600120aac155000905460a88004812b02540024117822e0012089c1130009087610e800481130224002411182220012070c0e10009039e0738004829f053c0024087810e001210ac2150009024e04980048217042c002414982920012068c5ed01a110461208410851b0e1c146425f8f7a097a19bc085021904de39883368177174c05d40258c7204da00ac01500d500460128010840716bc10143df8e620f7a1b0c22506c102ae21e80aa883f10f420f4421887a109220dc43d0841006e23b801a882f11bc00d441388e2006a207c4f90035102622e801a87f7117c00d43f98a0e006a1fbc4fb00350fce230801a812f025c00d43f188aa006a1f7c45300350fae34e801a8147028c00d409d813a006a1e0c41300350ebe34c801a86b7116c00d435988da006a192c46500350c86235801a8117022c00d408f811e006a04dc09b00350c6e2c6801a85bf10cc00d42c58862006a090c75d02410b0e1ce873e851b0f4449d426fa6ba1c6c50d41f18f2a41ac87a8173075a48620b3c0db0051056600d8511000904c6287801a813f027c00240af8eea1ddc3ec80e281431cf43a18af901c5016e1c4904b033a0c3c66782d502fa10b417088e701b21f22006c00d229a014c3358cc9074d00368a180530cd6332400682250f510036778800d047a1e143c183fa801b00348a187b8801b450c11e866b00a63324006805b01421ea41df8685058a0a340c540a1847a0fca02dd14d00a619ac6648ef10142003c006822500b501be098806782b2001202dc98f047a16343d485b9077e10c47928c3702ce016c8218513000a4c940f18c6480b710c461b858d1e4a01bc305815700ce016a037c58d1e4a144c389806f03c6016e177801d02ad0036006805b014314e48a6405b801a011c29c84211f8e02841e0400d844a0b0c023800d0846434c878862d015e0f04013893d011203141fe805a815f011c87880af128a016c0f8814f1db9003605982250586011c231845504de16bc2f085dd19921d3416c82df06b20d4c006805b014d09be02382c3044a118c22a826f1dfa0c6c3a687a90b7e02cc1c3835906a60c8400690a486430bcc0a78ecb00b50c6e3a682d9869e3a241aa426f844a2cf4415874b0a36118c05982c3008e0b7c137808b004e090416c426f808e0fbc1378763077d0b7e05183c085870894778914d047a0b7c161808b1cd20faa16fcef1229a011c3358cc9047a0bbc161808b2286263c16cc2d307750b0e77880470cd63324950914d001e08f494082c30e8a402a161c58d047a1ea42dc83bf049e1d8c13742038b7a003c25841658c621d1c0b242018402080a113c227022909ee7458d03088a3a12101c203040a0e4a139c27f09d20aa2123c4eb09ce2ac211cc21924de0c820f6c189058504f62718d9a81c7091c52282470472296409e81ed0766038c5628085272d038e11c8a5903da04f42d287ad0bee04340714247847229640f68a8f05be4d9c16c4239827a3dd454781ed22a62b241d8822387a2365a0f9c223000904f609e801b0636067411c8ac903da09ec00281f314b20864562810d1ca213ac4688d6d10322a3c80983c901ee3c340c5838f04e64e7c737824725262aea123c00500362b1427581ed1ca2234440c8f0d0316231411c8ac912da12f426385170dce17c431f869b0e3d07ce13d800504722b240f681f3076608bc0428325157603f46238247151d0c9613d81f300fa08ba13dc239159207b418d819d12da088c10a8ac5021a29642a58075076641540c5809f04f504f618d819d04722b240f6896d064a29641d9813d000a088c0508ac5021a152c03a9055031609ee46b8ac116f209ec547413d83da08e41928ac9024e04f4117432586b60c6a11cc31b064a296411c835b92da46d2192c1ed1fd64d9c16f431b83da0d6c1d7831b0452049c192431b875e0d6c50181ed043a404c0f5800501ee0c6c94988f515762b2450181ed00aa04f40948ab30036162c2ec84dd00f22d7c0d888a4875f0d6c1168fb303c50d6e50181ed151e0d6c562822d03c6160c1d78ac921b20ec411d83d103c217145628c5d07ee4b8451943af86b64e84116435b951e07b49b38ac9010a04a41d88f0104850c9606f8f3b15910c6e1be8fe685bf) (ReplayFast.packedGroup 6 0x6dc05980072416007c161417182fe065c0ec40bd9d7e286202ec1b700ba02e638d8da280bb06dc1c4833b068a01141a390bb04fa0b8432f8241000e0e9402f84d10196286400f81a102e20d641ad81fb0b6a422405e860f05e1001e0db827d0cfa017432f80b9008a018c003835706ba0e240ca919d014e0b8417b830502b5001e0db805d0172001c0d8c67d008a08fc17090bb05ea0b4c13282c2800f06dc02e81b1000e35aa0d8c67d047e0cb419583670da902e66b781f105ee06c41ab80b883e335bc02e815705c235ac658829f1b0a0d5c00341c98f3e00b20acc041033a0fa405380e080bb35bc02e815906ae07e20acc1b70cfa01740138659047e08441c58159065a001a0accd690526353202ec1b705ee017413483a480bb0bdc02e826f03bd017613a823f05aa0be417a80c505ee01043e483e9036e19f411f827d0392196c02e8567233a05641b941c981b20d5c1a981c9143205661ac835b02b1077e205815c836f35bc0fa81918322077c0db81f105c607e20f8c1b703be06440f882e103f30d740ca41f1836e0bbc6888d9d1ade0be417b87211a5204ac3488304836f06dc6b741df9ade06441ab81b79aba0a2c6ce41a7886a1c6468a4191834e35ba081c3c7005902e6658829f1b09001e0ca8301060635bc1ae8d7d1b0a34a40d38da1053e02e435488451962215c42d885d10d6204c43c800705de064468840079b4242546cd84bf02661bbc081861f000d06c61808194834f36141508d9c832b1d9c1d0802c832304ac38b815a82b32f9c5f29194827b0f2c094c6dd0e41032636e8efe818f04c419340bd8ec217cc131402d817a0ab409e8387005a2a342c18381018e038c2e893a9119223047da81290e7a05640398b8f02e603220acc7d7027904a61c08f4d0eda3cf434580731e11031e01682ad070202f409e838702522a342c189510352093c3da80c70bfa231c4648eb5118205645458c8507220cac5438b170f4221f42ac8a9082b302f40168a8d0b060ab41c080c70bfa23147be813d044a254459e81df0eea2a4487d83ad0bf5031e09e824f0f6a04a405e8a8d005a173c2e68a871516031c075874f279e10041c2413d825202f41568a8d005a06a40c5813d15224eac4128a4b0ba2173411d80e31516171c220413d805a04a405e8a8d104a02f454685d10b9e17340718a8714462a2a094c0bd151a00b409484d721622314450840f15120f2c543847d0b9e231c0d4830503c604f41d681591b46322478b871303c203dc90d8e95098a2a443d784c0827b02f4546802d0252103c54481a9060a078c6d38223149504a615680bd151a00b409480f7027a292c0c8815903fa3b6c4628e911b122a2c07181df1655056652580bd055a2a3401681a9075a092c79b8158827b02f4546802d0352044c09181e3027a2a220acd1f301c504a60ca80bd151a00b40d4812903c6138c78b9173149504a605e8951005a06a4094822d034a0f4409f843701ce0e4c16f92b8827f025c0458392825302f4156802d151a160c78b815d149601cc051819103160df43fb81b70ba2208c07183ad1e6e092a07cc1591db902f605e93671522021415640bd80fa2a2407c8eab026210ac01680bd00f206a4121858b0bb2015454384dd08fa4d9c54880af0eae0ab41c08535226206c40c586e7114a0f4459d40f9a6ce2a4401681a902520ab205ed3671522037c1564099822e098201ec063015500b601e8a8d005a4d9c548402d855a27d401e8a8d005a292c10c824c805b27d401e8a8d0f5a1d5c0168b2f0132062c05e80a500aa01f40578a8715124db43d940bd93ea00f4546802d0f5a2cbc04c818b0eae164c122937513ea00f4546802d00aa01f40578a8715121ecc07e891d114e09ac5af83eb18f102663ab938f10f602bc48a403d93ea0ab4016803d01821f5c545818b06260dfc2db403d92a200f404c8a8b017a0f540ce86ad274e073466781a6817b0264545803d12a22a4435681cd0a72038c44290490e7a0b7491285b50b45026601e82ad0b02254474888c911820264548838920921d5c0ce83d1184e062c1bf91b10ee21cf434888e70143023c5b54099805a00f41568e9111a22064464889511820674039895107aa026454380a118064114544818b09c60c4c768813f011e026c07c40998ec200f44a88c03208a2a240c581f9013618ca01ec03d0bee292c0168229200e038c24582ac807b0e2401685f7045242445458e9111a2220c01e818b055a0b6c9c7403d8bee292c016822915224244545819d12a20234052809904d613ac1b68029017a038c086848b0e86119c0f88dc7007a1b9c76a892c817b3a444638eb5049e0b4c1c880bd150d0a8e75f857301560fc2130c03107ee134a125c2c91495082618282508183163c6bc402d84120304016821514962a34156824b15222d341bf80fa849706744a883d3208a062c1c48f470786333c19586d505290656544803125ad00b60168a4b0327044c78b402d84120304546802d0326135c26d815d022e2a220c9cda31b361c6c15183d9031500b610480c1151a32c44a9894f150e03ac0ab8427000a344407b8a8909ae0fe401692890afe10ac462899f11423a6c4d48193032a11fc7b040c1884607cc2c9820912a200140ae80c101ce04445ab802884130ab4043809312a208240f9824b0332))))) (q (q (q (ReplayFast.packedGroup 6 0x6240504077849e06dc047914d001a19ac02990cd055a0302006c08f229a19ac02990cd049e00340c580830192078c2ec83a70196182c0b380cd02e2087c03b8ce1014e37fc145923e82e3182c127818b062638720b3c7d500fa04f406e808509ba2af209ec27f09ba063a066ce53064a338491f80770626087a065d14d0bb219ac02991748193093c047800d00ca45343358053219a0c6c2ec8611030206d2006c08f0cd6014c866800d049e062c06480cb019a043418280f902260f5c3818b61139e347c17081b10e4103e61168006819b19ac029824f011e453486680c90f3e032c016818b010603e410e80cd1fe61f5437d872a819b00b410f810525c61f540a040cb8316020c72640c9849e062c003808f229a0e9c2da8347068a3cac1cc408f80aa003e007831d049e06da032c24d0315003e11e80cb00ca023c12b8055049e003c383818b20920332007c0cb00ca0c9412b83fb00aa1154335805307ee093c059800f047a1b7406484b72282120c242833f1d72065c199834305460e2c81383b90cfe043438e40cd8452001a032c4550cd6014c21082dd0e7a093c1fb8451031214e402a80cb00e61e7c01680b3001e10040c580e30d22019407580cd027a05c424286dd085e12da09ec6910b0a01cc8928429089a225476688c912024f0c3b6837f055103362c2875522ca1dac10a88f91202240c76d8ecd1f3211349e1855105523d9c52b4065831619ac02984210d2216141fb84510166003c0558ebf00be01943aa876b1202240c7668f992082394455c8cc708a5032e02a84550cd6014c1fb80b3001e08f436e816701961084228844f01b61c1c01480cd05dd032e0b380cb00a61b7433583f70166003c11e83cb027a1c3c213801b05de15bc16f80eb1cc207741008228827b0f2c0b380cb049e014c36e8455016619ac007823d027a0f6c0ea914105c2030c0ca8f2c83ab02cc335800f047a39842e482ef00de120c17d83f50751059e06580530cd60fdc11e844b03aa10840b3813d07b600ea0b3c0530dba0f2c77f82e10cd60fdc3cf823d0f7a1c3c3598205044604dc25c86f48197014c36e84550cd60fdc11e81670b8e112c0ea84210796032c39386cd040907560c4845103aa076c0cc82288197014c335823d0e4612941e584f305de085c21080cb089e098c7258028840b171c02986dd08aa19ac1fb879f0166003c11e86b304be1ce497e87931d720b7439a8421079609943838efe82cf014c36e84550cd60fdc3cf802d0166003c11e81670e46109c17780eb018639840ee8229040a1d9419d92be884f0b84213416780a61b7433583f70166003c11e84a507960bbc21080cd08a2113c0b34457868e1cea22ac5b3094212b425585db0bbe178c22a82ef193e4a3439082ff09fd11563358053084208f412b82ef00de0bfc391810d05f61f3436883b888a70aa41bf8e4c82e319ac02983f702e219ac02983f7047a00a40cd81dd067e10842288fd283bb075c1a281dc88a30d1c1a28fa0889f014c33583f703360b740c4834703b5112e075842f01910cc614e83310459111e17d90a883630bdc0d8806e814f018c05344458d2203c4472814087bb00046848d3b0d460f721f1c4310e360f8a221c0cf0d5e0bba220c25305e510d632f8268884f0bfc03744118822091420bc2291b35102e16a86bc848b138412243f983c6366a1fbc29d0b1e10821f6c43b0ae50f7e0f1813487b301ec3488cf0878f012c5ca43c3872a0f0a19fc09b067d0f0e0528f088457001c11540c78bba1f6c06343a3849e0e5442c932d058e0bcc01380c507d90e862ee87db044a0d840b286d3054a2c021cfc18124d90e4e2ec8331182a14dc3a48751052e0e2c16283db082d01a6034830c806b039c01a4021873a108c1b087db00421c8c1ef87d8870b1f5c0db437d814606da1b6c0e700090cfe0478028864f1894314817c8043177411281650da62c02009c02100262e54015432185a200b2012c7db00490bc6146818a804b17743dc86d3044a00941ce842d0ec6333c13b833e83e31f6c21181f08143066414e80bf20920f4404d80a085b7027c0db42cd8a4216f42e0896b00510b0e0cc9183053a0b0c5ab81d7030a2e5484f8156858706648c1829d0136023c5ca8479046600a41d1896f02e10ab61148256855716c42e187a8854f427c3e442a1872a093c642839f02e90a7e47f81c885274d4c016426f800e062c1e985fa84cb066c22141ed984e07b2131c1890862177c7f48c070686252a130d02b00590176039809f224a01740c5424d83c6001a125c1c503c509162758ab884470b1400d42118946433209acd6f026a32c208ec705023907f62af856f082d07e6051800483eb09fc26c818e83e3177430941d9804e12bc17441b78316001e6b7805d000e0a246ae405d996209f402e8007036e368c38a870f05de0634651830c832b0e7401d86bd0dea0ee439784b9021906360db805d0e2a0bbc1ce870f000e0c341b6818c80bb017465880071aba0a246b7405d80ba001c85c4061818a2e5202ec00700ba06540308bd517b60a1c5f0419580ba09f40db82e1008a001c1ac81950e360e9402f84d106da28620cac0071b0501860db80b3008a09f432f819500c206740ec4061836e09f450c806103b3482c8ce4195836e01141708321074a134485d82410342) (ReplayFast.packedGroup 6 0x13cc02a87130362001a02fc04701da01dc02f80ab0795011e03b809d0dc6041c1e584350882062c03d82f305de097417b80470371041e04e86e305e6041c04e82530316097432f807700aa0f2c0f18b15007a07341474107813a094c0c5865f032102760838077013a04d4095805f1b4601dc38c84f305de0b4c092412b820e01dc6948d6f0256344204ec1ad06dd026e04d809d00c906b6015810700aa014403b86dd0b360bbc16981ad008a0f7c2238b14835b0ffc105410780aa041c38d86dd05de0b4c368802b05e601448918077045206b4813888f085a0d1c127897304f20706147818a835b01540838077045206b41eb82c0835b014402a81070da200ac38986dd22460f14160410780ee08a402886dd05de166c1e581e303823c8c08f82ff0e3e041c67c819f0359070611483ad034d06c603d81e30d220564189837f19ba073471041ad835e02aa0d3ce311a4604ac1c641a19d7e02aa0cfc2b905e505660c782a9035a20c206bce3b1c6a346c06b8cdc80ef10bc03b40938126025407c818a82431b7403640eb81f208b40fc818a81d30b5c01640778dba01da054c29d04ae104a052c3d10621010e1aa804305b23b241fe407781d601b60d884b480c31b74391404d9d7e284c033404780be02aa00dc051001a0184026801b008e081446c401b809a006c13b876300a21c840cf8689058a1b74866401b801a0134030801b1862236413e8051033e0a5c036851f014a0ba403b831100be048203bc00d009a018461888d9062a0144390819f0dba3bf48668076814b003402680611862236418a80510e42067c257840d05ca4334185807786360fc41af406d871600ac8b883891945006e028819f001a0a5c11f838b009a1c8439282250eba006c2f785f30219006e028804d0e421b7400d819f1dfa433418d800d052e08fc1c5851f00c215cc1f890e4803701440cf8efd219a0c6c006823f009a018413e856f00da006c1b5815903420ba426887c8809b0184028819f001a0a5c03b804d014a4a0477e90cd0a3602a40d3823f0ace07041b183e9102a0b4c07441c18a3609f40598f2c834f0fbc1f9800d052e2d741418715073a009c1c5803b05a60fa42b982990e5e33243d44195846e3382054c04d00a2067c05290cd07b50296026807700c209f4028819f001a02948ce84210cfa19e44bb86dd0a360bcc07580b3048a01ec1268de119de0fdc0e082a2814b00340ec8267009a01dc0308051033e0a5c1f9832507de02941ed838b0dba0bcc39180eb093e12b401d824d018602a42fa8b5d05ee077a054c5730b920a643979088814b147c1ed838a809b0184028800d009a011c10282f30e2a0a0a03bc05500ee0184028819f001a02941ed871501524332052d281181901de006805100c209f40cf8b4f00aa01dc7558efd040a0a0a03bc06104fa01440cf919d07de0fcc006807700aa0a5c1c58b4f0e2a0bcc01390c305a60a5428f85ef0e923cac1fe833d04ea0d7c2b393ca80ef09041ce81950e2a3aaa030c00d052e0f34030830b0622062c03b80a50fad007684f801d022208a45ca8134814b011c94682bb09a20364299829080ef062c1e6806106160b4c41083110e5a01440cf800d052e1c8423d811505ca011c02f8077044a1b747e390cd06360fc405280a3034e07742b482990bb2183c03e815f0402110c79785c883bb1a24090838a834f0ee434481b480ef0144392406187a20f34028819f001a01840ca82fb031601dc023928d08423bf439080a5014612bc0af83a480ef00340ca82fb00a204540d380772185069e028800d05e605bc1744061879a0144006818b00c2069c0ec82fb00ee01ba0d3c00d00c20454028819f03ba0bec0d3806e83bb04540cf82e9034f013486683ea82df0b9417d806e80c301440cf800d008e018417982e905f605bc86681dd014a057c0d3416f801a0dbc030c051033e003414b806103b212bc1688721057605bc297853106a905be15d80e501d6099c023851b0ace13c40b782150e0e023475f815f17cd085600890d480c3011c028819f219a4a3c05180610619077e11481de840b013402382e905ee01ba0eec0a300cd075608c82d3061d06d61dc8a16833f198c6c340cd9eea00b2028c05107f610240069369019a062a0cac027081a0ba2066c00d00a20fec20490e480a3003402880cd02a6055417982690e320454135819e819b00344a580cd083e1b5c0ea40cd832a03340288229001a0774026841d0862048c1798719042d065602381dc80a300344a58205001a0144026804703690146028800d032a0754866866706a60d5485f819505e605441ab811484230aa408282b3043d08160068205009a0ba2102c195004d06d6134822680a306d40288195001a077407082f283bb06540ea41b580a206540da81d5801a252c06541b580a2065400681b5094a36040a8841b073a0eec13681b6836b01440ca81b1801a0bca0cac663042105c61648104819b003402a842301961b5c38b90cd009a011c174811505ee2c52065c2f3004e013403040c985f20452060c3df086d029e15484df031d023e093815480ef44d4075405386fe0c4c70d400d811e4534029800d0bb20e9c6ba81891e560b2c03b9281037a10fc11e87630a8642745104077811e4534060800c80a7003403b823d011e19ac02990cd229a)) (q (ReplayFast.packedGroup 6 0x62c29b8083062e2f0c7a5872a803f004436b86cb029e00ac0a4801f00c609dc2a1875d00660114171830f005a0cb4385876480670004008814f0056150c28f86d70d960894007815505d20c8416982f90e4a04342f781f3043a01f430280cf008604dc0f385c902b20d3200fc01102920c2417182488023000c0a782f305de06bc00886ff05fa0be400f82d3038200ac19d817d0eba0de200fc2ef05f206bc179802b0cbe07ec8ce82d30116007c01440118002000c00781550e46053c17986650e42062c17782d305aa02cc94081af005605242b383e9002204340f986090c0a14dc00a80bd01e202dc13f401581160d6c16685728023053c0158567016605243ed904b071619ec33e831107a208b404382cd00b9000e0a781550022000c0cf87208007089400880950112027c0a7802b029209ac862830d045a0b8c35883870492196438a856704860b4c0348003053500460a7801105e61c24576401185721f2a007c14926861c0c0a48155001e06f40e68087039e095c8e283d30ec2170c8468ccf21d210ea007c18b02920026381907926ce03e2001c01122a200a2000c0550002002436e8727000604343818009000204a2004c009002a062c03b805504990026004800f039a368c004800f039a00540c6818a801f01540018033021a003c1eb800100661c5401f8055000604341ce870f002a062c03b8cef00f600e201fc0330e2a0e74007870f00aa000c08680771c9e0f5c122803987b60ebc01d840b036900ce67c8077000239bc09d8e30802b015400a4023843e122c4f7401580ee008c0f1801480470e3c004c00f00aa000403b80090316093402982af0046412409080ed0e0e18cc1e882750cf21d7436a8de080470154154800f00ee138c727818e8013003c02a807707d6002472782448013015403b801503c6003c001800100120aa47138e6f183e0f54086400987d6161434b869b0006038c02a80090d16000441888c711923da446088950046480c0198d6d0fe639bc561870f00764712019c0e314163ac2011c58f1dc1005600780550006368c387921b0219003e00180e300aa000400780768013000c000807700aa0024071800f882e08a4003818b07d613ac1764009813a0004004800f17be482408380810dba008a007c03300aa000c000812100c2003c17081610219003e02a8033002a000403086dd0006009c074800e802b000432f865b0cb2197406c8355004612d402480148067000433b8709073a076417580aa801f043414c80ee80130ebc1ed809d03b9000e02a80010dca01b4072894d01aa01dc0018721268a1be437f842d07ea0efc497802304e210441e0400380060004372806d00aa2d2c05985e301aa01dc004800f049e0b844ae8065040612c40118e9d031614e40d982ab07ea0c4c1948343127e0f6c05382a91532050402f83ad0b9a2f02004c05500021b944a680b30bc601dc07a80090dfe1a5c33c867d07b625dc00d818b00f60914258824d19de37842de803280131b9406a8001007d000e00086e5129a02cc06a8003001203d401c803f87ea0bac1df403980aa000403b86970cf219f41ed8977031601ec122824d19de30fc6f0803383a60682004c00300aa0004372806d129a02cc2f180d500ee003c127895d00ca080c2588023018606cc155842d068e0d0c33c864c80071f2c00086e50e42015406a807703164d1437c86ff07ea0efc011825b04e20f0417c8245189d000600080390315000602a804709520f2c13e805100ee1234127800103c6000c00481e307790026388871b1b86356c0198dc48007011c03b800103c603b40bb84a9049e0f2c13e8051091a049c031805700060aec046810d0e261eb405a8009007e36fc6b0868d1b7900fe347803e816b355c6ac868d1a9500fe01f8235050a210c6b28ad11ac502366d98d671ab6370401f8284800702e415f4001849e02d402384a9073a05dc25380ed00a201dc6038395000608a4000808d0386080414d8163049100061ca824f00020b1a001c395049e02d402384a9073a13cc07680e500ee07e40928205008e0394076817709520e7412780b503f20e540718003011a1de401480d90e7a3d54176412585ee0af40924205858e1c6c93141f987fe11e4107837105ea156c04691788013011c254805100ee12340f18db31b5e1c4c00486a31b6105de127804701aa12a407a87cb0d2e1c6c0a14171872e05c2016c1770059000e001802c83ef0e5c8ed406b80d600b20f5c397060d04de1cb813683bf1d0401641dd83ee00b20ecd029005906e6493802c83634e7c0164015802a00b20d6c959005906461cb82c882f32084016416998c200b20b2d1b7005905861e7802c82b30e5c0b44135a70a00b2095c2b50059041e4d1802c81df3e8c01640ab876a00b2052c78f005902760f5802c80bf0eac016403d879200b2000c0390e221c6c023818b095212341278cf91bda00046088e7c807301dc01c803d07961c6c0b0403d80ee0f641e5403980aa011c01c80e304fa12a41ce80ed00ee093402f83cb007a02ac08f809d0e26029204ec04701da039420c84a9094e03bc0b28f790da6082c58081cf0b55017e0bc800680730f2c02f804704fa03b403b803d00721a2c03984d700ee1c6c27980550866056202fc27d00be011c07684d700ee0b841e5803d061a) (q (ReplayFast.packedGroup 6 0x173c001801501ee00441828257000a034c2ff801109b6173c46288c71142226c9c68eaf08521004054401589b611f42e7800300422eb4463889b002a00b4757849d080600ac0a880390066066478540398006008400a800909b62eb446288c71136173c0168eaf08fa127401581510856228426186a3080e101400881a901fe122c01ac003000e1b0447487f50ffa219c03f8319195d00ce35f839d00062954853858f01ce0384014819b0312075a016c00301a600ae16d8156802b15fc0ad80d3002900860018305087900761828d9a802b2eb44648895118e226c46288a109ca173c23e801122ba127407b86e70d7e05743ac8720802314a45af400f89b6366a004c00303260024001800702550026001800f00220aa4003818b00121094182904504210026000827f0006366c00484e50e020262008c0030faa368a007c00103d604142f6827f000605040b8877f25a224647ac82a9084607c476e80e325862a62001c00303910026000801c8007003c004800308463aac008868b002a016414b86310c7a050c01040098006108c75580110d1608f432f801500b218c43208020800700ac00880030012003414180fa80570044007802b0012003400d8709020100ae33e823f002a18d40a1868b08463aac02c8021843a07cc0718021005605042478a98801f0044387801b001207cc10e87d5001e00ae10e81f301be1cac9908a04804306443958170803f061c54c40118006004200ec27f09b6063a008c011002a008400f811502021c2c17c830300390086008815300a200ac1794011805a000c0a6802102a60054008803320960b02019c2ef001a08241f2871f04f60be406b8139049e32347fa818a805b000c0068254802300543188011001a000c8078208802300340018209047a00b412a8153029a005438982ef0c52004431a82f5036900b6006802c8043003401540158006005408d802115e209c412d80c8804300840018015023600cc390815302fa000c39081530036082413b80108067006c016c2550057082438c900e8043000c00a811b029a05140be86ff003f006c12a4015800202cc00a810b0222045c089814d028a110c015817d0dfe1a5c00d800903e6007c01a80210e4600a43ea86050c1214840fb85c902da482a00fc18b01061afc112871504864ce40164015802a0e743849170802b005412786970d360a5c1c540158006062c00a870f15e209c412d82f905050056000818b00060054059801b0012108c0f980670106038400f867b0cfa060c188830d02de316c39181950c120d7a00fc18b003600240f98083043a108c2a180210e46038c3ea86050c121de400f83af0d06161407881710889007e07187790a861c8c3ea818b0106006c345838b233a0b541c9830d061e1d4c1b383ad13762f0c1a8858902e623947cb8a5a803300ac0be401581ce0964134806e8013000c004830507d60f6c1d78323002a00cc03780e1006a0e7400f8019053a05fc05f40198032081c116401f81c200a416f8275003d00ce01a839d0006042c0888113028a00a4116833102fa0bcc19980db1d72171c22b40158316000c38a8709002a042c0888113028a08b4015817d00660a0c12c8029066605fc110403386020bdc00ec32d0ec9005603782e505ce26ec40a40098006072c001801501ce05141ce800900320074019817f0656088200ec019073a000c00e8033845a0804851401d8cfa05fc0cb801d233a093c48388d705620a94612401d84b6196c8024009873a005407080e7005209d40018015028a039c070839d003a054c08e8033045a00243e3919c8013096c34d865b03160a0c0048377214500ce00089490316467412d83891bc206541bf81f4803f15c4019401d8dfe19ec33e8679003a0c3200ac00300560c9c00a82ef05e6093c8ce867b0cfa19e400f82d3006a0076000801d005200ce0c1807122f21b24116401f8cf219f433d86ff00060bcc127818b0166148400f84d7029a1c6c18883ad07a2148433c867d0cf61a2c1168197037e482c2c7803319fa37ec68e40338002294413f8ab1155e07941bf8ff7174a3d3a00fc2ef0182019c0df82fb2639005600181ca80230b3c1b48349076e0f74646828919e1003e10f814125c60412001c011044a1afc007801f06f607340e48003043a00b44be82430e16006a001c015003e073400882250006003c0a7802b029204340c580f307a2069409f83110d221c2473a4015803e073400180b300221b5c11286bf001e053c015814902aa018c13b836306ca150c28f80150066286402282e905f21c94086807d0c120fb2019c36506c60d740e480b3039a053c015814902aa04fc198803307e215ca019c37b01d625f4016c02d0e560412016c191062e3d2c5e14015a33a025c1ac8014803f004436b86cb0006053c0158149003e1c242b3802d061e0c4416982770a86467404b87c907d20ce41b9402d80221b2c0a7802b0dae007c2b3870900061c54016836b04ee150c8ce851f06b20d6c0598572805b00440018149061a0b8c0c5802d0a3a3882016c2811bba0a1c6e9401f8022000c0a4814f02aa007c01682490dae00ac02282e3001a0c340598af10a3e1d74196930506ea01340ce8a1903f900b608183d1075a004411286bf0006003c0a7815505ea0c0c174801b0e4a04340f986090c0a) (ReplayFast.packedGroup 6 0x1f4002808501ba2af49b0828d14b500760008003003a35ba00cc00300160a4c0c58313000e0064001818b06260004001801d9c62182c0b38e268033000400383210006004c11481e30bea00f40b28169033201ac07b8119157216fc052801913a6205c14e40198002009c1e382ee802b0c84081819d071e003e0d880908017000400185f7000a002c1bd838106fe062c0078ab5140a32444638eb5049e00241c881ed1585003e000800b06fe062c1bd8003001e43d40718225049e0bcc01380c5172a012459a8c0103bd003e1d88292801700040018005001623e44818f7d1f32324455a8c4b0391002e0008019063e16040018005003a46c43b6876f156a1a2c3aa854f09d2173c64888c5118e23244688edb11423da444a8fb5110600847c580e3044a0054005800e802b1db43458f4d0029008608181ac803b0c7c2fb873d003a000c2fb824f03160c4c12683891c350076001834f06a6092c11540198002160400185f7000a006439e801d0d161dc43aa85530a9e1d5c4b88ab509d2324446288c91db622540e48f6714b606941e88021052e445c0c58b05049a0ebc1ed8335065a0e2a010c00512e2000c12c863303c614aa00ec019003a000411e873d000617dc00281c9001a008455a8c9111a2220c0118ac30e86038c112904b2112093c0c5824d271e06741c48b77075a333c36a40238002000c002800d00422ad427485f7004600a42c781e3140a366c6498431269a296a014c53b279e043471f833d1c99008e0008003000a00340108ab5047a17dc18d84390a764f3c7cd8abd009e038c2da936114b60d2c11d40218002000c2fb8d6d121a091c27484e31fee0c6c21c8aac803b006439e85f700062bb40c5824d000e0e2405681c306a900660008581000600148d88f4d0eda1dbc55a868b0eaa153c2748c91118a23244688edb114222547da8883002a00040028ab5000613a464888c9112a231476d89710bee2bb40e4818b1ece3b441268a5b014206143194015800a25c4001800d049e062c1f3938f1da228141d6829d087206741c48abd06e6447c1a080a114b5003e0008003000a2ad48188c908017000418982f3004e062c0628b9500824da2004c3eb07850016000800300263ccc3ea8005045209ba002c009034a0012004c00107ae300c79987d50006004c38185c703d21f342ae856d0eb61d7c00d80190a862e54020804b00920f8c14b81ab0e42196c1c540058002000c00983d71e661f5415b8005030a00da002c7030036000c8038f330faa300c1eb820d056e0024109800501ee002c0e683e10002000c009818b00a6063c13f82a900220282005c00107ae300c79987d50006004c38181db072a002c21883e30ada0b14007400b8002062c1eb8c031e661f5400180130e06002c128832307b6003e01d87cc801709149f540098002073c0e3829d0b1e091421883a3025a33ba002c1191e661f54138800505ee07445b440058002000c009832723120e240b540038002002400180050016007400787d50f9e038c176848b0ba2294400a80f90046062c38c8151127900562c0807304ae027c5d684e5031623241bf8691112a3f0c7a7400f8006368a005c003070900160008009000a003c07b8021158e2ac40158a57076600b40058a0102f6045c55c400b800200d4005802d001200140108ac70056295c1d989691562003c07b8003022e042c0888ab921a200a423e842b16be429c00a88a3114a229c55f86e71136225448e85d30af2100c24c849b08921afc069868b00720cdc38f40358002003c0a5802d000a008455880031b36045c868400b805600840498001005a00240028021158e00ac52b8ab1001e03dc0018035084a051c55c8b5f114e24740058039989606e201ac00306d900b60018305005a025c1b6402d80020c14004800500422b1c0158a57076625a400780f702160444014802d140203e40758d8b03164a3c41b83eb124208243db80338dce006a016c00304ae0a745ab402b8226003a010c00f0012000c0f880df01c6122c0898a5a801f00040028003001e2ad4563842303e201f476e815b01c62af456180d31f3e00b40db400f80063c5c002800901be295c00480df0006001c0c5800f157210940ae8073013e02c4500400f8002002406f8ab10766000c003818b005a136421580150dce366c135800f0a9a1dfc0f2887526b60c3200acfd50f6d003e001813502061c4c6d54005800200240018005156a0054556802b001e2944003818b005a137c31b8e870041003e015800e805b000c18280a302b900ae07b81130002001455a8a51188e072200ac117000210940028ab512be0024001815b02ba010403980070316027c04489fb002a02c45284015834608ca002c003000a109400a815d0047001c6cd818b09ca028a00ac117000b007400285cf0012294c55e801501ee3d4c462926a802b000c00480070316173c47f801509ca18dc010c6e7026900760018192802b0c14001837d02b9001600e8004801f000c78b4005802a03dc001800f02b617dc00280f903160024001893d0e321cac03a8d7a801f005400284db08fa12f42e780090006034c007830502a22eb421588c5118e228444d84c31d5e127420284070d46007401089ef004603fc01a40218bee0acc52e401d8006443c00ac4db0006004400e400589b6)))) (q (q (ReplayFast.packedGroup 5 0x5041578003020a08a447f8007002b00540c5400f80020044006840f001209fc03e82a9175a231c75a80030036038c4618a9900a2003c1149090801f048c007401b8002001400481410eae1c14008800d081e09fc03e82a90b9e15fc157801702d2048c92183ad00b5005e000800904fe0aa42e7800502820a7c082401180020024001827300fa04f2006c00900060034008818f00fa00c41978416802300040018005001209fc23e8011020a03f40068417018e038c2eb81c9002705043ab810502e203442a4853f0a8e07fa008c013047200240028017118a006437380108033000425e814104fe086c8b4877f04c1005e00080090552105413f4011918e006c1e881d503920004450800904fe0aa42e7847d0026003414e8005028217ac15780030efe004407b938d0852130420981e116ee0cfa008c3d121461b7c0f0833f116e33bc5db812f187900360008003001209fc00682a9082e2eb446288a1002e063c23e8c330066004200bc70520c90046000800904fe00341548003082e004c008801901ee2a64007c189214616d49e9400d8002000c009800500120504157827f00fa063c00b87db001a038c00c8a991dba2e1c46781c50376070c084904d0ce60c841d6800f0315006605d8e32802f0004004807d031e09fc0018eab1c7202ec54c401380020014004814104fe000c10f83f900fa02bc0c7847d1b36005c03c842b19de1d5c89886e70036004c755801e8027000c117800902be1f6c302860901c6004c54c8ec7024e047c86240178012000c1fc80c701c6366c0af82af00262a647558393001b0004001801b001a1c2c0654013801200140a08c2f0017002410f838305e1002600b80e30012001c0c5800b049e1ed2005c009000e062c12780010012001c0c58225000605d41698b95035e1f5a004c0010016004c5588005158e000c11481e304c21dfc1d890fd1232248429c887511363ad44418329157e4e3c2e9818b049e0a8400487b50b4e091c2018fc08027000400180130fb6031c0f7801902ea1ed41699189003a0e840c5401d9e52000a00cc0010fb21e0c1b087db044a000c0098669213a043c58087230d2e135c0c5831306fe0d1c91f4017802e00640008003003a0c4c0c580130bf5006600b80190f2a002c0028ac70762043472e40178006005c01083d10451008600b8795000a0e6a00bc001000a000c03e801d002e368c04280dd02ce2af46cd81310176060456140178002000c00e831303160eb43ca8021002e057c3eb87cb11fa070c5c3829a802f00040018219071a069c0978133046239bc02091890262005c04740218006006400e83130316) (ReplayFast.packedGroup 3 0x400482af000e003c008800d000610c416180010006002415780070a56003c008800d0862026c12683df0316012c1f59368800f000400780050012050413f8105002e038c2eb80130552001c07c821b11fe062c373810304d605e2009c001001209fc00b80e30bae003c0c78003020a03f423e8011001a0abc0028131231e229444a801b043e004c00ad0410029006e0008003001209fc007818f020a463c4548819114a22544518f69000a050400b80e30eee175c2c3807915ee47048d0401780120414007818f0006005c0638fef0aaa164c10f400f800601f400781e3269a005a003c001001209fc15485cf000a)) (q (ReplayFast.packedGroup 2 0x324446280190dce078c006843107a20abc0509049030a0a9a005c001000a00240a08757000e086410f8011001a180c303813107a20694157827f004a038c2fd800b031600bc29a8a98800f0004004800f031e00440068005028209fc00380cd1e2e44a43bf80f703c2004c0988b5f114617a41cf8a988027) (q (ReplayFast.packedGroup 1 0x63c008800d000a0504157827f0006001c005810502be08a407e813116be042445288950029002e000800500120044007818f0016001c001827f0552) (ReplayFast.packedGroup 0 0x8009001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33158 : (runProg 6 (evenMask 217) (s33158,get4 s33158 0) p33158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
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
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h94 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z751,(R (R Z4916 u14 14) u78 78),Z751,Z751⟩,⟨Z1731,(R (R Z6314 u30 30) u94 94),Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z7526,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z164,Z3618,Z164,Z164⟩,⟨Z991,(R (R (R Z5101 u14 14) u22 22) u78 78),Z991,Z991⟩,⟨(R u109 Z1918 109),Z6624,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z7821,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3862,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),Z5382,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2085 120),(R Z6877 u64 64),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u120 Z2821 120)⟩,⟨⟨Z489,Z4274,Z489,Z489⟩,⟨(R u60 Z1432 60),Z5990,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7347 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z820,Z5006,Z820,Z820⟩,⟨Z1779,Z6384,Z1779,Z1779⟩,⟨(R u49 Z2499 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z185,Z3680,Z185,Z185⟩,⟨Z1007,(R (R Z5157 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1980,(R Z6730 u64 64),Z1980,Z1980⟩,Z2681⟩,⟨⟨(R u87 Z345 87),Z3886,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1275 u26 26) u27 27),Z5709,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7005 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4582,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1513 u94 94),Z6074,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5049,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R Z6476 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),(R (R Z5181 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2008,Z6783,Z2008,Z2008⟩,(R (R Z2756 u22 22) u56 56)⟩,⟨⟨(R Z379 u16 16),(R (R Z4126 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1341 90),Z5754,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2212 43),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 Z2957 60)⟩,⟨⟨Z599,(R (R Z4759 u14 14) u78 78),Z599,Z599⟩,⟨(R u87 Z1606 87),Z6180,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R (R Z5078 u14 14) u78 78),Z936,Z936⟩,⟨Z1877,(R (R Z6572 u30 30) u94 94),Z1877,Z1877⟩,⟨(R u113 Z2553 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3799,Z276,Z276⟩,⟨Z1127,Z5275,Z1127,Z1127⟩,⟨Z2056,(R (R Z6839 u30 30) u94 94),Z2056,Z2056⟩,Z2778⟩,⟨⟨Z406,(R (R Z4160 u14 14) u78 78),Z406,Z406⟩,⟨(R u91 Z1393 91),Z5806,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2232 107),(R Z7315 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6254 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z7447,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4936,Z758,Z758⟩,⟨Z1746,Z6330,Z1746,Z1746⟩,⟨Z2480,(R (R Z7534 u30 30) u94 94),Z2480,Z2480⟩⟩,⟨⟨Z173,Z3635,Z173,Z173⟩,⟨Z995,(R (R Z5141 u14 14) u78 78),Z995,Z995⟩,⟨(R u109 Z1931 109),Z6658,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R Z7842 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z328,Z3873,Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),Z5392,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2089 120),(R (R Z6892 u30 30) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u90 Z501 90),Z4291,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u91 (R u90 Z1442 90) 91),Z6000,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7355 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z824 u78 78),Z5012,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1784,(R (R Z6414 u30 30) u94 94),Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3688,Z189,Z189⟩,⟨Z1017,(R (R Z5163 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1985,(R Z6747 u64 64),Z1985,Z1985⟩,(R u49 Z2694 49)⟩,⟨⟨Z354,Z4020,Z354,Z354⟩,⟨(R u91 (R u90 Z1281 90) 91),Z5719,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨Z2176,(R (R (R Z7059 u16 16) u30 30) u94 94),Z2176,Z2176⟩,Z2893⟩,⟨⟨Z565,Z4628,Z565,Z565⟩,⟨(R Z1517 u94 94),Z6092,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),(R Z7375 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z905 u22 22) u26 26),(R (R (R Z5058 u14 14) u22 22) u78 78),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1858,(R (R Z6534 u30 30) u94 94),Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3760,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1042,(R (R Z5192 u14 14) u78 78),Z1042,Z1042⟩,⟨Z2021,(R Z6794 u88 88),Z2021,Z2021⟩,(R u120 Z2763 120)⟩,⟨⟨Z384,(R (R (R Z4130 u14 14) u22 22) u78 78),Z384,Z384⟩,⟨(R u90 Z1349 90),Z5763,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2218 43),(R (R Z7261 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2982 90)⟩,⟨⟨Z605,(R (R Z4763 u14 14) u78 78),Z605,Z605⟩,⟨(R u91 Z1610 91),(R (R Z6198 u30 30) u94 94),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2328 109),(R Z7399 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u27 27),(R (R Z5082 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1881,(R (R Z6580 u30 30) u94 94),Z1881,Z1881⟩,⟨(R u113 Z2557 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨(R (R Z1142 u88 88) u94 94),Z5366,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2064,(R Z6847 u64 64),Z2064,Z2064⟩,Z2801⟩,⟨⟨(R u65 Z437 65),(R (R Z4170 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1401 91),Z5842,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2236 107),(R Z7322 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u109 Z659 109),Z4866,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1670,(R Z6264 u16 16),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7456 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,Z4947,Z775,Z775⟩,⟨Z1768,(R Z6356 u88 88),Z1768,Z1768⟩,⟨Z2484,(R Z7560 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z177,Z3652,Z177,Z177⟩,⟨Z999,(R (R Z5147 u14 14) u78 78),Z999,Z999⟩,⟨Z1955,Z6684,Z1955,Z1955⟩,(R u60 Z2648 60)⟩,⟨⟨(R u87 Z332 87),Z3878,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5403,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2093,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2093,Z2093⟩,(R u120 Z2872 120)⟩,⟨⟨(R u43 Z519 43),Z4520,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1450 90),Z6016,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2273 107),(R Z7359 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z828,Z5020,Z828,Z828⟩,⟨(R u107 Z1818 107),Z6432,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3712,Z193,Z193⟩,⟨Z1024,(R (R Z5167 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1990,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1990,Z1990⟩,(R u113 Z2714 113)⟩,⟨⟨Z360,Z4115,Z360,Z360⟩,⟨(R u90 Z1287 90),Z5730,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2196,(R (R Z7086 u30 30) u94 94),Z2196,Z2196⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z586 u16 16),(R (R Z4733 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,Z6130,Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z7380 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,(R (R Z5065 u14 14) u78 78),Z921,Z921⟩,⟨Z1863,Z6544,Z1863,Z1863⟩,⟨(R u49 Z2529 49),(R Z7753 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨(R u87 Z1070 87),Z5201,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2046,(R Z6805 u64 64),Z2046,Z2046⟩,Z2770⟩,⟨⟨Z392,(R (R Z4146 u14 14) u78 78),Z392,Z392⟩,⟨(R (R u90 Z1356 90) u94 94),Z5772,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2223 43),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2992 90)⟩,⟨⟨Z610,Z4773,Z610,Z610⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6220,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2332 45),Z7406,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3293⟩⟩,⟨⟨⟨Z139,Z3561,Z139,Z139⟩,⟨(R u91 Z970 91),(R (R (R Z5091 u14 14) u22 22) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1885,(R (R Z6588 u30 30) u94 94),Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3823,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1146 u94 94),Z5372,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2077,(R (R Z6851 u30 30) u94 94),Z2077,Z2077⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z455,(R (R Z4186 u14 14) u78 78),Z455,Z455⟩,⟨(R u91 Z1408 91),(R Z5968 u16 16),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2240 107),(R (R Z7336 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z4905 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6284 u16 16),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7482 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,(R Z4961 u22 22),Z810,Z810⟩,⟨Z1772,(R (R Z6368 u30 30) u94 94),Z1772,Z1772⟩,⟨(R u49 Z2491 49),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z181,Z3671,Z181,Z181⟩,⟨Z1003,(R (R Z5151 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1964,Z6713,Z1964,Z1964⟩,(R u120 Z2666 120)⟩,⟨⟨(R u87 Z340 87),Z3882,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z5463 u22 22),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6976 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u120 Z2880 120)⟩,⟨⟨(R u107 Z545 107),Z4566,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,(R Z6040 u16 16),Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5028,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3722,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1031,(R (R Z5173 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1994,(R Z6777 u16 16),Z1994,Z1994⟩,(R u113 Z2725 113)⟩,⟨⟨Z369,(R (R Z4122 u14 14) u78 78),Z369,Z369⟩,⟨(R u91 Z1296 91),Z5745,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2204,(R (R Z7128 u30 30) u94 94),Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z591 u16 16),(R (R Z4752 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1600 87),Z6148,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2320 109),(R Z7386 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z926 90),(R (R Z5071 u14 14) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1870,Z6558,Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3773,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1082 87),(R Z5213 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2050,(R Z6823 u88 88),Z2050,Z2050⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z402 u88 88),(R (R Z4152 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1389 91),Z5782,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2227 107),(R Z7304 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z614,Z4789,Z614,Z614⟩,⟨Z1625,(R Z6244 u16 16),Z1625,Z1625⟩,⟨(R u109 Z2356 109),(R Z7428 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨(R u87 Z981 87),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1889,(R (R Z6596 u30 30) u94 94),Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z304,Z3858,Z304,Z304⟩,⟨(R u87 Z1187 87),Z5376,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 Z2081 120),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4216,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u91 Z1412 91),Z5980,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2244 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z4912 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6296,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2456 u64 64),(R Z7507 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R (R Z4919 u14 14) u78 78),Z752,Z752⟩,⟨Z1742,(R (R Z6316 u30 30) u94 94),Z1742,Z1742⟩,⟨Z2476,(R Z7530 u64 64),Z2476,Z2476⟩⟩,⟨⟨Z166,Z3619,Z166,Z166⟩,⟨Z992,(R (R Z5138 u14 14) u78 78),Z992,Z992⟩,⟨(R u109 Z1924 109),Z6630,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R Z7822 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3863,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),Z5384,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2086,(R Z6880 u64 64),Z2086,Z2086⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R u90 Z495 90),Z4276,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u60 Z1433 60),Z5992,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2249 43),(R (R Z7352 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z821,Z5007,Z821,Z821⟩,⟨Z1780,Z6390,Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3682,Z186,Z186⟩,⟨Z1008,(R (R Z5158 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1981,(R Z6732 u16 16),Z1981,Z1981⟩,(R u49 Z2682 49)⟩,⟨⟨(R u87 Z346 87),(R (R Z3978 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1276 u26 26) u27 27),Z5711,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2155,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2155,Z2155⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R u107 Z556 107),Z4588,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),Z6078,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R Z6492 u64 64) u88 88),Z1850,Z1850⟩,⟨Z2522,(R (R Z7734 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1039,(R (R Z5182 u14 14) u78 78),Z1039,Z1039⟩,⟨Z2017,(R (R Z6784 u30 30) u94 94),Z2017,Z2017⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨Z380,(R (R Z4127 u14 14) u78 78),Z380,Z380⟩,⟨(R u90 Z1342 90),Z5756,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2213 43),(R Z7157 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 Z2958 60)⟩,⟨⟨Z602,(R (R Z4760 u14 14) u78 78),Z602,Z602⟩,⟨(R u87 Z1607 87),Z6184,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z5079 u14 14) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1878,(R (R Z6574 u30 30) u94 94),Z1878,Z1878⟩,⟨(R u113 Z2554 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3800,Z277,Z277⟩,⟨Z1128,Z5363,Z1128,Z1128⟩,⟨Z2058,Z6841,Z2058,Z2058⟩,Z2779⟩,⟨⟨(R u1 Z414 1),(R (R Z4164 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1394 91),Z5810,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2233 107),(R Z7316 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u45 Z631 45),Z4857,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6256 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z7448,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z772,Z4941,Z772,Z772⟩,⟨Z1754,Z6332,Z1754,Z1754⟩,⟨Z2481,(R (R Z7535 u30 30) u94 94),Z2481,Z2481⟩⟩,⟨⟨Z174,Z3639,Z174,Z174⟩,⟨Z996,(R (R Z5142 u14 14) u78 78),Z996,Z996⟩,⟨Z1939,(R Z6669 u64 64),Z1939,Z1939⟩,⟨Z2628,(R Z7845 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z329 87),Z3874,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5396,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2090,Z6895,Z2090,Z2090⟩,(R u120 Z2868 120)⟩,⟨⟨(R u90 Z505 90),Z4307,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u91 Z1444 91),Z6008,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2269 107),(R Z7356 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨(R Z825 u78 78),Z5013,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z6416 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3696,Z190,Z190⟩,⟨Z1018,(R (R Z5164 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1986,(R Z6764 u16 16),Z1986,Z1986⟩,(R u113 Z2708 113)⟩,⟨⟨Z356,(R (R Z4050 u14 14) u78 78),Z356,Z356⟩,⟨(R u91 (R u90 Z1283 90) 91),Z5720,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2177,(R Z7062 u16 16),Z2177,Z2177⟩,(R u49 Z2902 49)⟩,⟨⟨Z568,Z4674,Z568,Z568⟩,⟨Z1518,(R Z6108 u16 16),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R (R Z7376 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z906 u22 22),(R (R Z5062 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1859,(R (R Z6536 u30 30) u94 94),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R (R Z7738 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5197,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2041,Z6796,Z2041,Z2041⟩,(R u120 Z2764 120)⟩,⟨⟨Z386,(R (R (R Z4131 u14 14) u22 22) u78 78),Z386,Z386⟩,⟨(R u90 Z1353 90),Z5767,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2219 43),(R Z7293 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2989⟩,⟨⟨Z606,(R (R Z4766 u14 14) u78 78),Z606,Z606⟩,⟨(R u91 Z1611 91),(R (R Z6200 u30 30) u94 94),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨Z2329,Z7401,Z2329,Z2329⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z5083 u14 14) u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1882,(R (R Z6582 u30 30) u94 94),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨(R (R Z1143 u88 88) u94 94),Z5367,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2067,(R (R Z6848 u30 30) u94 94),Z2067,Z2067⟩,Z2804⟩,⟨⟨(R u65 Z440 65),(R (R Z4172 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1403 91),Z5868,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2237 107),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u109 Z660 109),Z4867,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z6266 u16 16),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7457 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,Z4950,Z776,Z776⟩,⟨Z1769,Z6362,Z1769,Z1769⟩,⟨Z2485,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2485,Z2485⟩⟩,⟨⟨Z178,Z3653,Z178,Z178⟩,⟨Z1000,(R (R Z5148 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1956,Z6696,Z1956,Z1956⟩,(R Z2651 u56 56)⟩,⟨⟨(R u87 Z334 87),Z3879,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,Z5410,Z1218,Z1218⟩,⟨(R u120 Z2094 120),(R Z6926 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u120 Z2874 120)⟩,⟨⟨(R u43 Z525 43),Z4532,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1451 90),Z6018,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2275 107),(R Z7360 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3153⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z829 u78 78),Z5023,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),Z6444,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2513 113),(R Z7667 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨Z1025,(R (R Z5170 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1991,(R Z6772 u16 16),Z1991,Z1991⟩,(R u113 Z2718 113)⟩,⟨⟨Z363,Z4117,Z363,Z363⟩,⟨(R u90 Z1290 90),Z5738,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2201,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2201,Z2201⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z587 u16 16),Z4735,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R (R Z6134 u30 30) u94 94),Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,(R (R Z5066 u14 14) u78 78),Z922,Z922⟩,⟨Z1866,Z6545,Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z7754,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R u87 Z1071 87),Z5203,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2047,(R (R Z6809 u30 30) u94 94),Z2047,Z2047⟩,(R u120 Z2771 120)⟩,⟨⟨Z394,(R (R Z4147 u14 14) u78 78),Z394,Z394⟩,⟨(R (R u90 Z1358 90) u94 94),Z5773,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2224 43),(R Z7301 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2993 u124 124)⟩,⟨⟨Z611,Z4774,Z611,Z611⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6236 u16 16),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2334 45),(R Z7410 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3294⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨(R u91 Z971 91),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1886,(R (R Z6590 u30 30) u94 94),Z1886,Z1886⟩,⟨(R u49 Z2587 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨(R (R Z1147 u88 88) u94 94),Z5373,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u120 Z2078 120),(R (R Z6852 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z459,(R (R Z4188 u14 14) u78 78),Z459,Z459⟩,⟨(R u91 Z1409 91),Z5972,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2241 107),(R (R Z7337 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z724,(R (R (R Z4906 u14 14) u22 22) u78 78),Z724,Z724⟩,⟨(R Z1676 u88 88),(R (R Z6289 u16 16) u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7502 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4964 u22 22),Z811,Z811⟩,⟨Z1774,Z6370,Z1774,Z1774⟩,⟨(R u49 Z2492 49),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z182,Z3672,Z182,Z182⟩,⟨Z1004,(R (R Z5152 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1965,(R Z6715 u16 16),Z1965,Z1965⟩,(R u120 Z2667 120)⟩,⟨⟨Z341,Z3883,Z341,Z341⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5482 u22 22),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6981 u64 64) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u120 Z2883 120)⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1489 u30 30),Z6048,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2300 45),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5040,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1035,(R (R Z5176 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1995,(R (R Z6778 u16 16) u64 64),Z1995,Z1995⟩,(R u113 Z2726 113)⟩,⟨⟨Z372,(R (R Z4123 u14 14) u78 78),Z372,Z372⟩,⟨(R u90 Z1335 90),Z5746,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2205,(R (R Z7138 u30 30) u94 94),Z2205,Z2205⟩,Z2942⟩,⟨⟨Z592,(R (R (R Z4753 u14 14) u22 22) u78 78),Z592,Z592⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z6168 u64 64),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2321 109),(R (R Z7387 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z927 90),(R (R Z5072 u14 14) u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1873,Z6564,Z1873,Z1873⟩,⟨(R u113 Z2550 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3774,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u87 Z1083 87),(R Z5221 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2051,(R Z6824 u88 88),Z2051,Z2051⟩,(R u120 Z2775 120)⟩,⟨⟨(R Z403 u88 88),(R (R Z4154 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1390 91),Z5788,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2228 107),(R (R Z7306 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z615,Z4792,Z615,Z615⟩,⟨Z1630,(R (R Z6246 u16 16) u88 88),Z1630,Z1630⟩,⟨(R u109 Z2357 109),(R Z7429 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z160,Z3614,Z160,Z160⟩,⟨(R u91 Z982 91),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1890,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z307,Z3859,Z307,Z307⟩,⟨(R u87 Z1188 87),Z5377,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2082,(R Z6862 u64 64),Z2082,Z2082⟩,(R u120 Z2818 120)⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4224,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1413,(R Z5984 u88 88),Z1413,Z1413⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z748 u16 16),(R (R Z4913 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6304 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z7511 u64 64) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,(R (R Z4920 u14 14) u78 78),Z753,Z753⟩,⟨Z1743,Z6318,Z1743,Z1743⟩,⟨Z2477,(R (R Z7532 u30 30) u94 94),Z2477,Z2477⟩⟩,⟨⟨Z167,Z3620,Z167,Z167⟩,⟨Z993,(R (R Z5139 u14 14) u78 78),Z993,Z993⟩,⟨(R u109 Z1925 109),Z6638,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R Z7829 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3866,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1193 87),Z5385,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2087 120),(R Z6885 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u90 Z499 90),Z4278,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u91 (R u90 Z1440 90) 91),(R (R Z5994 u30 30) u94 94),(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z822,Z5010,Z822,Z822⟩,⟨Z1781,Z6396,Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3683,Z187,Z187⟩,⟨Z1009,(R (R Z5159 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1982,(R Z6736 u88 88),Z1982,Z1982⟩,(R u49 Z2687 49)⟩,⟨⟨Z348,(R (R Z3979 u14 14) u78 78),Z348,Z348⟩,⟨(R (R Z1278 u26 26) u27 27),Z5712,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2173,(R Z7026 u64 64),Z2173,Z2173⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4592,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1515 u94 94),Z6084,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7370 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z5056,Z883,Z883⟩,⟨Z1853,(R (R Z6498 u30 30) u94 94),Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R (R Z7735 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2018,Z6788,Z2018,Z2018⟩,(R (R Z2758 u22 22) u56 56)⟩,⟨⟨Z381,(R (R Z4128 u14 14) u78 78),Z381,Z381⟩,⟨(R u90 Z1347 90),Z5759,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2214 43),(R Z7166 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2978⟩,⟨⟨Z603,(R (R Z4761 u14 14) u78 78),Z603,Z603⟩,⟨Z1608,Z6194,Z1608,Z1608⟩,⟨(R u109 Z2326 109),(R (R Z7396 u16 16) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z5080 u14 14) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1879,(R (R Z6576 u30 30) u94 94),Z1879,Z1879⟩,⟨(R u113 Z2555 113),(R (R Z7779 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3810,Z283,Z283⟩,⟨Z1131,Z5364,Z1131,Z1131⟩,⟨Z2060,Z6843,Z2060,Z2060⟩,Z2780⟩,⟨⟨(R u1 Z420 1),(R (R Z4166 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1395 91),Z5818,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2234 107),(R Z7317 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u45 Z634 45),Z4858,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z6258 u16 16) u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2382,(R Z7452 u64 64),Z2382,Z2382⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z4942,Z773,Z773⟩,⟨Z1755,Z6338,Z1755,Z1755⟩,⟨Z2482,(R Z7551 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z997,(R (R Z5143 u14 14) u78 78),Z997,Z997⟩,⟨Z1943,Z6676,Z1943,Z1943⟩,(R u60 Z2636 60)⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨(R (R u87 Z1197 87) u88 88),Z5398,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2091 120),(R Z6900 u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z507 u78 78),Z4312,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1445 91),Z6012,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2270 107),(R Z7357 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z826 u78 78),Z5015,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1807,Z6424,Z1807,Z1807⟩,⟨(R u113 Z2510 113),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3707,Z191,Z191⟩,⟨Z1019,(R (R Z5165 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1987,(R Z6765 u16 16),Z1987,Z1987⟩,(R u113 Z2712 113)⟩,⟨⟨Z357,(R (R Z4052 u14 14) u78 78),Z357,Z357⟩,⟨(R u91 (R u90 Z1284 90) 91),Z5723,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨Z2178,(R (R Z7067 u16 16) u64 64),Z2178,Z2178⟩,(R u49 Z2911 49)⟩,⟨⟨Z573,Z4676,Z573,Z573⟩,⟨Z1572,Z6110,Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z7377 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z5063 u14 14) u78 78),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1861,Z6538,Z1861,Z1861⟩,⟨(R u49 Z2527 49),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5198,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2043,(R (R Z6797 u30 30) u94 94),Z2043,Z2043⟩,Z2768⟩,⟨⟨Z388,(R (R (R Z4132 u14 14) u22 22) u78 78),Z388,Z388⟩,⟨(R (R u90 Z1354 90) u94 94),Z5768,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2221 43),(R Z7294 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u90 Z2990 90)⟩,⟨⟨Z608,(R (R Z4767 u14 14) u78 78),Z608,Z608⟩,⟨(R u87 Z1612 87),Z6204,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2330 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z968 87),(R (R Z5086 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1883,(R (R Z6584 u30 30) u94 94),Z1883,Z1883⟩,⟨Z2575,(R (R Z7785 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z292,Z3817,Z292,Z292⟩,⟨(R Z1144 u88 88),Z5368,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2074 u56 56),(R (R Z6849 u30 30) u94 94),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u65 Z443 65),(R (R Z4182 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1404 91),Z5962,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2238 107),(R (R Z7333 u16 16) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u109 Z663 109),Z4870,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z6270 u16 16),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,Z4951,Z808,Z808⟩,⟨Z1770,Z6364,Z1770,Z1770⟩,⟨Z2486,(R (R Z7601 u30 30) u94 94),Z2486,Z2486⟩⟩,⟨⟨Z179,Z3654,Z179,Z179⟩,⟨Z1001,(R (R Z5149 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1959,(R Z6698 u64 64),Z1959,Z1959⟩,(R u120 Z2660 120)⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨(R (R Z1222 u22 22) u23 23),Z5411,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u120 Z2095 120),(R (R Z6931 u16 16) u64 64),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u120 Z2877 120)⟩,⟨⟨(R u43 Z530 43),Z4546,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1453 90),Z6024,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2277 107),(R (R Z7361 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R Z6453 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,(R (R Z5171 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1992,(R Z6773 u16 16),Z1992,Z1992⟩,(R u113 Z2719 113)⟩,⟨⟨Z365,Z4119,Z365,Z365⟩,⟨(R u91 Z1292 91),Z5741,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2202,(R Z7112 u88 88),Z2202,Z2202⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z588 u16 16),Z4745,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,(R (R Z6136 u30 30) u94 94),Z1588,Z1588⟩,⟨(R u109 Z2317 109),(R Z7383 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z87,Z3519,Z87,Z87⟩,⟨(R u90 Z923 90),(R (R Z5067 u14 14) u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1867,Z6552,Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R Z7758 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3769,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1072 87),Z5207,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,(R Z6819 u88 88),Z2048,Z2048⟩,(R u120 Z2772 120)⟩,⟨⟨Z397,(R (R Z4148 u14 14) u78 78),Z397,Z397⟩,⟨(R (R u90 Z1359 90) u94 94),Z5774,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2225 43),(R Z7302 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2999⟩,⟨⟨Z612,Z4783,Z612,Z612⟩,⟨(R u91 Z1617 91),(R Z6238 u16 16),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2335 45),(R Z7424 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z149,Z3591,Z149,Z149⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1887,(R (R Z6592 u30 30) u94 94),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3830,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1185 87),Z5374,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2079,(R (R Z6853 u30 30) u94 94),Z2079,Z2079⟩,(R u120 Z2815 120)⟩,⟨⟨Z463,Z4192,Z463,Z463⟩,⟨(R u91 Z1410 91),Z5974,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2242,(R (R Z7338 u16 16) u88 88),Z2242,Z2242⟩,Z3105⟩,⟨⟨Z736,(R (R Z4910 u14 14) u78 78),Z736,Z736⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z6290 u16 16) u64 64),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,(R Z4965 u22 22),Z812,Z812⟩,⟨Z1775,Z6376,Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z7646 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z183,Z3674,Z183,Z183⟩,⟨Z1005,(R (R Z5155 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1967,(R Z6719 u88 88),Z1967,Z1967⟩,(R u120 Z2673 120)⟩,⟨⟨(R u87 Z342 87),Z3884,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5494 u22 22),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7000 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u120 Z2887 120)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4570,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1490 u30 30),(R (R Z6066 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2301 45),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3185⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5042,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R Z6469 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1036 u88 88),(R (R Z5177 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1996,Z6779,Z1996,Z1996⟩,Z2731⟩,⟨⟨(R Z375 u16 16),(R (R Z4124 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1336 90),Z5752,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2206,(R (R Z7139 u30 30) u94 94),Z2206,Z2206⟩,Z2946⟩,⟨⟨Z596,(R (R Z4757 u14 14) u78 78),Z596,Z596⟩,⟨(R u91 Z1604 91),Z6174,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2322 109),(R Z7388 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z928,(R (R (R Z5073 u14 14) u22 22) u78 78),Z928,Z928⟩,⟨Z1875,(R (R Z6569 u30 30) u94 94),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3793,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1088,Z5259,Z1088,Z1088⟩,⟨Z2053,(R (R Z6828 u64 64) u88 88),Z2053,Z2053⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z404 u88 88),(R (R Z4156 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u91 Z1391 91),Z5797,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2229 107),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z616,Z4793,Z616,Z616⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z6248 u16 16) u88 88),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨Z989,(R (R (R Z5097 u14 14) u22 22) u78 78),Z989,Z989⟩,⟨(R u45 Z1892 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3860,Z309,Z309⟩,⟨(R u87 Z1189 87),Z5380,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u120 Z2083 120),(R Z6868 u64 64),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u120 Z2819 120)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4232,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1430,Z5986,Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z749 u16 16),(R (R Z4914 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6310,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7522 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z755,Z4927,Z755,Z755⟩,⟨Z1744,Z6320,Z1744,Z1744⟩,⟨Z2479,(R (R Z7533 u30 30) u94 94),Z2479,Z2479⟩⟩,⟨⟨Z172,Z3632,Z172,Z172⟩,⟨Z994,(R (R Z5140 u14 14) u78 78),Z994,Z994⟩,⟨(R u109 Z1930 109),Z6640,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R Z7832 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3868,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1194 87),Z5389,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2088,(R Z6889 u88 88),Z2088,Z2088⟩,(R u87 Z2833 87)⟩,⟨⟨Z500,Z4280,Z500,Z500⟩,⟨(R u91 (R u90 Z1441 90) 91),(R (R Z5996 u30 30) u94 94),(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u43 Z2251 43),(R Z7354 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z823,Z5011,Z823,Z823⟩,⟨Z1782,(R Z6400 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3684,Z188,Z188⟩,⟨Z1013,(R (R Z5160 u14 14) u78 78),Z1013,Z1013⟩,⟨Z1984,(R (R Z6739 u30 30) u94 94),Z1984,Z1984⟩,(R u49 Z2688 49)⟩,⟨⟨Z353,(R (R Z3980 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1279 u26 26),Z5715,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2175,(R (R Z7056 u16 16) u88 88),Z2175,Z2175⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4626,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1516 u94 94),Z6086,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7372 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z904 u22 22) u26 26),(R (R Z5057 u14 14) u78 78),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1856,(R (R Z6500 u30 30) u94 94),Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),(R (R Z5186 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2020,(R Z6792 u64 64),Z2020,Z2020⟩,(R u120 Z2762 120)⟩,⟨⟨Z383,(R (R (R Z4129 u14 14) u22 22) u78 78),Z383,Z383⟩,⟨(R u90 Z1348 90),Z5762,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2216 43),(R Z7180 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u90 Z2979 90)⟩,⟨⟨Z604,(R (R Z4762 u14 14) u78 78),Z604,Z604⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6196,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2327 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3551,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z959 u23 23),(R (R Z5081 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1880,(R (R Z6578 u30 30) u94 94),Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z1140,Z5365,Z1140,Z1140⟩,⟨Z2062,Z6844,Z2062,Z2062⟩,Z2787⟩,⟨⟨(R u65 Z434 65),(R (R Z4168 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1397 91),Z5838,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2235 107),(R (R Z7319 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u109 Z657 109),Z4859,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1661,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7455 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,Z4946,Z774,Z774⟩,⟨Z1756,(R Z6346 u64 64),Z1756,Z1756⟩,⟨Z2483,Z7552,Z2483,Z2483⟩⟩,⟨⟨Z176,Z3644,Z176,Z176⟩,⟨Z998,(R (R Z5146 u14 14) u78 78),Z998,Z998⟩,⟨Z1949,Z6678,Z1949,Z1949⟩,(R u60 Z2642 60)⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨(R (R u87 Z1198 87) u88 88),Z5402,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2092 120),(R (R Z6920 u16 16) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u120 Z2871 120)⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨(R u91 Z1447 91),Z6014,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2272 107),(R Z7358 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z827 u78 78),Z5019,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1815 107),Z6428,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3708,Z192,Z192⟩,⟨Z1023,(R (R Z5166 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1988,(R (R Z6767 u16 16) u88 88),Z1988,Z1988⟩,(R u113 Z2713 113)⟩,⟨⟨Z359,Z4113,Z359,Z359⟩,⟨(R u90 Z1286 90),Z5724,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2195,(R (R Z7073 u30 30) u94 94),Z2195,Z2195⟩,(R u113 Z2921 113)⟩,⟨⟨Z579,Z4688,Z579,Z579⟩,⟨Z1575,Z6114,Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R Z7379 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z920 90),(R (R Z5064 u14 14) u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1862,Z6540,Z1862,Z1862⟩,⟨(R u49 Z2528 49),(R Z7747 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5200,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2044,Z6801,Z2044,Z2044⟩,Z2769⟩,⟨⟨Z390,(R (R Z4145 u14 14) u78 78),Z390,Z390⟩,⟨(R (R u90 Z1355 90) u94 94),Z5769,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z7295 u16 16) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2991 90)⟩,⟨⟨Z609,Z4768,Z609,Z609⟩,⟨Z1614,Z6216,Z1614,Z1614⟩,⟨(R u45 Z2331 45),Z7405,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),(R (R Z5087 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1884,(R (R Z6586 u30 30) u94 94),Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3818,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5371,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2076,(R (R Z6850 u30 30) u94 94),Z2076,Z2076⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u65 Z449 65),(R (R Z4184 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1407 91),Z5964,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z4904 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1674 u94 94),(R Z6278 u16 16),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7474,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z809,(R Z4960 u22 22),Z809,Z809⟩,⟨Z1771,(R (R Z6366 u30 30) u94 94),Z1771,Z1771⟩,⟨(R u49 Z2490 49),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3656,Z180,Z180⟩,⟨Z1002,(R (R Z5150 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1962,(R Z6708 u64 64),Z1962,Z1962⟩,(R u120 Z2661 120)⟩,⟨⟨(R u87 Z336 87),Z3881,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5462 u22 22),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2097,(R (R (R Z6973 u30 30) u88 88) u94 94),Z2097,Z2097⟩,(R u120 Z2878 120)⟩,⟨⟨(R u107 Z542 107),Z4548,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z6032,Z1466,Z1466⟩,⟨(R Z2294 u124 124),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5027,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z6456 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),(R Z7673 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1030,(R (R Z5172 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1993,(R Z6774 u16 16),Z1993,Z1993⟩,(R u113 Z2720 113)⟩,⟨⟨Z366,(R (R Z4121 u14 14) u78 78),Z366,Z366⟩,⟨(R u91 Z1293 91),Z5742,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2203,(R (R Z7117 u64 64) u88 88),Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z590 u16 16),(R (R Z4751 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1599 91),Z6145,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2319 109),(R Z7385 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u90 Z924 90),(R (R Z5068 u14 14) u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1869,Z6554,Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z7765 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3771,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1077,(R Z5211 u22 22),Z1077,Z1077⟩,⟨Z2049,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2049,Z2049⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z400 u88 88),(R (R Z4150 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1388 91),Z5778,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2226 107),(R Z7303 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z613,Z4788,Z613,Z613⟩,⟨(R u87 Z1618 87),(R Z6240 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z158,Z3595,Z158,Z158⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1888,(R (R Z6594 u30 30) u94 94),Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u87 Z1186 87),Z5375,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2080,(R (R Z6854 u30 30) u94 94),Z2080,Z2080⟩,(R u120 Z2816 120)⟩,⟨⟨Z474,Z4214,Z474,Z474⟩,⟨(R u91 Z1411 91),Z5976,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2243 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z746 u16 16),(R (R Z4911 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6294,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z7506 u88 88),Z2435,Z2435⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z813,Z5002,Z813,Z813⟩,⟨Z1778,Z6380,Z1778,Z1778⟩,⟨(R u49 Z2496 49),(R Z7647 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z184,Z3675,Z184,Z184⟩,⟨Z1006,(R (R Z5156 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1976,(R (R Z6722 u30 30) u94 94),Z1976,Z1976⟩,(R Z2678 u124 124)⟩,⟨⟨(R u87 Z343 87),Z3885,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1254,(R Z5502 u22 22),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7003 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R u107 Z551 107),Z4572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1492,(R (R Z6068 u30 30) u94 94),Z1492,Z1492⟩,⟨(R u45 Z2306 45),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5046,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,(R Z6470 u88 88),Z1840,Z1840⟩,⟨(R u113 Z2520 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1037 u88 88),(R (R Z5178 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2006,(R Z6781 u88 88),Z2006,Z2006⟩,Z2734⟩,⟨⟨(R Z378 u16 16),(R (R Z4125 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1337 90),Z5753,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2210 43),(R (R Z7141 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u60 Z2947 60)⟩,⟨⟨Z597,(R (R Z4758 u14 14) u78 78),Z597,Z597⟩,⟨(R u91 Z1605 91),Z6178,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2323 109),(R Z7389 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,(R (R Z5077 u14 14) u78 78),Z932,Z932⟩,⟨Z1876,(R (R Z6570 u30 30) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3794,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1093,Z5262,Z1093,Z1093⟩,⟨Z2054,(R (R Z6830 u30 30) u94 94),Z2054,Z2054⟩,Z2777⟩,⟨⟨(R Z405 u88 88),(R (R Z4158 u14 14) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 Z1392 91),Z5802,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2230 107),(R Z7314 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z617,Z4798,Z617,Z617⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6253 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z7444 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3306⟩⟩,⟨⟨⟨Z162,Z3616,Z162,Z162⟩,⟨Z990,(R (R (R Z5100 u14 14) u22 22) u78 78),Z990,Z990⟩,⟨(R u45 Z1905 45),Z6604,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2612 113),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z318,Z3861,Z318,Z318⟩,⟨(R u87 Z1190 87),Z5381,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2084,(R Z6873 u64 64),Z2084,Z2084⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R u90 Z488 90),Z4272,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u60 Z1431 60),Z5989,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2247 43),(R Z7345 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z750,(R (R Z4915 u14 14) u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6312,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7525,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33158 ok33158)
