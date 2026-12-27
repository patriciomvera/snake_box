import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529116033048) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 954855485616783400) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 116007604027400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 936838887815741476) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 878307492936286266) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460911) (lf 8053489708) (lf 12953460911) (lf 12953460911)) (node (lf 12322920481182758518798) (lf 1153037515432656952) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 70926621024313) (lf 855777391849996330) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 972878684850667656) (lf 7084333434206809341976) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772813337) (lf 900815588086579246) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002143725928598) (lf 7674647250169005228040) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3408153) (lf 9002839868166017318962) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 819741997224263710) (lf 1384489) (lf 1384489)) (node (lf 4362592315) (lf 1008906378532192310) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 792714902304587796) (lf 1876069) (lf 1876069)) (node (lf 3490127) (lf 8560226103384309628990) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 878297596123529256) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 954855485616848936) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503777927) (lf 116009483075620) (lf 15503777927) (lf 15503777927)) (node (lf 8657952877) (lf 9002947946860493013028) (lf 8657952877) (lf 8657952877))) (node (node (lf 82814444134824463330082835) (lf 109964249989192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538661834789) (lf 900825483422728236) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510223439) (lf 1044951125180874820) (lf 6510223439) (lf 6510223439)) (node (lf 17249034477) (lf 9002947950159027896362) (lf 17249034477) (lf 17249034477))) (node (node (lf 105014032031887) (lf 6863008534118911098904) (lf 105014032031887) (lf 105014032031887)) (node (lf 94298575369917379513745432) (lf 100060658843700) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101272217) (lf 9445588724443871952904) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 9445831941913494585394) (lf 3162407) (lf 3162407))) (node (node (lf 57727112224777) (lf 819741997224329246) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228243487) (lf 8265042167208377647162) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 1153002877057728532) (lf 15906676901) (lf 15906676901)) (node (lf 3408225) (lf 9445795929609149972560) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098481635332) (lf 109964249595948) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 8265006128515753967656) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 950360687853895722) (lf 128107132035271) (lf 128107132035271)) (node (lf 8657903665) (lf 8707655927592038826022) (lf 8657903665) (lf 8657903665))) (node (node (lf 14295408787) (lf 6715326495137909162008) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 1008919572671741996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 7674512142180183867400) (lf 1744981) (lf 1744981)) (node (lf 8658034753) (lf 9445561724836340236336) (lf 8658034753) (lf 8658034753))) (node (node (lf 352291) (lf 7600923333064909127704) (lf 352291) (lf 352291)) (node (lf 34638710399019) (lf 105561169854516) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056395) (lf 738668408241160206) (lf 2056395) (lf 2056395)) (node (lf 3424567) (lf 9003056044246666379320) (lf 3424567) (lf 3424567))) (node (node (lf 97318121808009) (lf 837756397210255390) (lf 97318121808009) (lf 97318121808009)) (node (lf 864796144030826654) (lf 927847081589702720) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 8560054952304818077732) (lf 1908841) (lf 1908841)) (lf 3457393))) (node (node (node (lf 900812294652502150) (lf 105557613084724) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781442908838841073806) (lf 819750793317302316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772278987) (lf 116010288382000) (lf 15772278987) (lf 15772278987)) (node (lf 66528306045013) (lf 7231916403891613597738) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 6715326495144419672198) (lf 8264898033328603856920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 7379517380278345973806) (lf 135802505339063) (lf 135802505339063)) (node (lf 581655) (lf 8560036922513145774088) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 8707800048277673082928) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 954846691940007960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004372998078634) (lf 7084387493895012302902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564909264) (lf 9445669792535699652622) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195205) (lf 1153029265336860732) (lf 3195205) (lf 3195205))) (node (node (lf 90067113590792198824411146) (lf 927828389892030494) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691389105) (lf 927851482454802504) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742763) (lf 801730897652367396) (lf 7315742763) (lf 7315742763)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297595452440606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 6862972514117985091624) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026937276696404162) (lf 1004417075240370184) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 909359) (lf 1098968476816998436) (lf 909359) (lf 909359))) (node (node (lf 1171593) (lf 954870335869190202) (lf 1171593) (lf 1171593)) (node (lf 32439284441139) (lf 100060658843692) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 122608700391484) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643491687329514818043960) (lf 1062942977796046890) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302683) (lf 7822203197156533583896) (lf 1302683) (lf 1302683)) (node (lf 66524816023607) (lf 954858784151928878) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 8707691939896383438856) (lf 8120901717) (lf 8120901717)) (node (lf 3359007) (lf 936846584397135922) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241189) (lf 86866519228446) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356146207) (lf 8265096208204882935862) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047258149) (lf 7674647256766074994708) (lf 7047258149) (lf 7047258149)) (node (lf 3473749) (lf 9003074061943710777406) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10134560903) (lf 878304193193394216) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810447) (lf 7822239234749645635624) (lf 61026049810447) (lf 61026049810447)) (node (lf 40136939708425) (lf 1044951123033391140) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944145) (lf 9445777891021384646692) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 13087211596) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 1008911876090232876) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 1071984262045827155) (lf 6510223433) (lf 6510223433)) (node (lf 17181917420) (lf 9445777894319919530026) (lf 17181917420) (lf 17181917420))) (node (node (lf 999903581552459918) (lf 7822239225953552613400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719529) (lf 864793387331960884) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 8560226073697495678984) (lf 761883) (lf 761883)) (node (lf 3162411) (lf 1062950674377441336) (lf 3162411) (lf 3162411))) (node (node (lf 57728185999369) (lf 86866519293982) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691405471) (lf 1008908577555447866) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074085041038983332) (lf 6494001601647080685604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 9445804950002544263272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083657170950) (lf 123158389325868) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015105904807) (lf 7822320299542938452008) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595131529) (lf 950363986388828202) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380159482921549872) (lf 1044926379994873894) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 2080579607) (lf 7822131139562495524888) (lf 2080579607) (lf 2080579607)) (node (lf 31339772796967) (lf 123153356161068) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 6789140484234552836104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8658034785) (lf 1044931877553012784) (lf 8658034785) (lf 8658034785))) (node (node (lf 55528894341157) (lf 900803493458673688) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576050203) (lf 1008916274136809524) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 747675607495917582) (lf 6510321749) (lf 6510321749)) (node (lf 3277113) (lf 9445795916415010439224) (lf 3277113) (lf 3277113))) (node (node (lf 128104447385737) (lf 837756400163045406) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356260913) (lf 7822347334334842257472) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047028777) (lf 6567833613938326896676) (lf 7047028777) (lf 7047028777)) (lf 3309941))) (node (node (node (lf 43433863667727) (lf 109964249595956) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 927837185984806956) (lf 1450033) (lf 1450033)) (node (lf 59929625468997) (lf 1044957720908464176) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724904574675183108148) (lf 8781442906086034505770) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677893641) (lf 819738698689380376) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 8264961095818015064110) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 7231889363602151653384) (lf 1827033) (lf 1827033)) (node (lf 3260681) (lf 8781695110963702595632) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 756691602306826270) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222026805) (lf 8264979114614571089974) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 6567779561946705330196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375433) (lf 1098992666072973372) (lf 3375433) (lf 3375433))) (node (node (lf 90068884532267569981440010) (lf 7822347315643144585246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 106115624272048) (lf 954876376337989708) (lf 106115624272048) (lf 106115624272048)) (node (lf 16846266603) (lf 9002812838871671652388) (lf 16846266603) (lf 16846266603)) (lf 3473791)))) (node (node (node (node (lf 13020315782) (lf 878307491057238046) (lf 13020315782) (lf 13020315782)) (node (lf 26941189349391) (lf 7822203205952626606120) (lf 26941189349391) (lf 26941189349391)) (node (lf 6912811079) (lf 950352989795991572) (lf 6912811079) (lf 6912811079)) (node (lf 131407143362735) (lf 9002866882067200196644) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14027202703) (lf 107215269232704) (lf 14027202703) (lf 14027202703)) (node (lf 133053390700723) (lf 100063611633708) (lf 133053390700723) (lf 133053390700723)) (node (lf 8781650092566125265038) (lf 127558314950716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1007723) (lf 8707718980185845383210) (lf 1007723) (lf 1007723))) (node (node (lf 12550660251) (lf 837753097467363352) (lf 12550660251) (lf 12550660251)) (node (lf 35737953542169) (lf 8265069182209072152622) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 936823494652952584) (lf 6510288921) (lf 6510288921)) (node (lf 3277089) (lf 1098976173398392882) (lf 3277089) (lf 3277089))) (node (node (lf 31338833174537) (lf 86869472018462) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576148511) (lf 864793388137316410) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564517) (lf 7010591491709087449108) (lf 7852564517) (lf 7852564517)) (node (lf 3473751) (lf 8707908145663846449220) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208351879) (lf 107213658980392) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 7379535391378320605224) (lf 61027123585039) (lf 61027123585039)) (node (lf 48933166948361) (lf 1099000915631702052) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449747505) (lf 9445831934216913190948) (lf 7449747505) (lf 7449747505))) (node (node (lf 46730922074131) (lf 113257751363651) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325524332597) (lf 954873077803057196) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101206729) (lf 1071986468652433516) (lf 15101206729) (lf 15101206729)) (node (lf 1720445434587955310) (lf 9445804915917683802154) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 6509813785) (lf 7379535382582227583000) (lf 6509813785) (lf 6509813785)) (node (lf 864792845495894168) (lf 954865381221548084) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 614427) (lf 9445669789237164769288) (lf 614427) (lf 614427)) (node (lf 3457327) (lf 8560145035292481929272) (lf 3457327) (lf 3457327))) (node (node (lf 128104447402149) (lf 86869472083998) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911309487) (lf 8265096210403906191418) (lf 105015911309487) (lf 105015911309487)) (node (lf 7449927719) (lf 8560036937906308562980) (lf 7449927719) (lf 7449927719)) (lf 3178857))) (node (node (node (lf 13490004103) (lf 878304193596047406) (lf 13490004103) (lf 13490004103)) (node (lf 131404458746027) (lf 954855485617045544) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560226109437932765320) (lf 1044928579018317866) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990771) (lf 8560226090190170095654) (lf 1990771) (lf 1990771))) (node (node (lf 10671562903) (lf 6420223625954293252120) (lf 10671562903) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 900815587817979950) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070630109380) (lf 7674584199774221926408) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248821441) (lf 1153018270220517424) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274414891845003001860) (lf 900803496411463704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94905178124558541550600218) (lf 123151745384500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 8560081961807954444302) (lf 1827023) (lf 1827023)) (node (lf 3211583) (lf 1062953972912341052) (lf 3211583) (lf 3211583))) (node (node (lf 128105521160329) (lf 7822284265248361283614) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362592305) (lf 954868682172563520) (lf 4362592305) (lf 4362592305)) (node (lf 128108474212521) (lf 7231916400593078714404) (lf 128108474212521) (lf 128108474212521)) (lf 3424633))) (node (node (node (lf 9961593105864873598982) (lf 123158389325876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477615) (lf 100059182432300) (lf 4362477615) (lf 4362477615)) (node (lf 12249124504285802504266) (lf 1099000916571226162) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 991351) (lf 7674647268860702900266) (lf 991351) (lf 991351))) (node (node (lf 84628054252196339615170568) (lf 83567984345112) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 837765193303277614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 8781415865796572561416) (lf 1728711) (lf 1728711)) (node (lf 3244303) (lf 9003074054247129382960) (lf 3244303) (lf 3244303))) (node (node (lf 127004935774343) (lf 7379454321087469649950) (lf 127004935774343) (lf 127004935774343)) (node (lf 11658630518499585720364) (lf 7822284278442500816950) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1876163) (lf 7674584206371291693076) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 1153049056546455612) (lf 3375437) (lf 3375437))) (node (node (lf 15704899755) (lf 783718697226567720) (lf 15704899755) (lf 15704899755)) (node (lf 140750441873584) (lf 116556286296140) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040943819) (lf 7674674287159932289060) (lf 16040943819) (lf 16040943819)) (lf 107212584615960)))) (node (node (node (node (lf 4630683653) (lf 954870333990141982) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 864783491727261736) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893181639) (lf 950356289404665892) (lf 13893181639) (lf 13893181639)) (node (lf 131407344681134) (lf 8707745998485074772004) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14027202697) (lf 107215269593152) (lf 14027202697) (lf 14027202697)) (node (lf 33538930286643) (lf 927843783054671916) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750412365) (lf 140746078969916) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056379) (lf 8707746001783609655338) (lf 2056379) (lf 2056379))) (node (node (lf 2080595983) (lf 927825091356950552) (lf 2080595983) (lf 2080595983)) (node (lf 35737953443865) (lf 1008901982096457774) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272277) (lf 1152996279987961864) (lf 15101272277) (lf 15101272277)) (node (lf 3227941) (lf 9002866889763781591090) (lf 3227941) (lf 3227941))) (node (node (lf 26940786647049) (lf 7084333437505344225310) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228341791) (lf 864793391090106426) (lf 4228341791) (lf 4228341791)) (node (lf 15638241477) (lf 855765297222090772) (lf 15638241477) (lf 15638241477)) (node (lf 3391835) (lf 8707908152260916215888) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7305658333200028598407) (lf 102258474057763) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524510351) (lf 7379562412976084877352) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135164195684672269221896) (lf 1044957720237375526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8657936465) (lf 6789194543922755797030) (lf 8657936465) (lf 8657936465))) (node (node (lf 10182836929063844724740) (lf 123158389522528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 116553870311468) (lf 33538661720085) (lf 33538661720085)) (node (lf 1745107) (lf 6272532570977943535624) (lf 1745107) (lf 1745107)) (node (lf 1720442135784570942) (lf 828759092486406192) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 158336117375006) (lf 8264979098121896673304) (lf 158336117375006) (lf 158336117375006)) (node (lf 864792845495894168) (lf 105558217064500) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826971) (lf 9445804897225986129928) (lf 1826971) (lf 1826971)) (node (lf 3309873) (lf 9445588750832151019576) (lf 3309873) (lf 3309873))) (node (node (lf 101716168335497) (lf 8264961087021922041886) (lf 101716168335497) (lf 101716168335497)) (node (lf 7084410014100092207262) (lf 7600959383852160712768) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15638257831) (lf 765702100633337892) (lf 15638257831) (lf 15638257831)) (lf 3285391))) (node (node (node (lf 11342651529) (lf 107214061633582) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 8265096200508301541416) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 1071972721200316458) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 6567833617236861780010) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 7379454317788934766616) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 1008901980485484590) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 6494001586253917896712) (lf 729159) (lf 729159)) (node (lf 3293443) (lf 9002866888664269963312) (lf 3293443) (lf 3293443))) (node (node (lf 15302197413) (lf 83570937397272) (lf 15302197413) (lf 15302197413)) (node (lf 138001528610987) (lf 113257751363636) (lf 138001528610987) (lf 138001528610987)) (node (lf 141302345441489) (lf 1044913185855340558) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375425) (lf 936856480001851452) (lf 3375425) (lf 3375425))) (node (node (lf 8560118005452542083208) (lf 7600959365160463040542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4362575921) (lf 1008916274136842312) (lf 4362575921) (lf 4362575921)) (node (lf 1049465172316979368) (lf 8781442902787499622436) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539321))) (node (node (node (lf 11745353871) (lf 927848737836482614) (lf 11745353871) (lf 11745353871)) (node (lf 4362477609) (lf 5100699692) (lf 4362477609) (lf 4362477609)) (node (lf 61028197523471) (lf 1044936275599712312) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781943) (lf 8560118005998136262698) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 83570937135128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 7674638242969750470664) (lf 1826967) (lf 1826967)) (node (lf 3178773) (lf 7010591508201761865778) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981531660455) (lf 8264898036627138740254) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 6567806583544469602324) (lf 1990891) (lf 1990891)) (node (lf 3359055) (lf 1153052355081388092) (lf 3359055) (lf 3359055))) (node (node (lf 33538393350187) (lf 864783491727196200) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630403) (lf 1008922872817385556) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 9002839860469435924516) (lf 1941613) (lf 1941613)) (lf 878304192119652376))))) (node (node (node (node (node (lf 90117) (lf 107212585238552) (lf 90117) (lf 90117)) (node (lf 33538393350181) (lf 1008898681950535720) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 122604673794056) (lf 125908377215173) (lf 125908377215173)) (node (lf 909419) (lf 1044925280483246116) (lf 909419) (lf 909419))) (node (node (lf 113811198697607) (lf 900827140340645946) (lf 113811198697607) (lf 113811198697607)) (node (lf 12953460905) (lf 837769590141796396) (lf 12953460905) (lf 12953460905)) (node (lf 114912858300615) (lf 1153044112502423608) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445950943320) (lf 882798990016872490) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972878684850651272) (lf 7379481339386699038744) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 66524279136309) (lf 7600959373956556062766) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 7010591485112017682440) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 9445561725935851864114) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 837756396002181150) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211759) (lf 100063611813942) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315726437) (lf 6789203541226405904404) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 9445669818923978719294) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 92363473453096) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 1008898681950601256) (lf 61026049810471) (lf 61026049810471)) (node (lf 8486430125394151096454) (lf 122606552842276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976913) (lf 9445669804630327558180) (lf 7449976913) (lf 7449976913))) (node (node (lf 10134659219) (lf 113262784528460) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 105558217064492) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750395977) (lf 1044957723055947856) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332141) (lf 9445669807928862441514) (lf 16846332141) (lf 16846332141))) (node (node (lf 105014031999119) (lf 7084369463003828371480) (lf 105014031999119) (lf 105014031999119)) (node (lf 94300641436780481776877608) (lf 927841584031383604) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14564270233) (lf 7674728314962298044424) (lf 14564270233) (lf 14564270233)) (node (lf 3211559) (lf 855785088431390776) (lf 3211559) (lf 3211559))) (node (node (lf 31339370061833) (lf 837756396002246686) (lf 31339370061833) (lf 31339370061833)) (node (lf 96111964126363120197550110) (lf 900822188109135930) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16443547845) (lf 8560145015501272629268) (lf 16443547845) (lf 16443547845)) (node (lf 3440993) (lf 9445804936808404729936) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205143286557491204) (lf 13086851116) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015240155279) (lf 864783495485456424) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 1004403883382341674) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 8560118003799113007142) (lf 7047094321) (lf 7047094321))) (node (node (lf 14295441557) (lf 6862900447727854010392) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025198314593337364) (lf 113257751363628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 6125057697579801018376) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056865) (lf 855780690384879664) (lf 1056865) (lf 1056865))) (node (node (lf 417827) (lf 7822284261949826400280) (lf 417827) (lf 417827)) (node (lf 33539064487979) (lf 109956263641140) (lf 33539064487979) (lf 33539064487979)) (node (lf 1663131) (lf 8560027918612425900046) (lf 1663131) (lf 1663131)) (node (lf 3506487) (lf 9445777902016500924472) (lf 3506487) (lf 3506487))) (node (node (lf 128104984289445) (lf 7600896314765679738910) (lf 128104984289445) (lf 128104984289445)) (node (lf 860289795624386718) (lf 954868679756578880) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8121032805) (lf 8707628904894762926116) (lf 8121032805) (lf 8121032805)) (lf 3482023))) (node (node (node (lf 2885804043) (lf 107215269134388) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 837765192095219756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128656686538946) (lf 122607358148656) (lf 128656686538946) (lf 128656686538946)) (node (lf 66528305913909) (lf 7674638261661448142890) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 756688308335345688) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 819750794793762862) (lf 101717107859607) (lf 101717107859607)) (node (lf 974871) (lf 6494019600652427411464) (lf 974871) (lf 974871)) (node (lf 3178761) (lf 8781587024572645507120) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553314) (lf 1008889887468552216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126004372998078618) (lf 837769591349788726) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 9003056021156922195982) (lf 843877) (lf 843877)) (node (lf 3227973) (lf 1044949469739221052) (lf 3227973) (lf 3227973))) (node (node (lf 90068884532267570048622626) (lf 954849988058906654) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 141300197744825) (lf 8265096218100487585864) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449960491) (lf 7674647265562168016932) (lf 7449960491) (lf 7449960491)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 107212987334686) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 125358554259650) (lf 1044957718224109576) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449731119) (lf 1153011673150750756) (lf 7449731119) (lf 7449731119))) (node (node (lf 1450127) (lf 1008913531397734458) (lf 1450127) (lf 1450127)) (node (lf 102816619585683) (lf 927841584031383596) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 116012436029500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955258445145505848) (lf 1071950177185005610) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269907) (lf 8264925054926368129048) (lf 1269907) (lf 1269907)) (node (lf 31339772715033) (lf 1008901980485681198) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 9445561702846107680776) (lf 5973385241) (lf 5973385241)) (node (lf 3473695) (lf 1044932977064640562) (lf 3473695) (lf 3473695))) (node (node (lf 31339370061863) (lf 927828389891768350) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592303) (lf 954863184614424630) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 9002812830075578630164) (lf 7315693637) (lf 7315693637)) (node (lf 3539285) (lf 9445804926912800079934) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208302727) (lf 878307491728326696) (lf 11208302727) (lf 11208302727)) (node (lf 34637770711055) (lf 8264961092519480180776) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259986953) (lf 1044957720103157796) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944113) (lf 8781713118765142343716) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013756563) (lf 954876383787122766) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 105561169854508) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573321) (lf 1153049056546455635) (lf 123709085573321) (lf 123709085573321)) (node (lf 16779215084) (lf 8781713122063677227050) (lf 16779215084) (lf 16779215084))) (node (node (lf 999903581552427150) (lf 8264961083723387158552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115288719513) (lf 900822184887795764) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 8707800026287440527368) (lf 680011) (lf 680011)) (node (lf 3195179) (lf 1071957873766400056) (lf 3195179) (lf 3195179))) (node (node (lf 97318121824421) (lf 927828389891833886) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691372719) (lf 102262635069498) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 6789149506826970382372) (lf 1892455) (lf 1892455)) (node (lf 3195235) (lf 9445831971600308535400) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740205152083657170948) (lf 13087211564) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 96218744414351) (lf 8265042157312772997160) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668971721) (lf 950367284923760682) (lf 128107668971721) (lf 128107668971721)) (node (lf 13577380159482921353264) (lf 1062940778772791334) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 3691192343) (lf 8264852997332330070040) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 819750793317351470) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974708232082422267924) (lf 738665109706276872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8658034753) (lf 1062946276330930224) (lf 8658034753) (lf 8658034753))) (node (node (lf 88253503491431971867082756) (lf 7600959361861928157208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 67624193450027) (lf 109959216431156) (lf 67624193450027) (lf 67624193450027)) (node (lf 6510321741) (lf 765690006005432334) (lf 6510321741) (lf 6510321741)) (node (lf 3391803) (lf 9445804923614265196600) (lf 3391803) (lf 3391803))) (node (node (lf 101716705222793) (lf 7379562407478526738462) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362592317) (lf 8265069192104676802624) (lf 4362592317) (lf 4362592317)) (node (lf 66527500509225) (lf 6789194542823244169252) (lf 66527500509225) (lf 66527500509225)) (lf 3252619))) (node (node (node (lf 9961448981879698046982) (lf 13086851124) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 954858784151683116) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1062965522348212272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662549) (lf 9002803834970951778346) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825410069) (lf 837753097467297816) (lf 3825410069) (lf 3825410069)) (node (lf 135801968418983) (lf 819750797746552878) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 7674611221371986198536) (lf 1777863) (lf 1777863)) (node (lf 3293449) (lf 9003056039848619868208) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 6715371534432717832222) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738222026797) (lf 837769594302578742) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 6789140490831622602772) (lf 1892581) (lf 1892581)) (node (lf 3408201) (lf 1153035862406725692) (lf 3408201) (lf 3408201))) (node (node (lf 129205167055019) (lf 927828392710619166) (lf 129205167055019) (lf 129205167055019)) (node (lf 1153027620231119024) (lf 1008919572671742028) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726091) (lf 9445534696641506197540) (lf 15906726091) (lf 15906726091)) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060971) (lf 8264925063722461151272) (lf 61026184060971) (lf 61026184060971)) (node (lf 4899528711) (lf 1004393987374891044) (lf 4899528711) (lf 4899528711)) (node (lf 131407344877774) (lf 9445588739837034741796) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1450121) (lf 927848738507571264) (lf 1450121) (lf 1450121)) (node (lf 133053122240658) (lf 864793387331960876) (lf 133053122240658) (lf 133053122240658)) (node (lf 8781650092016033906830) (lf 129756532932668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007675) (lf 9445588743135569625130) (lf 1007675) (lf 1007675))) (node (node (lf 1269909) (lf 864774695634239512) (lf 1269909) (lf 1269909)) (node (lf 66524816023605) (lf 927837188803641390) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 1044909887320457224) (lf 8120901705) (lf 8120901705)) (node (lf 3293473) (lf 1153019369732145202) (lf 3293473) (lf 3293473))) (node (node (lf 57728185999399) (lf 783713200071098398) (lf 57728185999399) (lf 57728185999399)) (node (lf 4228341815) (lf 7600923351756606799930) (lf 4228341815) (lf 4228341815)) (node (lf 6778560549) (lf 7674674278363839266836) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 9445777908613570691140) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355835527) (lf 107214061027372) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 7822257249148155150376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 950352991003951142) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657936489) (lf 6494019617145101828134) (lf 8657936489) (lf 8657936489))) (node (node (lf 46730922074117) (lf 113262784872526) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339638464533) (lf 1008916274136809516) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329751240) (lf 1153052355081388115) (lf 123159329751240) (lf 123159329751240)) (node (lf 1720445434587955262) (lf 801737494722134064) (lf 1720445434587955262) (lf 1720445434587955262))) (node (node (lf 6510092319) (lf 837753098675372056) (lf 6510092319) (lf 6510092319)) (node (lf 105565532897448) (lf 1008908577555300404) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007643) (lf 8707908112678497615880) (lf 1007643) (lf 1007643)) (node (lf 3178801) (lf 8707718987882426777656) (lf 3178801) (lf 3178801))) (node (node (lf 101716705222823) (lf 6863008537417445982238) (lf 101716705222823) (lf 101716705222823)) (node (lf 105015911309471) (lf 954865383637680186) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040927463) (lf 6494019616045590200356) (lf 16040927463) (lf 16040927463)) (lf 3309929))) (node (node (node (lf 92919001325703) (lf 878307492130979886) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384971407) (lf 1008898681950797864) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262138234951729288) (lf 1044951123436044330) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679219) (lf 8781695105466144456742) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 756688303771942936) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 95662612316206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 972894631594852500) (lf 8560027915313891016712) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248813248) (lf 7231979457584931782704) (lf 17248813248) (lf 17248813248))) (node (node (lf 88255274414894044026257412) (lf 927825091357147160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 94905178124557991190806554) (lf 8053686324) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826975) (lf 8707655914397899292686) (lf 1826975) (lf 1826975)) (node (lf 3244351) (lf 1071961172301299772) (lf 3244351) (lf 3244351))) (node (node (lf 6789194545579406164104) (lf 8265006123018195828766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738222010417) (lf 1008911877701107776) (lf 35738222010417) (lf 35738222010417)) (node (lf 128108541542600) (lf 7674638258362913259556) (lf 128108541542600) (lf 128108541542600)) (lf 3449251))) (node (node (node (lf 10671480967) (lf 13087211572) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 102258474123308) (lf 35737416605737) (lf 35737416605737)) (node (lf 12249124504285802504260) (lf 122607895019576) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8121147447) (lf 8707664936990316838954) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 927825091356885016) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 7822257252446690033710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 6789194527430081380360) (lf 2023635) (lf 2023635)) (node (lf 3260687) (lf 9445795912016963928112) (lf 3260687) (lf 3260687))) (node (node (lf 100617059360903) (lf 756691603917439006) (lf 100617059360903) (lf 100617059360903)) (node (lf 11658630518499585720364) (lf 8265006136212335362102) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1925351) (lf 9002749779680795328532) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 1071986461069115452) (lf 3391821) (lf 3391821))) (node (node (lf 15704998059) (lf 92362466754600) (lf 15704998059) (lf 15704998059)) (node (lf 565315) (lf 123153356161100) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787)) (lf 878297595049787416)))) (node (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994319) (lf 900812289283096616) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512007) (lf 1004399484933111844) (lf 13490512007) (lf 13490512007)) (node (lf 131407076245678) (lf 8560226089090658467876) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 114361021612168) (lf 109964249628744) (lf 114361021612168) (lf 114361021612168)) (node (lf 31339638579237) (lf 954865381221548076) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 140751649374268) (lf 5436465229) (lf 5436465229)) (node (lf 16846315707) (lf 8560226092389193351210) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080563215) (lf 954846689523826712) (lf 2080563215) (lf 2080563215)) (node (lf 66524816023593) (lf 837769590141796404) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 7674701293364533772296) (lf 14564368585) (lf 14564368585)) (node (lf 3260709) (lf 9445588747533616136242) (lf 3260709) (lf 3260709))) (node (node (lf 57727649128485) (lf 7379481342685233922078) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638307647519) (lf 900822185156345914) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638241445) (lf 936830091722719252) (lf 15638241445) (lf 15638241445)) (node (lf 3490139) (lf 8781695128555888640080) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 102259078152236) (lf 1122313) (lf 1122313)) (node (lf 131403519221931) (lf 864783492532666408) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877768) (lf 950356289807319082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8657936433) (lf 792724797909237798) (lf 8657936433) (lf 8657936433))) (node (node (lf 10182981044251920580612) (lf 6198817661073102192664) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64325524299813) (lf 123151745384492) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728707) (lf 7010402333927667777544) (lf 1728707) (lf 1728707)) (node (lf 2105473) (lf 8560118009296671146032) (lf 2105473) (lf 2105473))) (node (node (lf 158336117375000) (lf 837753101628162072) (lf 158336117375000) (lf 158336117375000)) (node (lf 105565532782744) (lf 927847081589604404) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728715) (lf 6272631653468280750094) (lf 1728715) (lf 1728715)) (node (lf 3391797) (lf 9445615772429915291704) (lf 3391797) (lf 3391797))) (node (node (lf 128105521160359) (lf 819742001653530654) (lf 128105521160359) (lf 128105521160359)) (node (lf 864796144299327662) (lf 7822320312737077985344) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16040911015) (lf 7010528450110397169700) (lf 16040911015) (lf 16040911015)) (lf 3375473))) (node (node (node (lf 13490135177) (lf 107214597963828) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 954855488033030184) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302231115) (lf 1098994318964588586) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 6789194546121779052586) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 756688305382555672) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 95665565106222) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 6789149491433807593480) (lf 974937) (lf 974937)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163))) (node (node (lf 15302197413) (lf 7822347312344609701912) (lf 15302197413) (lf 15302197413)) (node (lf 102816351084699) (lf 1008922871206674484) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958062288) (lf 1062927584633257998) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440961) (lf 1044942872669356092) (lf 3440961) (lf 3440961))) (node (node (lf 8560118009301034123400) (lf 7822320294045380313118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8657575997) (lf 109959216463944) (lf 8657575997) (lf 8657575997)) (node (lf 128108541313192) (lf 9002803831672416895012) (lf 128108541313192) (lf 128108541313192)) (lf 3187075))) (node (node (node (lf 13892837519) (lf 954870335600754742) (lf 13892837519) (lf 13892837519)) (node (lf 11215908654132681343016) (lf 113254932578348) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12322920481182758551622) (lf 1044957721445335096) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 135805928259766) (lf 8707691958588081111082) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972861642219094152) (lf 783709901536215064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515577) (lf 7600923345159537033262) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 8560081958509419560968) (lf 2023623) (lf 2023623)) (node (lf 3277077) (lf 7674674294856513683506) (lf 3277077) (lf 3277077))) (node (node (lf 1035923583082487942) (lf 756691606870229022) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925315) (lf 765693304540315668) (lf 1925315) (lf 1925315)) (node (lf 3408207) (lf 1153055653616320572) (lf 3408207) (lf 3408207))) (node (node (lf 59926672416811) (lf 900812289283031080) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 7315742797) (lf 9445561718239270469668) (lf 7315742797) (lf 7315742797)) (lf 878307490654584856))))) (node (node (node (node (node (lf 90119) (lf 878294296917508126) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 92367030157352) (lf 59926672416805) (lf 59926672416805)) (node (lf 116561655931074) (lf 936823494854443016) (lf 116561655931074) (lf 116561655931074)) (node (lf 909415) (lf 1062939679261163556) (lf 909415) (lf 909415))) (node (node (lf 113811198828687) (lf 107214866579514) (lf 113811198828687) (lf 113811198828687)) (node (lf 105564995961000) (lf 864791188308672556) (lf 105564995961000) (lf 105564995961000)) (node (lf 131405666967755) (lf 122608297689148) (lf 131405666967755) (lf 131405666967755)) (node (lf 113643749955258445950943288) (lf 936842186350624810) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 783709903146827800) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 8265042160611307880494) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 7674674271766769500168) (lf 6510288981) (lf 6510288981)) (node (lf 3490073) (lf 855781789896507442) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174565) (lf 864777994169057310) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356211743) (lf 7822347328837284118582) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852597349) (lf 801722101559345172) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 9003056047545201262654) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 107213658423336) (lf 4765048839) (lf 4765048839)) (node (lf 34637770743823) (lf 92367030222888) (lf 34637770743823) (lf 34637770743823)) (node (lf 1646665) (lf 950373881590972452) (lf 1646665) (lf 1646665)) (node (lf 7449976881) (lf 8707908128071660404772) (lf 7449976881) (lf 7449976881))) (node (node (lf 10403094675) (lf 116561319460940) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 927847081589604396) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448841) (lf 1071979320820219984) (lf 5436448841) (lf 5436448841)) (node (lf 17248985325) (lf 8707908131370195288106) (lf 17248985325) (lf 17248985325))) (node (node (lf 999886538786652302) (lf 7379517368183718068248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94300641436780481776779288) (lf 1008906378532012084) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 761931) (lf 8560172030501967134728) (lf 761931) (lf 761931)) (node (lf 3227943) (lf 936849882932019256) (lf 3227943) (lf 3227943))) (node (node (lf 57728186064937) (lf 864777994169122846) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691405495) (lf 927843783054819386) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443547813) (lf 9445777882225291624468) (lf 16443547813) (lf 16443547813)) (node (lf 3473761) (lf 8781713156148537688168) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205152082650513412) (lf 113262784528428) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458762415) (lf 900812289551695912) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455598217) (lf 116009885728810) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657707057) (lf 855775192826740774) (lf 8657707057) (lf 8657707057))) (node (node (lf 116558434312338) (lf 7379409281792660979736) (lf 116558434312338) (lf 116558434312338)) (node (lf 93091568007182266614972436) (lf 1008922871206674476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400632900) (lf 6272631650169745866760) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1056833) (lf 882802288551755824) (lf 1056833) (lf 1056833))) (node (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 67624059232307) (lf 927851479636181044) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056347) (lf 8707601871202370748430) (lf 2056347) (lf 2056347)) (node (lf 3522871) (lf 8781713129760258621496) (lf 3522871) (lf 3522871))) (node (node (lf 101716168319113) (lf 7822257243650597011486) (lf 101716168319113) (lf 101716168319113)) (node (lf 1581121) (lf 1008911876090331200) (lf 1581121) (lf 1581121)) (node (lf 8121032777) (lf 9002776810074652622884) (lf 8121032777) (lf 8121032777)) (lf 3506545))) (node (node (node (lf 5033517067) (lf 109955995041827) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959783715618958) (lf 900815587817930796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921925) (lf 1004417077924724784) (lf 44535388921925) (lf 44535388921925)) (node (lf 64328208916533) (lf 8560081977201117233194) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1677910025) (lf 783709901133545496) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669479) (lf 7600878309163263246382) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557378146326) (lf 765686707470549000) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3211529) (lf 9445669811227397324848) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 756691601769955358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126004372998013082) (lf 7600896327959819272246) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876645) (lf 6272631656766815633428) (lf 876645) (lf 876645)) (node (lf 3293509) (lf 1062963868517138492) (lf 3293509) (lf 3293509))) (node (node (lf 90068884478223274941366282) (lf 1008893184392658974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197744817) (lf 954873080219074632) (lf 141300197744817) (lf 141300197744817)) (node (lf 109412288176133265261412394) (lf 8707664933691781955620) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 878301993499017246) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 7379481348182792060968) (lf 26941189349415) (lf 26941189349415)) (node (lf 1630279) (lf 950352989393338382) (lf 1630279) (lf 1630279)) (node (lf 7449960527) (lf 8560145024297365651492) (lf 7449960527) (lf 7449960527))) (node (node (lf 1712271) (lf 107214866939962) (lf 1712271) (lf 1712271)) (node (lf 133603213631667) (lf 954863182198259756) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 122609505796156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955257345633878072) (lf 1098971775351881770) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1532059) (lf 783709906099617816) (lf 1532059) (lf 1532059)) (node (lf 66524279136297) (lf 95665565302830) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288969) (lf 855758700152324104) (lf 6510288969) (lf 6510288969)) (node (lf 3490079) (lf 1062947375842558002) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663433) (lf 954849988058644510) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592287) (lf 1008906380142968886) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 9445534687845413175316) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 9445831948510564352062) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 927848736896958504) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585063) (lf 819747499211669544) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 1062965521542905892) (lf 57729796874309) (lf 57729796874309)) (node (lf 8657952849) (lf 9003074047650059616292) (lf 8657952849) (lf 8657952849))) (node (node (lf 7748434236364146507923) (lf 1008919579315667022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 109956263641132) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448521) (lf 1153049062116687976) (lf 14027448521) (lf 14027448521)) (node (lf 17181868268) (lf 9003074050948594499626) (lf 17181868268) (lf 17181868268))) (node (node (lf 8191210140077751713934) (lf 819738703118647320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107875993) (lf 102259682132020) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007699) (lf 8781587002582412951560) (lf 1007699) (lf 1007699)) (node (lf 3244331) (lf 1098979471933276216) (lf 3244331) (lf 3244331))) (node (node (lf 101716168335525) (lf 954849988058710046) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691372703) (lf 7822347331036307374138) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274567) (lf 747687702123823140) (lf 7047274567) (lf 7047274567)) (lf 3228003))) (node (node (node (lf 10268778631) (lf 107214061076526) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971431) (lf 900812292504485928) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 950373881993625642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577380159482652917808) (lf 1071947978161750054) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 3691241495) (lf 711652312061558808) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508519) (lf 837765192095268910) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 7010501413119470108680) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926620958785) (lf 1071953475719888944) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414894044227608610) (lf 7822320290746845429784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 32439015923739) (lf 113254932774964) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 8707628892800135020558) (lf 6241820749) (lf 6241820749)) (node (lf 3244349) (lf 9445831945212029468728) (lf 3244349) (lf 3244349))) (node (node (lf 128105521225897) (lf 864777994974527518) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738356228145) (lf 927847084408291392) (lf 35738356228145) (lf 35738356228145)) (node (lf 108807751456828358694338600) (lf 792723698397610020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375481))) (node (node (node (lf 9961593105863866925062) (lf 113262784528436) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3288719405) (lf 1008901980485435436) (lf 3288719405) (lf 3288719405)) (node (lf 12249052440094493458500) (lf 1062972119417978928) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16443547861) (lf 9445525692740786323498) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 864774695634173976) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 7084387489496965791790) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 8560054936911655288840) (lf 2023641) (lf 2023641)) (node (lf 3326217) (lf 9445777897618454413360) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196615) (lf 6862945487022662680606) (lf 96218610196615) (lf 96218610196615)) (node (lf 33539064504365) (lf 7379562420672666271798) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 738671706776043540) (lf 1925349) (lf 1925349)) (node (lf 3424585) (lf 1062977062656868412) (lf 3424585) (lf 3424585))) (node (node (lf 12483674283) (lf 954849990474891294) (lf 12483674283) (lf 12483674283)) (node (lf 140750441922744) (lf 113257751363660) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726059) (lf 828752495416639524) (lf 15906726059) (lf 15906726059)) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 107212987531294) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994343) (lf 783718702192640040) (lf 34637904994343) (lf 34637904994343)) (node (lf 6912860231) (lf 950352990869733412) (lf 6912860231) (lf 6912860231)) (node (lf 131407344877742) (lf 7674728330355460833316) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1712265) (lf 954870336271843392) (lf 1712265) (lf 1712265)) (node (lf 133053390676114) (lf 900822184887795756) (lf 133053390676114) (lf 133053390676114)) (node (lf 1712209) (lf 129757338239036) (lf 1712209) (lf 1712209)) (node (lf 2056435) (lf 7674728333653995716650) (lf 2056435) (lf 2056435))) (node (node (lf 1261716) (lf 900803493190074392) (lf 1261716) (lf 1261716)) (node (lf 66524279119913) (lf 8265096203806836424750) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973286937) (lf 1062924286098374664) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 8560145031993947045938) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 6715398556030482104350) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576082975) (lf 7822284280641524072506) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906709733) (lf 8707691946493453205524) (lf 15906709733) (lf 15906709733)) (node (lf 3539287) (lf 9003074065242245660740) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 13086654508) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 8264979106917989695528) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 1004399485067329574) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726417) (lf 765703200144965670) (lf 7315726417) (lf 7315726417))) (node (node (lf 46732801155093) (lf 1008922877850550356) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 109959216431148) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1153052361456877678) (lf 1728595) (lf 1728595)) (node (lf 1720445434587889726) (lf 8707664940288851722288) (lf 1720445434587889726) (lf 1720445434587889726))) (node (node (lf 6510092313) (lf 7600896311467144855576) (lf 6510092313) (lf 6510092313)) (node (lf 105565532897432) (lf 102262634922036) (lf 105565532897432) (lf 105565532897432)) (node (lf 12765696388744587329562) (lf 8781695088973470040072) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3211569) (lf 8781505964177399201848) (lf 3211569) (lf 3211569))) (node (node (lf 97318121824393) (lf 7084369466302363254814) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015911243935) (lf 1008908579166224442) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577798375) (lf 6567806592340562624548) (lf 16577798375) (lf 16577798375)) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 927848737299611694) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105872015) (lf 92367030419496) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769480) (lf 1062942977796235306) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 9445777892120896274470) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 6862945483724127797272) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 927837185984856110) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109332) (lf 8707601867903835865096) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162371) (lf 8560145030894435418160) (lf 3162371) (lf 3162371))) (node (node (lf 1376421) (lf 954846689524023320) (lf 1376421) (lf 1376421)) (node (lf 105015911276715) (lf 954876376337989684) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 8707691943194918322190) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 1098982770468175932) (lf 3309887) (lf 3309887))) (node (node (lf 8560118009301034123428) (lf 864777997927317534) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362575929) (lf 927851479636213832) (lf 4362575929) (lf 4362575929)) (node (lf 128108541542568) (lf 8560081973902582349860) (lf 128108541542568) (lf 128108541542568)) (lf 3473785))) (node (node (node (lf 11745222791) (lf 878304194132918326) (lf 11745222791) (lf 11745222791)) (node (lf 3288703017) (lf 105557411659820) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 950363987328352312) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 828755793951522858) (lf 974903) (lf 974903))) (node (node (lf 101715094446217) (lf 954846689523761176) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 8264979110216524578862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 792708305234821128) (lf 1728663) (lf 1728663)) (node (lf 3293455) (lf 9445804919216218685488) (lf 3293455) (lf 3293455))) (node (node (lf 127005875364007) (lf 7600815249972386922526) (lf 127005875364007) (lf 127005875364007)) (node (lf 1423171021246464044) (lf 864791192066850870) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1990887) (lf 9445471637450629873684) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 1099008059235991612) (lf 3457357) (lf 3457357))) (node (node (lf 128655344124075) (lf 819747494782402600) (lf 128655344124075) (lf 128655344124075)) (node (lf 581699) (lf 954876378753957966) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 8707691955289546227748) (lf 16846250155) (lf 16846250155)) (lf 107212584681496)))) (node (node (node (node (lf 1105927) (lf 107212987891742) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 92364077432872) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503843527) (lf 1004400584444756004) (lf 15503843527) (lf 15503843527)) (node (lf 1076488969238724782) (lf 8707800041680603316260) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 927851487487967304) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1008908577555300396) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412361) (lf 140752454680636) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250171) (lf 8707800044979138199594) (lf 16846250171) (lf 16846250171))) (node (node (lf 4228112399) (lf 1008889885857579032) (lf 4228112399) (lf 4228112399)) (node (lf 66524816023577) (lf 864791188308672564) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 8560145008904202862600) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 9445777898717966041138) (lf 3309861) (lf 3309861))) (node (node (lf 31338833158153) (lf 7600842271570151194654) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309039) (lf 7600959380553625829434) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1062930883168141332) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 9445777915210640457808) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 107214866432044) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015240155303) (lf 7600923341861002149928) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485861384) (lf 1004399485335765034) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315529777) (lf 7674638259462424887334) (lf 7315529777) (lf 7315529777))) (node (node (lf 10182981059645083369476) (lf 711652306961285144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325524299797) (lf 8053686316) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990867) (lf 7674485120582419595272) (lf 1990867) (lf 1990867)) (node (lf 1056889) (lf 8707691961886615994416) (lf 1056889) (lf 1056889))) (node (node (lf 303139) (lf 7379562404179991855128) (lf 303139) (lf 303139)) (node (lf 1531963) (lf 954868679756480564) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 6493992582353198022670) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 9445669815625443835960) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402121) (lf 7084387480700872769566) (lf 128104447402121) (lf 128104447402121)) (node (lf 864796144299327646) (lf 8265042170506912530496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781927) (lf 7231889378995314442276) (lf 16577781927) (lf 16577781927)) (lf 3408241))) (node (node (node (lf 13490266249) (lf 107214866432052) (lf 13490266249) (lf 13490266249)) (node (lf 7010555477762724118670) (lf 1008898683561574440) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181279307) (lf 1153037514493132842) (lf 7181279307) (lf 7181279307)) (node (lf 66528306159701) (lf 792726996932493354) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282224791) (lf 7600815246673852039192) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 6863008546213539004462) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 747672308961034248) (lf 729111) (lf 729111)) (node (lf 3482023) (lf 8707746005082144538672) (lf 3482023) (lf 3482023))) (node (node (lf 1867941) (lf 927825094175735832) (lf 1867941) (lf 1867941)) (node (lf 138001260109995) (lf 116556286296116) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668568) (lf 1071934784022216718) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522881) (lf 1062957271447273532) (lf 3522881) (lf 3522881))) (node (node (lf 8560118009301034107016) (lf 8265042151815214858270) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362543153) (lf 7822347338732888768584) (lf 4362543153) (lf 4362543153)) (node (lf 128108407095464) (lf 9445525689442251440164) (lf 128108407095464) (lf 128108407095464)) (lf 3219847))) (node (node (node (lf 13892968591) (lf 1008913531129298998) (lf 13892968591) (lf 13892968591)) (node (lf 106114751783081) (lf 116553870114860) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322785372643846045710) (lf 1062972119954849848) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 70926621122665) (lf 9002839863767970807850) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 972878684850667668) (lf 6715398552731947221016) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630359) (lf 8707655911099364409352) (lf 1630359) (lf 1630359)) (node (lf 3293461) (lf 8707691962986127622194) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981128999046) (lf 783713199668428830) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356244527) (lf 900819989085880374) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990851) (lf 7674611227969055965204) (lf 1990851) (lf 1990851)) (node (lf 3440975) (lf 7674728344649111994430) (lf 3440975) (lf 3440975))) (node (node (lf 33538124898341) (lf 92364077367336) (lf 33538124898341) (lf 33538124898341)) (node (lf 1613893) (lf 950352988990685192) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 855774093315112996) (lf 7315497005) (lf 7315497005)) (lf 107212584878104))))) (node (node (node (node (node (lf 548875) (lf 107212987269150) (lf 548875) (lf 548875)) (node (lf 59927477755949) (lf 783718697629237288) (lf 59927477755949) (lf 59927477755949)) (node (lf 125357748953282) (lf 950373879711924232) (lf 125357748953282) (lf 125357748953282)) (node (lf 909391) (lf 1071946878650122276) (lf 909391) (lf 909391))) (node (node (lf 927837191354310790) (lf 927848738104918074) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466419) (lf 900819985864507436) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 116011630624828) (lf 131405666967695) (lf 131405666967695)) (node (lf 113643749955258445950812216) (lf 1044928579018129450) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959676955) (lf 7600842268271616311320) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558553) (lf 900815591039369262) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 8560117987306438590472) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 882803388063383602) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 900806791724892190) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592311) (lf 927841586850152502) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 7010564470111323176980) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 9445777905315035807806) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 878301994170105896) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585067) (lf 7379517376979811090472) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729259987013) (lf 1004417077119418404) (lf 57729259987013) (lf 57729259987013)) (node (lf 8657952873) (lf 8781695104366632828964) (lf 8657952873) (lf 8657952873))) (node (node (lf 12013707411) (lf 123158389325900) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 954868679756480556) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 1153044114113036368) (lf 6510223437) (lf 6510223437)) (node (lf 17181917428) (lf 8781695107665167712298) (lf 17181917428) (lf 17181917428))) (node (node (lf 999903581552459926) (lf 7600878297068635340824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94300641436780481642561560) (lf 100063611633716) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1007709) (lf 8707745983091911983112) (lf 1007709) (lf 1007709)) (node (lf 3309863) (lf 1044936275599523896) (lf 3309863) (lf 3309863))) (node (node (lf 57727649128457) (lf 900806791724957726) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405487) (lf 954865381221695546) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369543845) (lf 6272640672762163413028) (lf 15369543845) (lf 15369543845)) (node (lf 3490145) (lf 9445795942803289505896) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869319544422404) (lf 116561319460908) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403519221903) (lf 7600959370658021179432) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906181) (lf 122606955495466) (lf 128107668906181) (lf 128107668906181)) (node (lf 13577380159482921549904) (lf 936839987327369254) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1237015) (lf 711652309108768792) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 116556286296108) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 6493992579054663139336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657838145) (lf 936845484885508144) (lf 8657838145) (lf 8657838145))) (node (node (lf 29140078370853) (lf 864774699392434200) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 954873077803057204) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021966727823514) (lf 9445471634152094990350) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3211577) (lf 9003074058645175894072) (lf 3211577) (lf 3211577))) (node (node (lf 128105521160357) (lf 8264979101420431556638) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356260921) (lf 105561169952832) (lf 35738356260921) (lf 35738356260921)) (node (lf 8121032745) (lf 9445498667844487168036) (lf 8121032745) (lf 8121032745)) (lf 3277173))) (node (node (node (lf 1171471) (lf 109955995164724) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 95662612267052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 1044951123838697520) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724918087124272316468) (lf 8707655929791062081578) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759301641) (lf 83566373732376) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642841255) (lf 7822239238048180518958) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 7010528434717234380808) (lf 1777875) (lf 1777875)) (node (lf 3227913) (lf 8707908134668730171440) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 6420223629252828135454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1126002723126591642) (lf 7822257256844736544822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 6493992585651732906004) (lf 876647) (lf 876647)) (node (lf 3342661) (lf 1071971067906097212) (lf 3342661) (lf 3342661))) (node (node (lf 90068884532266470469812234) (lf 86869472280606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 141300197695665) (lf 1008916275747618888) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 8781451909986754379812) (lf 16040960235) (lf 16040960235)) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 878304192522305566) (lf 1597587) (lf 1597587)) (node (lf 34637904994347) (lf 7600842277067709333544) (lf 34637904994347) (lf 34637904994347)) (node (lf 5302198343) (lf 1004403881503293454) (lf 5302198343) (lf 5302198343)) (node (lf 7449731119) (lf 8707718976887310499876) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026924169) (lf 900827140743299136) (lf 14026924169) (lf 14026924169)) (node (lf 102266796662930) (lf 1008906378532012076) (lf 102266796662930) (lf 102266796662930)) (node (lf 8781650092566125297806) (lf 127557509644348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056315) (lf 1153014971685634090) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 819738698689445912) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136281) (lf 7822347324439237607470) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120967257) (lf 882780298319200264) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 1071954575231516722) (lf 3244321) (lf 3244321))) (node (node (lf 57727649128487) (lf 1008893184392396830) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148527) (lf 7379562422871689527354) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852564549) (lf 828743699323617300) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 8707800059272789360708) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134610055) (lf 1008913530189774888) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 7084387486198430908456) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 1062972118612672548) (lf 44535120437257) (lf 44535120437257)) (node (lf 8657952817) (lf 9445795905419894161444) (lf 8657952817) (lf 8657952817))) (node (node (lf 1220629) (lf 113257751363619) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 927851479636181036) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206735) (lf 1153049062921994344) (lf 15101206735) (lf 15101206735)) (node (lf 8657952831) (lf 9445795908718429044778) (lf 8657952831) (lf 8657952831))) (node (node (lf 4362330137) (lf 7084387477402337886232) (lf 4362330137) (lf 4362330137)) (node (lf 106115288604825) (lf 927843783054671924) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007691) (lf 9002947931467330224136) (lf 1007691) (lf 1007691)) (node (lf 3309867) (lf 1153022668267028536) (lf 3309867) (lf 3309867))) (node (node (lf 92919941079177) (lf 1008893184392462366) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691307167) (lf 927843785873408058) (lf 106115691307167) (lf 106115691307167)) (node (lf 7047274535) (lf 7674593222366639472676) (lf 7047274535) (lf 7047274535)) (lf 3309923))) (node (node (node (lf 11342520455) (lf 878301994572759086) (lf 11342520455) (lf 11342520455)) (node (lf 105015105904783) (lf 927833887450169384) (lf 105015105904783) (lf 105015105904783)) (node (lf 7969930299079227113608) (lf 1004417077522071594) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13577380158383141290032) (lf 1153012772662378534) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10268893331) (lf 756688303235072024) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 864786790262145070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 7231862342004387381256) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657838145) (lf 1098975073886765104) (lf 8657838145) (lf 8657838145))) (node (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665754) (lf 116553870311476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 792711603769704462) (lf 1843423) (lf 1843423)) (node (lf 3309885) (lf 1044939574134423612) (lf 3309885) (lf 3309885))) (node (node (lf 128104984289417) (lf 7600923336363444011038) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362592313) (lf 8265096213702441074752) (lf 4362592313) (lf 4362592313)) (node (lf 128108608430249) (lf 7010555471708161441828) (lf 128108608430249) (lf 128108608430249)) (lf 3408249))) (node (node (node (lf 9961593105864873598986) (lf 116561319460916) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288719401) (lf 95665565057068) (lf 3288719401) (lf 3288719401)) (node (lf 12249124497688531386436) (lf 122607492366386) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 134706416615636) (lf 801734196187250730) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3825410057) (lf 900803493190008856) (lf 3825410057) (lf 3825410057)) (node (lf 135802505322663) (lf 7379535394676855488558) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 8707628889501600137224) (lf 1777815) (lf 1777815)) (node (lf 3162383) (lf 8781713125362212110384) (lf 3162383) (lf 3162383))) (node (node (lf 100616656707719) (lf 7084306415907579953182) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738221977645) (lf 864791189114060854) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 7010501419716539875348) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 1071984262045827132) (lf 3457353) (lf 3457353))) (node (node (lf 128655344124075) (lf 1008893186003435550) (lf 128655344124075) (lf 128655344124075)) (node (lf 140750441922736) (lf 1008922871206674508) (lf 140750441922736) (lf 140750441922736)) (node (lf 16846282987) (lf 7010591500505180471332) (lf 16846282987) (lf 16846282987)) (lf 878288798956634136)))) (node (node (node (node (lf 2483200005) (lf 927848736225869854) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 837761893560385576) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181895) (lf 1004396186398179364) (lf 5302181895) (lf 5302181895)) (node (lf 1076488969238724782) (lf 8560172045895129923620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1712305) (lf 1008913531800387648) (lf 1712305) (lf 1712305)) (node (lf 1089973376620322962) (lf 102259682132012) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 44535523156041) (lf 134155384815676) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056427) (lf 8560172049193664806954) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 83567984410648) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 954858786567913518) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901657) (lf 1071931485487333384) (lf 8120901657) (lf 8120901657)) (node (lf 3195173) (lf 8707718984583891894322) (lf 3195173) (lf 3195173))) (node (node (lf 31339370061861) (lf 6862972508620426952734) (lf 31339370061861) (lf 31339370061861)) (node (lf 4228341807) (lf 8265006138411358617658) (lf 4228341807) (lf 4228341807)) (node (lf 16443580645) (lf 9002839851673342902292) (lf 16443580645) (lf 16443580645)) (node (lf 3359067) (lf 9445804930211334963268) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 107214597963820) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155307) (lf 837761897721184296) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877828) (lf 1004403883113906214) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726385) (lf 8707628905994274553894) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801122309) (lf 116561319755860) (lf 46732801122309) (lf 46732801122309)) (node (lf 64325255864341) (lf 113254932774956) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 6051171642093026263048) (lf 696403) (lf 696403)) (node (lf 1720445434319454270) (lf 9445534703238575964208) (lf 1720445434319454270) (lf 1720445434319454270))) (node (node (lf 158333969612824) (lf 7822257240352062128152) (lf 158333969612824) (lf 158333969612824)) (node (lf 101717040758936) (lf 900825483422728244) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056415) (lf 9445777875628221857800) (lf 2056415) (lf 2056415)) (node (lf 3244337) (lf 9002866893062316474424) (lf 3244337) (lf 3244337))) (node (node (lf 128104984289447) (lf 7822239229252087496734) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015642808479) (lf 900825483691229248) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638257863) (lf 6789167521225479897124) (lf 15638257863) (lf 15638257863)) (lf 3391851))) (node (node (node (lf 110512261111943) (lf 1008913530592428078) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 927833890268758056) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443753096) (lf 1062965521945559082) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 9445804913718660546598) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 7084306412609045069848) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 954858784151732270) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 9445471630853560107016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 8707718983484380266544) (lf 3252619) (lf 3252619))) (node (node (lf 15302197413) (lf 1008889885857775640) (lf 15302197413) (lf 15302197413)) (node (lf 105015911211163) (lf 1008919572671742004) (lf 105015911211163) (lf 105015911211163)) (node (lf 12987084341976316444752) (lf 936826793187835918) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3350935) (lf 1153025966801928252) (lf 3350935) (lf 3350935))) (node (node (lf 8560081976655523119240) (lf 900806791993557022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 70922862567481) (lf 954873077803089992) (lf 70922862567481) (lf 70922862567481)) (node (lf 1049465172316979368) (lf 8707655926492527198244) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3506553))) (node (node (node (lf 13892706439) (lf 878307492667850806) (lf 13892706439) (lf 13892706439)) (node (lf 4362477613) (lf 109955995041836) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806735) (lf 1004407182856798264) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880247) (lf 7010591503803715354666) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428007061) (lf 1008889885857513496) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 837765196256067630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 7010555456314998652936) (lf 1827015) (lf 1827015)) (node (lf 3391763) (lf 828760191998033970) (lf 3391763) (lf 3391763))) (node (node (lf 819750800968704134) (lf 7822176178857304195102) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1423172670715232300) (lf 900819986133090358) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1892547) (lf 6494019607249497178132) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 1153051255569743932) (lf 3490125) (lf 3490125))) (node (node (lf 26941055131685) (lf 837761893560320040) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 1008919574282502222) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 8781478931584518651940) (lf 15772246187) (lf 15772246187)) (lf 878301993096364056)))) (node (node (node (node (lf 1006706695) (lf 107213658357800) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743847) (lf 927833887449972776) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893165191) (lf 1004403882979688484) (lf 13893165191) (lf 13893165191)) (node (lf 7449976937) (lf 8781587017975575740452) (lf 7449976937) (lf 7449976937))) (node (node (lf 3422724115) (lf 1008916280780783688) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 102262634922028) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 1044939574134595646) (lf 5436465225) (lf 5436465225)) (node (lf 17249034485) (lf 8781587021274110623786) (lf 17249034485) (lf 17249034485))) (node (node (lf 10551816850382935736334) (lf 83570937200664) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 66524279021593) (lf 900819985864507444) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 8781505937789120135176) (lf 15101272265) (lf 15101272265)) (node (lf 3326245) (lf 9445795913116475555890) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999397) (lf 8264925058224903012382) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228309023) (lf 7822320309438543102010) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 1098959680723976212) (lf 15906676933) (lf 15906676933)) (node (lf 3375457) (lf 8781713142954398154832) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 107215269134380) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 7822284270745919422504) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 950357389318963242) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657903697) (lf 8560081975002093977638) (lf 8657903697) (lf 8657903697))) (node (node (lf 10268876947) (lf 711652307498156056) (lf 10268876947) (lf 10268876947)) (node (lf 64324987297813) (lf 954876376337989676) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 8781289765007005958152) (lf 1728659) (lf 1728659)) (node (lf 8658034785) (lf 9002839867066505691184) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 864774696439644184) (lf 319523) (lf 319523)) (node (lf 34638710399027) (lf 1008911876090232884) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728667) (lf 6789140487533087719438) (lf 1728667) (lf 1728667)) (node (lf 3408183) (lf 8707908139066776682552) (lf 3408183) (lf 3408183))) (node (node (lf 101716705222821) (lf 7379535385880762466334) (lf 101716705222821) (lf 101716705222821)) (node (lf 864796144299262110) (lf 900825486644019264) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15503777959) (lf 7674611236765148987428) (lf 15503777959) (lf 15503777959)) (lf 3441009))) (node (node (node (lf 110512261243017) (lf 105557411659811) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715651750) (lf 95661001654316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5167996939) (lf 1004403883784994864) (lf 5167996939) (lf 5167996939)) (node (lf 64329148440629) (lf 7010555475006696325162) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282159239) (lf 7822176175558769311768) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091735) (lf 7084369475098456277038) (lf 105015777091735) (lf 105015777091735)) (node (lf 974919) (lf 7674593206973476683784) (lf 974919) (lf 974919)) (node (lf 3514795) (lf 8560226095687728234544) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 855786745484361882) (lf 123153356161076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589668560) (lf 1152999578522845198) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 1071964470836232252) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 900806794946347038) (lf 32438747504683) (lf 32438747504683)) (node (lf 96718788228421268288241712) (lf 8265069196502723313736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 6789203550022498926628) (lf 1925227) (lf 1925227)) (lf 3416479))) (node (node (node (lf 96217938911367) (lf 107214598504502) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702697) (lf 123151745187884) (lf 11879702697) (lf 11879702697)) (node (lf 12322920481182758551566) (lf 1071979319209607224) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66528306077753) (lf 9445561721537805353002) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969822186296669536392) (lf 6862972505321892069400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813353) (lf 864786794020339758) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023575) (lf 801715504489578504) (lf 2023575) (lf 2023575)) (node (lf 3375385) (lf 8781478939281100046386) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531652230) (lf 86864908615710) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35738356244511) (lf 954863182198439990) (lf 35738356244511) (lf 35738356244511)) (node (lf 1089999768121016514) (lf 6567833605142233874452) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3457359) (lf 8560172060188781084734) (lf 3457359) (lf 3457359))) (node (node (lf 59926403964965) (lf 927833887449907240) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734412161093) (lf 1004403881100640264) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906717924) (lf 882795691481989156) (lf 15906717924) (lf 15906717924)) (lf 927848735823216664))))))
set_option maxRecDepth 524288 in
private def p30941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a416b8fc920ee133a7e4c0a905ae15d414844cf99f202a416b821502fa06ec8248ceb091334447fe8cd103ee0b5c26787150fb61ca42448063197a3f2412a8d2d1a363ec62f18fb0a09334a467c9055015112267fe8cd1040604f40f284890bc60d048248d2c842b082c10a817f001600c414b8cbd0af208448334215841615cc2dd81f51a5a084c67540a999f2337c054820b1fda086410a8d2d1a3617cc1aa81f4815333e405487db0e2a411668884cf9ffa334409e820304a634bc32a90451a5616340a6814f1a3e006c69185a3099e19ba822c65520ea3ff4668813d180e30242ce85ab0296053c68f85930b123ebc6918d2905b60fdc2678447081116ae2ce8ffd19a2006c00b8d2319820fdc267840a84a704f42c882bb029902a666f8cf901521ca43908ffd19a204f4163907902c216ac2b385b1000a008c6968cbd0792079467585f304a618521e4cffd20fe3342054ccdf19f23ff466880a9051e0a4c32a8d2f20fe3ff46688591067a04f48228ceb06aa346c68883c9057641ec0a650458e521c840f181e10ace00140b240a98e5233e47fe8cd1027a003c0538cc1002e02a483e82910ade194432a8d2f0b220afc0a8871b0f721f1c7fe8cd1057e1644822507d9ffa334483e907f8406344283ec33d1ffa33446608017027a078c67583551a36344468f83c920f6052a054cffd19a2029c66080170e521c8466f8cf9027a15942b3816302ca00140118cbd01520cf42448ceb06aa346c6888d1f04060f240a8907b8e321f2c50bc74d06e1122609e81f703c102a62ef8ffd19a2029c66080a9015633e460482910ade15d432b86551a5e0afc24481d7140e285c0f98ceb0bc634b412d8d1b0722049c4b4506783ea33aa244cffd19a20afc2ef8c071812419c0fa8ceb0bc634b430b84890a02174c223851b1a46130c56b50679ffa334409e85df03e633ac2f181f71a5a078412d90671a3541e67fe8cd1027a0b1c16b8cdf0306058a83bc00b051d41d616c80a9052541ce2cc833306760b6416d80f720e3111c28085b70bb141be28d8500a0db00dc0be4d019ffa33446888d1f05420aec6808d2f05ae41ae32a8faea0d316ec0188fc8a0cf0d04688506582821c84394816520c700140f25061a0ae076a82fcd2d04b632f2827d04f1a5141763f187cca0b71a641b350598af2185236ac6d50011415e2cd815ca0ab093482750538b6618523e4c20b0e0e008c68d87c902c9414632a8d2ea09f18ac696504d8be6094c0f8504b8f961d323e4c5b104a234b2383c20b027e0b2c0b181610b62008c696825319791b862fa85468db70d041b846698dc21c1a05ec669017a1b6c3e45045a08a19a2824c2571a35411e2dc85d4a08b1304261840b1a45410e1fb840aa08300dc280503f806205ea81ec5a502ad40ee2b487230fba1eaa81ccd11055e0ac46608d2f206f029c80750358fb61c82819c5a102ad402e2d985d48daf1b5c39247118f721c427fed00b19f205742cd85a11ffa34a2818c5e103c540be12d8614a05b17a42f58546a057179c30a50298cb21aaa813c3fb0a8d40963ee872aa04715cc0f85021846a07ba800c21f200233aa80fc10d06c54006105822d200140760e19018a0370fdc2d384068dfb17b40f946db8db61bf280cc59b02ad405e3ed8728a017402c69590158b420572805d00b1a0a05742cd85a51a5234bc80a8ceb202e0ac468850179a5e19fc6888201150140560ae859b1a523ecc0f8823b2027187c69650118a3613523b1c7cb0ec5403e32a8294a01b08dc0f6500b837e0552804c5a702b10d5e1ab8546a00f17dc0f950058b4a0572801c0a705291eb636b87ad0ad140066968fff8be607c27fec6371a553fee148856f02b93fe628c855a9fef0504011822102c91c263f187089feb16cc2e94ff385aa0cd268fccd11a220ae46604cf18216043414a4ce7894a17147cc4cbf804216bc0b24cbb940a172455a4cb983b6074c2cd85d2844f32ec1138cbf044a33c2113c231044e32e265dcce7197608a468f475b8fa21f4c3ad46df83f20d0c53145dd8bba25c42e389de8dbb1f543eb86dd0dbe1dbc382843b09c203c27f8c7d51fdf1f0c3b74fed99be33e41068cea9fd7153c28f84b10ab53fa64d38fe78b8a26c2039c0731fc517762e485c512f5176e2ee856b0bb53f960c7818319a53f8e08481249f9b15447e64fe1827e04f40a08da6888f111c21f85009fb717d40f8469d9fb6184a34dc36708af1a7434d857e88a3115c27584509fbf0fdc26785a308153f762d3815c9fb717c42f7854688c311842a385ef092503fe29180fe9fb3042c0084fd78a4604027eac7a11fa71f7c3c24fd188b611b23c0c6df0f013f3e5d083b516093f3620c84909f971a64355461b8be607d230cc61b0ae618621b0c70d0f521faa081c1ed03e204342fa85f70a8d03e608184ef01f10d7e1b0854506bd3f2612c817e9f8f165c2e94fc58ae615ac2ff4fc38222049a7e0c289059d3efe1f984a9094e10027dec8730afd3eee28b830f0d0d3ee631486231ed927567dc89d517a604c44a34fb99f7227bc097896296eb042409342fd85fa3eec5ba830116810bf64a3892d05fa247a7ddc311060e2c9a7dcc135026623327dbccc101d634127dacd2d1a56189467c4fb38ada05727d8c141044e0d040f14faf814e0a4a7d6c13d029d) (ReplayFast.packedGroup 6 0xd6a129c14d04a6052c2c68d2f0b5634aa333c2ad1a210dd68358d2e86e7029c147435b80c608840f2422d802e34141ea8ffd19a20ab41b84169844616c483240b9806e05ea054cffd19a208d411b8cdf1a360614383401782d230241b982d501720b6405480171f860f9c698832b078a344416b8cdf1a360b1c19e9001045a33ac1ad90850e561f743a883a3023a1abc65e82471a590d6e472897d0262157c536422d86e60b5c66f82d51a3640040b48c0901720b6405480171f860f9c698835b023a32f483385f304590d6e4be823b045b1abc69641698152005c1f38d1101723ff4668820903fa34ac67585ed06ba17fc2ce86a6802f34441b982d719be0b5468d80b9051a0b6c16c82c701523ff4668813d0cce330468f801720a233ac116835b0412400469585ed03e208ec11c8d2d197a16c42ff80230b2a05a4694872103121f6c38a815086b73ff468f8d11067a0dd41ad422d9ffa33446038c090b221624116435b9ffa334466080171a3e04f46038c0906b541467fe8cd11982005c68f8d11027a301c60481fd03c61f6c38a835b82a60d6c2c8822d9a5208b46974667a0a234447fe8cd10cce348c8438ceb03fa302460380a9017241443338d23210e33ac1b982d719be0b5468d90011a220b1c19e8ffd19a204f40f187db0e2a42241ad8d29039a41ca844cffd19a204f400181e10e561f743a89044a10f167c841c5ed0bfd199e8288d1106e60b5c66f82d51a3602e414682c71ffa334409e83fd0b26006c3338ceb03fa420c38a87db03c71c8439481e2a10734447fe8cd1027a054c0a7835b057606046948d2f0b2a420a842cffd19a207f409e8fb103c234b403182471979199e1b982d719be0b5468d900120a2344405c82c7067a02a47fe8cd1027a17b482281f10ea6022c11d87cb197a34b43928666a0a3414469550838cde17542ed84cd0b6e113a828c37301720b5416c80a920a23442840c10d0d320d92828cffd19a2082468d8c0901163f0c65e83cb023a2612822c08b197a0f2c33ec11d074508b62cb822c86e73ff4668867d1a560dcc1048d1086e719f4822907d1ffa33441b98017198240a47d74373a08a0dcc8288d1086e73ff4668904520fa34bc2c880b9067a04f40a987190f961d348408ceb06aa344468d83cb06e5420638a87db0e5219f46958ffd19a202e419e80a9027a079e2f081e720ff018c0458cbca0f3405c38a467d817241e4086867ca0fb19541495079a08a41de32c8292a0e31e743b25067847207c2828cffd19a20aec8288292a0ab40d438a504f87c206cc11e82849a0315bc37dc5790bfd0d6e7fe8cd10b1204f41ad467d980e30242a381150bd6102e7d7856f0bfd0d6e0a9814f1a020d6a1bac7190f961d341ba435b8312337a116c1cd20e102e639680a91ffa334405c83c51a2208b469481cd06b60b6416d867d1a5e0aec205467d8caa403c67886fa88173ff4668813d180e30242c883770e9a1f2c38c81530036176c2238d2286b734447fe8cd105220a3c3288655013a02ac0538d2f1982347c2c88017081602f2116c0a901720f9c698872d1ffa08b4148828f0caa029c6978cc11a3e19f41ad422d9ffa33442c480a9017234441f08d1b0e5a0b1c16b8cdf0b5e062482787150fb608b2827cffd19a204f40a69055029d08b67fe8cd1027a1c84394816303c6082c11640b98e5a3ff4668813d01720b1c16a82d71a36337c827905520ce34a42c485af0312053c38a87db0e42058c105821f045b08b467590758c3634b2833c0b905b60b640548c07181207348338d2f0caa403c2cb80a720e319bc19d851d20e2134a833d04f1ffa334415d8d10a0ab3ff466880171982029c8078d11057634ba827c0b905ae337c16a8d1b05b60b64163872d01523ff4668813d180e30248228295201e15bc2be8d2f0b22413c0a9814d003606246918d29088e101a827c5791ffa334409e87150fb61c848278d290b5e06240b1820b043e419a827c5750ade07342ea504581561bee053811481731cb47fe8cd1027a0a441478655013a029c6978cc10b22005c15f81530e361ee437d80b901c60cd2396cffd19a21cb467581fd1a211cb66888ffd19a2082439647c783fa0824675872d8dfa34aa333c5b1004605a20f1c21f0682078c0f08567000a05a2205cc071812133c2058cea899f07cc80386e08817130c6918ffd19a204f42c8801702a61c643e5874d081616642cf8d291a560dd41bb861f06820f146968d1b048a0eea205c4c31a461304007840a8913106c008435b8ca23ff4668813d0b22005c0a9871b0f721f1c33340a999f23ff466880a90306337c0c082d7033634a42dc817d006a00dc0058c0718120a4c2b786570a020cdc29185d8815333e405482d7099e0cf41ad820b209e33ac82284891ffa33442ba85bb0b7234b469485890e59411619e8031208a32f2827ccf90152133c1ad824d1a5a3ed43158d290b2a06ec823435b85ae0d6c82a817702fe06ec2dd904e8e5b3ff4668813d03ee084c2f181e30e5a1f2c38c814f002e3ebc660505585ae002c149435b867a0b5c604857502fe00d40188cbd208a33ac1aa835b1a02346c096821b023a264a822cffd19a204f410881f700c6078439687cb0e324112267c0a905ae133c82a857520ee05fa82ac2d7052141262b9857902fe3f260058296899f)) (q (ReplayFast.packedGroup 6 0xf2236dc553075a0374093467d809a3f62039c0db00e5199e3af87448b7f1e7c2b3c7e30fc1159633a83870d6511a60618114888f19d41cf86b2879b07ac2bf43c9817e0042161c28905850dd621e83718f0a0d6e3ef876a86971f4c3c34349876603747e143238f521c32175c7a70f521f5a174c7e30eb10b962a78ff8829f006c0a742cb8a36134a126c24d1ffd08e6022822d8e421f6c37142158b7e16f428041e78be618520b4c5bf20d902e619982e50a0216fc05c40ab8af202ac14a4163805605ea054c7a90e0901962ca85d4802f16542ff40078b2e1752001cffd19a204f400b8d05015233e40cb81e72072019411c87150fb61c840018cdf000e058c68d816919d6093c3e48cbc82d3058c68d80070006337c0f3903900ca08e438a87db002e34147fe8cd1015233e40cb816906b6417a0b1c0070416000c66f81e72072019411c87150fb61ca439080171a0a3ff466880a919f2065c09e82cb0e0e058c0b08ceb0ace418a003c0171a0a3ff466880a919f2065c00181d3045a3fb40f39039140d000e0f3903900ca08e438a87db0e5202a400b8ffd19a204f40018d1b05ce0854824800703ea32f46758d1f1a5a16ec0bc905303b908560018d1b03ce40e403282390e2a1f6c3948ffd19a204f4124825704aa34c467540078062094c0ee81768007005c6828ffd19a202a467c819703ce000c1638215079a019481c800680cb02a41e48cf8800702a40f3800300ca33ac12686fd1f690196001820b002e34140548cf9079a079c81c8ffd19a2065c0fb800784721c5c3ee873504f5000e0548cf903ce40e47fe8cd1045a33ac0fb82390e2a1f6c39480031a5a3ec46884003802e34147fe8cd1015233e40cb822d19d6083c1e681f703ce40e411c87170fba1d1c191871d0f3a1d9438a87db0e5204f46038c05181218042dd83551a56163431b85e1206218ec69481e506920d2c001800700ca018c65e825305d20bac33886150d6215b43f285d30fbe109422387991a4614d4234840086ab16ec815422d83ce02a430d81f50bda3ed20f3c0171a0a3ff466880a919f20cf40f38d1b079a3444156820320f608b2129c5b9211508e600b8d051ffa33440548cf9032e08e2116c0171a0a3ff466880a919f2065c156825283cf0cf41aa80171a0a3ff46688d11055a02a467c8ceb03ee0f4c0cb907b04a5078e11b81e18bda07ba054c0a90e5a344400b822d015240e412987190f961d3468283d506ed02a611680a9002e34147fe8cd1027a0cf41aa8ceb1a220ab40fe82530e2a1f6c39481e103ce34aa0f0c0a906aa33ac7fe8cd11a2207f419e80171a0a0ab411682530e2a1f6c394813d03c641fc0f0422d8152005c6828ffd19a206140cf8cdf20a234a20f1c0a906aa33ac0458cbd0452078c2f38d2c83c7082c11482211a5a159466f40a99ffa33440f180a90416344410481fd1a5633ac0ecc5ed03e102a60ec81e3067a346c00b8d051ffa3344688820903fa34ac67585ed03e208d40548cdf0e4a0b2c3e587532089078e00b8d051ffa334433381d9045a078c1e2833d1a36005c6828ffd19a230240868d1106e21d343e58719047206140cf8cdf1a520ba42d58cbd025a04744bf422d83c607641ba8181045919468258718845b0f1419e822d04721c643e58a171a2108b600b8d051ffa08b4668437586ea005c6828ffd19a208b44f94375802e34147fe8cd1030a067c66f8d290b7205f400582930ade175211cc2531a2108b615982b506ea33020f1cffd19a2346c00b8d05079e199c53a41d99a3608e4688903903021f1c12987190f961d3400b8d05078e3ff40f181d9045a34ac32886db19d508b681c81810f8e094c38c87cb0e9a19f46758341045919f600b8ffd03c6076469490210be6404a328c5ed2041078e0c081b719be344480080171a0a0b2c81c8ffd19a204f43e382530e2a1f6c39081e302c633ac2d8870720e908e68398d1b002e34147fe8cd1027a08e40c2819f20f2337c6948ceb0b5632f411280631a220f1c3e3834111d60784185872b0fba1d4433e460d8cae0bac7e4817c8473346c11c8ceb1a221f1c1a089f68473005c6829065200e41cc81c80171ffa334439187dd0f56234c7db80a7206e0a5469785790ca216440f788231ffa334409e8c09046a08e411d8cdf1a5a123c2d88a1f0c1a15a2839d0391a3634443e39073210e33ac8449079802e34147fe907919a1421e3e380171a0a0f1c7fe8cd1027a0d044fb8185033e337c69485ab197a089403181e10e561f743a89087058e19f2843c9f715060c3454f5073a10e34443e380171a0a346c1e380e32072060413e82530e2a1c5c3ed87dd0e421ca43a3832120e60b1c1658ceb19be0d047d88a631a5a08942dd8cbd211700c40bf50879a221f1c00b8d051a360f1c81c8a93068233ac84381812113094c38a87db0e4241ca843c0171a0a0f1c3e38a93068233ac7fe8cd113f241e60c2907919bd1f1e7fe87c719a142162ca85b9036e175283cc23503d941ce00b8d0520cb02a40f65039802e40e4682505185ce16e40db823d02f105a62f18168a017165c8054d319a5a32f468fc5e30452018c0f245ab847e16e40db903e8acb16ec30a42539ffa334409e825286b7008c110813d0aca05942b18567029a41e41ad4565827a1c8439187db0fba1c54395814d0aca) (ReplayFast.packedGroup 6 0x101e1fb8406891b154424645618a9e1582211c3f90845123e2a8848e8917154424544918aa21242249c551092533467fe8cd08257154c09541258aa60492093c553024d424e00883c9019e03ea2aec54f0a3e1572096c553025942461bc8b758aa62dd2847c55300e6022400880d71fc5423620c84ad08a9422e030800b0189422603c8111076a04a62a98128a10f34a4343507f816a29d24f9c4b90cda27ca83dc66314e941e62a9810900e641d608a907381820042836c4ff01f91efe15b82bf1bd91db63df876c8eef1ea43bb435b881e3f4421c835b0ee50dc61b88436a0cb1c8434445b788a2113c2cb85b70ba9418e27e84548eb71d6c1ef505f8952193282ec6710d260e0413c86b320a30ba41ef504b8d2e1a542bf50498a8a1aaa822c7d30ed940e6068805b01f540c624b8abaa04334c434547e18fc61f8435950138d260e4c33a86b28e8b154c20c84ad0e89404618689fd8ce61a2a263c4b7098d13462a989fc8807134420185fea003153c2ae4ff987fe3e4a7f6c40f08753f0e32787d10f7f1f4c3df4d2f87fe10da36cc4a715450026004879d0db1335e0d48cd69a0b03545424a0581f2280e07d80d50665280627e80fa93ef1a2c30389f70fa927fe2a789fd8a4215723bcc7e30ef127ee33886090c9a1adc4fcc5670f7527de32687c18f861f024f9c40309a125962a98fc2919f1fa4398c7c30e61207e390868685e7196c35342f185e213fc17947c98186035428e80fc8f0b171432643498aa60d2233ec05b1fad0d2e3e489650696233c0988a030cfa14645008d051fd627ec09789f9140a207c36885db13fa17141ff84051f2519f63e489650696233c0988a030a9e04bc3c2434b8cfa280c2a7852106961e1667c89f8869719f4501854f0a42157435d855b069603545028feb13f627f428985c50f0a025407d4785940a02bc06189f314020c4c33184b70a9a1a3426487219fa61f3a33ec9f70a3a28042a4852313f61f244b2813313f227fc1a5832b103e30243d087df0f0a1c8433e81148ebf013400847218a9228143af872093ef1f244b2813313f20d2c19580d5103e03f460381008f930d2c502855302121b6c06e812713f21f241bc89f70ce21b0434986b30fc21f8c3e68d2f14063fb44678517063a1a2c7f585c513f53fb62a9834b01ba04240938379140a19c436d89f90d821f244fb86930d661f843f187cd08d2280428489f31f930c4c7e0c6630d0d3c1e2a98109024a01cc04783c901f534be2a9834b01ba042409386db13f2049440f8135119e01cc1e48089002203e425f82d50159301625c901093eb0b3c4f8c34f0e7e1d2e3ef874a8e7b1f8c39e478787fe3c1a382c1090aa603442908b751fc615741f1870502291d062f385fe896b1a1c82e873c8697341425a89f5140a1e1c3688a0313e225940668131073e233c1a5810d13ee1a4c22387e70fa61d0468d89f28cfb19f407c434b940a143c682811508d228044fe89f30a92129c331834b0aad27c650284b50f0e1b44501850f13ea207c2a981091f820454467830f00e600444fe80a701ae129c4f9833710463f8c4fb808d05123bea3c3c787140627d4502854f096a33e429088cf061e147c4fd855f1a0a19cc6974787896a341450289f50ce6143c602896502620e7c4678fc9050227c430486b70fc21f8c3e68787060627ca3c3cd05140a27d433986870cb61e1a7e4c9f5073e0334502850f096a341433983f105f627cc3c3865b0d0e1f343e787e30fbe1cf43f087851a36111c4fb8527021a1c8408a4c05940a143c25a881f0aa63f04039801101ae0cdc6024fc1896a04242a98d05140a27d433980d108d22dd44118a0113e60de44fb83030cc63ede3498fb58d0e34c63598d298ace1f323c6c7e30f1a1392691c59d0bfd27fe3648a048ebf198c4f9475d8ebe1d723b7c0af022912d669189f5140a27e418486731a522594066812f0266233c50185210a9e156c7f58495095e27ec4ff85130b8a103c34587cd0faa1f8c3e1878d0ede139421b84b7096a0ff450080c309a534a669189f5140a27e41848d291a62280a7d8c7e90eff1f0c3bf4d318aa628144fa86731fd627ec2898d2f05ca156c50084ef0a4212dc7f188cf00f6032c4ff840f09ca1e343f187cd08ad34be5028513092a12bc4ff89fd0b8a103c22d868b0f9a1f8c3bc8d2d8c0e11ea694c5531a4628144fc881f0a1e04d446780d100e63f8c033807b13fe34a428e8523140227ec2a4849d081e155c3cf87e30ef211f422d89fc9a530f2419980fc9a47281436589f89a3719cc1818fc09a0b1af45024cf98da2157266fc51308af171434543cd88ae0f32660c3a10e1932f61d283e886971e8c1a587208db7042436d4c098a1a12a42ab43cd87620d8c1b2828d0799301e02683c8980b3f8c04583f09047154c4114a178aa60eb450b80270255285e36d810f0021208e1d48fc28f930ecc7e147c7811e04023c3c7870f4f1514353478793ea27cc3a6811513ee0dcc1448f131e4205543b2c2bb1bd51d4e16787518fa61d02381c7d30e050d861b084468e9b1a6435342e985d21f823a3c2291d991d1603d848c89ab12e426a472d89721342395c7a90f4d1ca62f380168e4b106c28045d78b2a175a390c0af0186280425b850509911c661448f128e1b182435a470786020b3a382c101004e))) (q (q (ReplayFast.packedGroup 6 0x1e7a875c5b902fd43a6283846aa1cf182435b50e58b2a1ab2871c70b0901438634983970d652aae14e834e884f109c3444aa789d6122a552c65b0e992a8e1ff8f588e1b0e5c3864aa18ce21a1a41fc5c7069517462e785d10afd1d8e0b681d287d709f41f5471f8ec6100207fc7670e3d000e07f883f0d7627fc0014a938b3e101a4c2c67306061a2241fc003107e030c4c24a858b8a144c338845b081e181c23d877d0efe435c3f4852d0d6129d60338124930b000c07f883f0a42134c26a85a31fd6101a211c4230a0120fe55380ff1556000c29086710a122a8c2a6883f015e29d433184c91fa61f3c341868721b6171417d830306962a84542805f155120fe07f8aab0006148433885090ab62a8c41f8fe5152629d43318aa51e0e2612552c6930a9a12dc07f810707321acc3f28fd30f22131422d83ff154a12ac55050a1898a428423947778eee1faa86fc4c50e421a0a854c77d0fce42a286bc799208a1e3c345843b018e0bec86b50dd8dee1f5a36cc3030d0d13ee27d845481ff000c36c80c301fd435e01d81009a0b10642454aa981aa040207fc0030db2147455484d309aa2aac1fe865b0a1e1b2407f8aa10952171486b87a31812152c55140ff95521b6455586c90a1e000c28e84d50cb629d455184a70a96155c3d1879921b60d2c02f8d050d0e19cc542832d01aa03fa682c00305f60c0c68280fea1b7171c18a868ca1b314bc23850d78f32411437c50d580b603e2869c40f0f8543462a4850509460ffc84c50c180ee004203fc07f002141ee2e590108f973f6408a46d98db22a845548aa709522aac36490c115522a9c36c8aa115561f2c2a486c918121e8c82287990b8a12a4282800301f200ec21d84df20f61a0a3e5c5490d9230243d187990a0a0bec83d87caa19f016407c50cd80e60f222d3c5a72085432e0688fe2a19313fc08050c78efe1e92862c0d102011b6655486d9154d430e06990928db3000c29185490a0a016c36c8aab0d92155c3cf873d218203ec7f28ffd018e03545498985150a0e4468d8a74a183141405789fb14e93c1e0688f06a17f1dfc3f486b686eb0ffc2a68375098d42f640f84c8a177032c18080f08cb319647d750b9819619d437b87eb0d6142de23d8fb10d6102060408fe2a16b1f947e984c8a16700ec22950b1821a1a64857470b8efe1c2a392c02f0e4942be35486a70a8e16742f585fea15b17042e885cf0d06412c17950ab8a2202d44fd50a988f6429e29786b0a14b13947f7843aa137111c6948fbaa0ff19a43f649fd861e27f2476c4190919000e00188ed15463fac2528aa081b3037c06c4fd59faa1312476caa90db2000e4768003213612c42578aa315422a9428a840f08b62aac2e2907f06e22a9c28c90010d7619c4303847b0efa1e64822868b01de10ea851cfb108f511ae1ff84c708d642863ba878893f7152433189faa13f057c0eb509d89023ec435a5099a132131a84dc8ed155204c44c28003107e32fa84ccfd3212f1e842ab4cbf80e632fa1b8c54d07fe0dc426345358a6a1faa84ac47b0c8e1e063c087c4a0ff02bc83f8aa70a32134c26a866d080d32fe0468fe3142f035c00840ad89de3f8a001c8ed000602b455547e38f1e1f9c35c45698b46101a056c31714e9000e476800305ca2a9c2858aab015a15a47f5855f15421aec2e286710dba1a2a2b4c00311da0b9484a40e58e421312056c00311da0b94553850b155612dc3f180e51fd6157c55086bb0b8a19c434587cd0f9e1e347e98429098e1534551400391da20fc5548aab000602b44c2810900e615a42888549142d000e65f88ed155220fc05781310006261284ad07f154d32fe554883f197e2a9c056907913093f960868114997f2aa42a48aab11da14443f18a1794ea198c2648fd30f421b242ab49fb8aae3f5426447e381d223b2056c13111d9000e0848073211e004400180d7015915a683a8aa688af1b2422b4009801215a23efc6930d651f7603e84908fb7166420346f98fa21a0a36ac6d50df11f4e2f981f28fa3137c21b47cb8b8a1b2434647c388b611ea3dfc77908f51ee6304839d0d6d1ede0b582f08f6b1664204402d805a140206cc0d90021100e25c84028f5f1af44fd47ab81ba285a36ec5150db911862a884608f530af43df414f8b26053a3cec18d1fc91e6e0ca8cbe82c304fc0b04165827e05920f2c14103c907a60a081e888030fcc20044cb896e132a0a6c13d0299054e09e8152899312dc26444c5896e13120a8c13d02a1052e09e814a8a6b1ea429a46f78f521bda373c7cb0dcd1e5e3ee87968ec31f743b047178fba1c5a3bac7c30ee91e3e3e9878e8f331f4c3e845e58fbe17923c8c7df0f2102863ef80a08ee71f7c3b9473b8fbe1cea3cac7e30f291d5e3ab87b48ecf1d5c3b347138f3a1c4a37ac79d0de91bae3ce86ea8e931ee43a446d58fb61b52377c7db0ddd17963db85e48ad31ebc2b447978f5615a229ac79b0a691e563cb85348f231e6429a44e58f2213923c9c79509c91e3e3c784e48def1e4c27240a18dee02820b3c13f02cd40e608480d1024d3eee3398fba9ffb148c81c42cb89720b2a67cc54f19f118362de860c9a3f050468f40738aa601ca7f1c5531fc510261fb8408815b12fc056455f8a9e157a2adc54f0ab5135e25c84d689a712e4269446387f6118a202c3f70809) (ReplayFast.packedGroup 6 0xec0af914303ad44de5a28b9d13b2198c89f51278d7a12dc2e2868b0dba1f343e785670f1a3f4c35984290a4e131a5b2c6bd224e1f342b386b30d6e1a4c3038b64a24f1a1c34586630b8a2c7a380c78d0f9a1a220dcc2c31e420ebc1f18379065e4414057832905f606e438091270ce2451489b90faa2a304c44945137a28a1b2489b914d1192404c06687e70ea2346a8a6c0cb2293346c3a887e7202544de8a29137126d4516287913d8cc6446a89bc6c90a1e44dc3f386b30d1e1a9c098865b2236271289bc50f0f321a1c331913182622712893d139215a2ebc5d9893b0c0e1284361850b0a9219d42dfc6b70b7e155a856d11d051219d434990ad059d447606680cb119942b63a887e70d861aca380c2fb0e022e345da896317ee0a24349867501963ed630382cf21ee1ae2380c0af05f619c4380865b1e163ed429386bd0d0e42f43e68bb10e7a44427dacf0b0d7a19c47da4f0b8a12145c4af47878a9a1322220c44b08821402380c37322861af43b241b985863c841d783e107c60de41979105015e0ca417d87870cb61ab4353868f0d2e450c062800f03721c045ab8b5f135e2d6c592891d0c0e1af433880cd088e12dc28490b90fce103c3cc8751169242b4698d09f05a51c061978f2105860f8c19480af220a0de41d782fb0f0e196c35686a70d1e1a5c8a181b907c21b0c89285050a92448489786730bfe43940eb8255013612543f041b9a20a1bf41f081b901123f14241c61304c10b0e79083af07c60de41978329220a0dcc05782fb2286120c01d870105861ab4353868f0a823c2c83f912f05f60ca419780af220a0de41d7837307c60f84785803b20fe448437e81b9012a01f402e8d3104c210343009125096e141436186730d6642e43f389150f32115a83fcb5f135e2d6c592891d0d7a19c406685090d6641fc0784f0b8eca1b0c02e84051e1644f2698d14509190b0e19783e309061c0479083af220a02bc19482fb0cb60b0c3c3d131224e1a4c5994701812a157a161c65b0906074401d832f018a042c25f85511e420ebc1f18379065244141b980af05f6025403e805d1fbe42bc2af868f0a821a8c247848d0c0210348a4911d0f0e44e489b82c30e021f9469842c38e763f4c1618bb32297152426442c386da0b0a698d0bb12761b0c8094787a2921e1c698511da292452c8a686712236253c88e85c5229d45368a4914d0b8a453c88e86c9095242aa8a7c4a506e9453625b9149229a34c435e90b8a29b1b2488b90ab0ce6129c5bb514b8ce2452c8a68be30262276a8a6c5c50d121b7425284a917dd452e4aa88f5129a339e2fe8ce6a29345248a3850f0a2e144c4a751498a0a142c283894ea28f25842888bf8a28b096c245448387c6450c790807d0905450e80a86a90d5a1a548a0c5a50cdd120e1f08483013544ee2a687218e42132288ecd311752279488e895689070cbc062810b097e003c2a88f2107c20f8c2418611090a095c2a381d721ca412a241c32f018a120c2498541227544fe349909aa277042c2a884bf07c642ba88ec693223944563b98470a203149c85e4d31971a2da435e91148907125419780c5021612fc00785511e420ebc1f18379065244141b980af09d6103420e8419090640042a3868f2096439469886a30b3e44ec88087650d8644f635e8b8ca2034484880513b9e16440436191250a0a19d42a487e0a2032d245ad8b5f123a2d4428a91009e171d9436186bd0f0f2ed45fc8ac917ce2fcc144836d0f0d34c61f083e306f20bec356865b226234c4785913b0a1e1b243398fb4a277143c36489fb21f53c2e7859139937604c44964f0ba26e3c2c5d985490a0a19d436187e09e170a241b68f0aa26f264489ac13111f13c2e7898eb30c823c2a698cd31176a2e3489a8ac89a631af4698513586da0a246f08eb3040a3c32698c6711a622da45bd8a8f0b8a0db47b84d319a6244ce3438fbb0a12257a898d127135e2d7c592911d1239449e361912f0a1e449a897c91f225304c44d850e58b2e439288ec6bd2135446e35f91169e430f841f1832f06524414062800b001e446c34a8697078644a480a8fc5223919460fe8650828305040fb814e9c6307f41018e6c8ca3053432883768ecb38c479087651e253c8615282a91c1538c67188f211ef544b63319116a257152425387e18fc2155a88ec57f0ad6165488e51298d5a19bc2b585a50b2e44760bf908f03ad446e19780c50652441405184bf07c61aa4085911d0d4e167433785792235449e8908673222e449648d9123826226b2890c90f223f04c44d0511d8aa60f0a88dc54708c60f0c03d8124a23319c434387cd0ace445c8098928a22f152485e51158ce21a1c3e6873d0ace444485e91138a4e1aca888c95f1712032c68d510f894e27ea886c547221712bc2315105865e043406280a7220a0f8c1d38c6ea2131424883c6630a9a42f2882c32f018a029c08691038d320d8a880c5c506e143fe1ff84c6a1fb25845fc813113d943ee4948131136d325e3438c7185d6155a32bc6571f5d31be34c8367186307643544c1d983a325c61182a918dd30766188c7105763072618c2a5054230c2790c2a11e4143e609380d7018943de33387eca1eb0e4c68d50f38a8a0452878cd2920251d4e809867507261d4c3f350efa10e404a876c05f065a03547eb47e18fc2)) (q (ReplayFast.packedGroup 6 0x24867f28b35134523067f28b350726268a3f1c9a9093226aa39fcb35223d050616985c1213d028646081410e7e0bec050832f0df610ac3f148c182821cfc2a480a10cc60cbc37d842b007a0ca417d90dd13921aec33886870fae1cac2ab8933130a248459a8399118124ce253893293931c0486e83e107c60de40a0873f0142198c19786fb085600f419482fb0fc619c449086c90d0e26143e687090e7a159c35b86b30c0214cc3478b350d520f0c46186fd019a047c169806702be09824c2c6710cc643ba490c67112421afc7db492d8af219ba458c36d1e111f8e33180b50e8719c488d473f8142050401e832f06523f9459a90fb0d7e1f8a333c0cd0997404c87b90f4858b222400840a181420cbc01e86fb166a43f2087c10f01ae049a050c03d1fca050437d803d065e0ca40508329007a0454085828f0a8a0cbc496893b166a23341c88289050623e41b68eb31e0a0f8c35491430dfa37840fb8e6e81430b1459a80a0858b2cd408a8b6b016a0b146c2813105122722162c13113920db44c841418df600f4197832902822e344b18bf9016a3f945da8289022a042c1478ac906da36120a0c6fb0652050445a832f12be00f47f28bb111620454085828f00222b14027836d1b0a03a467f4141807a3f9433190e3016a43e419486fb065e10ac698803d022a1514085828f058a1aa437e8141151e0db48a18d6d1af607dc1418d80828302d414481411af10b1617d86bb0ccd050617d8673016a198c0658289084e36140c083411a3635bc39f87430e7a35fc39d8fd301521f341628787099642ec4c285890026050407fc0ff080134c619786fb08560ca417d89c716d203243398283084e2e845d4805d0a9a1e1c5d990bd0f06170435d873d07de450c1bc8d30a1f300f459a50e3865e1bec33190dd12720ca44958673007a0bec59a88cb0f261cf43e686bd2265437601e8fe4a15b116c23f50a581b6285a850c4a508b634b62078d2ca13701e409449f185120e444f887929b0f12bc2af4d6f837e0f846b78d990542361a83fc5090a262532832c67322913ed61d7807902553c8686e868a9e17103c8524bb38a1241942644baf881e2eb25c5c10b170f118c2a34b6b82160a3a5b3c6d10abd2d96871811e966b042408a46fb807a1b4437d4b318a9a0ffc85046fb822a151435386a90b3a1bec33749eb8262243a4dbc663084d22c65d88289171122be27790008ea71aa435686950cdd0c8e0fb820504063a22161c1fd03fe3b2a070c0a301c100f6197803d06460b0c368870185060fba37fc6ff07420e5c4d946ff932a0e6456e4665873a0e4c1cf89968cbf1af43048f8a88d717143d74323821243e2161c283007a0cbc882832905f60fbc35d82c3064644bc89c846b127604c44e4446b872642b2191cb5f171a2ed4144911d0ea50b0e197803d07de1aec88280af06520bec1618f0b0ce2197c33386650dfe11ac56c89af071e03340838693202641fc3f387eb00761e64191868b023e171403380691692026c2568b5688d7198c58a838f202643dc38042c386524414057832f05f6143c45888af136e0b0c88c850f0ce204c423542c38ce20b0a4dbc50f0ce6445c3f148b1a24a448445889110262268a458c6710a92143c349901307261f843f287e7092a3f4c3cc84c70d160ff42e0842d136e22c47f449b782622454458c05d08a122be28782fb0cc619c43f1915108d51f8e3f19131126d1f8e80983930fce45343a888c90f27033487a4665815e199c37f80af0cbe19c478586930cca1f9c3f587990ea20c8c34585c107261c044d7907f019a041c01d82d3023e057c033825d03ae1e2e7d981f28e03198c88846ff9712198c59246678cbe19c478586870f9a159c34986658d66404c1cc846a8cbf19c47858b6912722ec459989c70cc6440484d442b8a1e3c2a213c4b7084e1e0c3c58fd30f1a19a43e780f108561a22235c9a1137244f44db42c396362da489e8b66837301f404d40a1a2722e3201ecf21075e0f841f18379065e0ca488280af05f60b0c0dc8cf90abe140c28f86ff007a137c33a8495170e2df45b58b8b0d26181c05086b517060d4e2a6845b06e218cc23540a1892a1fa43bf847b08b62e0a01ec701007a2e1c5be8b6b13762e2c20786930c0e032425b87e2807b44741a9803d16ba2fd40508bb286a72d2c5d18be101430a243498fb4807b12dc01e8b3516b21a4c303840f0fc500f625b866713d62ebc45888af020e0a2434982cf0e7e1d0c3a891370e96028405483230dee1f9c332865f06a642ec08f841108261ae42f18063007a0022333c495081e1e4c27286670efe0b3c14486070f862eaa380c961123e24b449d895d12a212dc88e8289081e451416746ff8ce21bfc3808b6516622454498866322931af487751458cce1e4a598c6bd0b8a1a2c3e6856720261adc30389348e03246c49488c9129a033438046ff8ce21bfc5988b8516f2181c35e85c50d6e449e694868a9663032c5988b47173e1af48a44b31a24e2cc435e85c521e21a2a893c0cb0e031af42e2868b0f9a1cf42b38d1b0d6e181c5d646ff8ce2449c5b24427896e132c38080f10dfe19a43c687d9084d1c0621484330e0144de25b873f0e863f4c05484cb01e210a437b51278196157c24a80af0d7a449c89b86070d6e1f9c3cc87030ea227f407882d30b82) (ReplayFast.packedGroup 6 0x1fac3bf872b08f613642ab511b8c0e428433a90bea233030c28e84d309aa168c203805b222b430c07d51138a1a12a43f044498b32112420351118b8e17145255105a20a0bfc18088e2a20b247c1858a24a20344044b18301171944061818317125543f63388e44847708ec0f850f98186134a683cd071be636c40c88cd29a0f341c0c2819d19c1341e68381871c8543d63e087a4a1c710942e94cd98b3e168c3564cc38b8a286a2dac5b50336063c0d38cc28b6b16d40d0818919b116d62da8cc6a11b42347438e0303ee3b22846d08d03f2080c6e0508d9baa07f47324cbb8696171c65d4fe78116025c24649eb8a1e27aa7e8cea903fa38a275bc189031e373272cc8b90b8a227a6e7ce5f1b9e07f47614dc59b8a396470782071bf9396610182051ea137166e78ed704123b0a6dacdb50952129c44d4db5913e127c4564d1b951e0a2454e4c71a1ca1752552c03d066d23f605083368fc70e441c789928fbf371471681fb1bb51746638868a8b6b06546d4453183820552294ceb71bd6081478f440b881614a475a81f71bc914a60fd81ff1b91102e7398e59040a36d21b0c361061e0c0c47d436191fa0c5c565410f8a324002070c5b50cf5028629483e30d76438c205832f01c2247c2878361117e0ca448787f5021e244480987eb0e560282087c10f1a36208a294c32f01c2247c871840b0652243c17d86c90a1e2a94050c0a10a96245a050c0a10aad038607090e30d86102a070c361007a0ca407083f70a620d842e889b121c6102c28880e1007a1f7c3d1879913fa17043d0877307fa26a42a58fe7134e14a402e908d13561f8c7e84fe7a1c6102c2e88361136214443ef87a30f323f9c4fe47df86c2438c87e840a8ba303841fb90790079048e33887de81c300f487a872d0cb6134c05790e3081614441b084b9065e0ca417d82830ba243e409189a101c23eec027802f0fae026c3958495135243be2a58556824713e4063865b0a22042433886870f9a1f5c2b3872b015203c401d90ef06f2048c04d84952226155a877c3ef13920fec34f85468ba30ca401e836121de032c87a872d0cb6134c05790e30816144417d90f90ce63eec3eb872b015203c401d85d121fb26a487dc54b094e155a2e8c0731fc617440468d7f07f2113c43450f586c200f487a90f990e641e44d850f5865200f41b090ef0ce600f428d84ef21c6102c28883610a52174487a87a30f323fa44fe50f59352152c25185568ba32dd403988231fc63ed41bc807b1afe213442e886b10da1a4c25185d0a1df216c298d079134114a628d89a710d241e21b0d0e3081604c41978917007a14a41b090e3081643bc287832f05f6152c29887f50d7e35fc0278aa50aae125424c891900ee0a0c04d4aa58ce61e7c3d185670f32404c3438aa5122127ae36484a7192d14c68718131081514a6871840b065e0ca44f54143827e050c168436187ce1aec871840b21de143c01e832f065204c43fa890f0ce603346bf804f073e43d403385310a52149c1b0811ea1eb026c24a88e7122e17f42a587e10aae14bc88a87a08a63019c03a807711f62464250860b0aae1e7c38487790a62047a877d0e308160cbc098891ea1c700f486ec51919f142ee0f58462a14714bc23d509f8f32337a3bbc45b0c0e11c43bb86b09c8b1a1c69486b09aef17ac2314d6f8a361152642c5730ba531be1ce85d18c1e103c22d90a30d71102e197891d06522c940658b5f0ce6145c438803d05f6321414185d11ade0fbc4d786bb1afe2d440278c6f073e102c59990130fce1e643a889fd05a617042e2815f1692075c28d89f302b9102e0868fe50d321aac1b183650bda102a637cb2514fe1a94336815d073e17f470782031dad1746197803d16be0ca45928283123a145c43882fb07c631bc56c83a7166635fc027807502da174432d90648ba31ab435390150dfa1a5434b81d704c243942d985d10ba531be1f1803d065221c41058d77166635fc086800b0e9a41f46374d77867a082c01e832910e235fc03983c29a1b338c0748d76990b34346424d798efe1392686cb511af200f41f083e316be12e46864d798bfa29fa686ca7f1a1a405435e8ed1193a382c85881f70dfa3a3a686c6bd1eed32161948b25065e2474438803d097235bc4d782831afe013c6bc8d0d022a0e7c7228c850cb30d9432c835e990b32145a88a7f020605b40f585fd1ea217fc7dbd0150b2a075a722cc8514fe2ccc2678e8103be2b640b6825c9a1b04340898b33072234340748d989aff3f6483a4d7980ea00c456c839b1d863214722820d02063a026b7c871139134c603a80109a37036c0084cff82162dae0278010939301cc08780108a6314c423f46fb80f60506847809a8143129c48b403d865e1bec0508141123e10ac194890f123a00f47f28911166a22fc1c8891f0ce6247c364891b0a92245c253873f8d261f820a0c0a10df600f4197832905f61cfc5af8871164a10ac33980cb1fca2cd459989af072204542a282831fb2013c35e869320ca1acc32d87e70d561e643a89015028227f24c2d0f30d4d24ce1d4811106c524860888128918313bc27e84528e7f00f4050873f166a44a239fc0a10e7e43e4891473f814200f4194873f0d7e19cc2a48511014200f40988b351182248408a880b0d26150c3f087e31fb2125420f80770919)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec2b8875321e620ce2ff86aa904f209c41982b1057637d2419cf291eea0ad4702482990de21ac43890d110d1209e7a38e2d055a3dd2412c5770ae21752404c00d0aee05f42b8815d0afa003c14a857b03e61e741a58825104e215441447538af607cc2be800f052a02bc2bb87531012217441983e7233e4632419c5770afa15ec2b88fbd0da221c435d83f721f21a4c437912b10d6202c86880d10cfa21a2404c571106605742be800f052a0b1460e857b03e615dc8c68809050237c41d583af2332203c40688558512102a404c57b0aee18546f383fb07f21824303880910aa20d603d8492906715f400782950af615dc2b891a502ba20d441986150c1215f42bb8c1d231a379a8d2c113226e46861628806a33f15c40ae8c17183a20d23bbc49b0eed467628c872ca25f0fec2bd83f90aee12bc8d0848c9f370fdc1fc85770ae2147c2588f1f889a113c02e85d49963181c42242c5a3323c7c36882c50af615dc89791891f3615440988613115a212465888a6a25f3c7c36882c5221e032409888a7109217f4424888b117215f4007857110e20a540ae9181062e0db441783291e51443e3fc8693233d3e6e2bd85772312154430987ff0ffa1fc4658c6070bfa32c2162cf1f0da21aec8cc82c4916b15448c442c5858a22d2621c66f0d5522d645c867107ee43e445a83f90aee15c445388490a9a17f47cd852300b646142298495095a1754456832f18861ddc8c4869311153e6e1fb85770ae2174c44f8e5907fe3e42425cf991dbe18947cd42c587ee43e42be800f0aee15c4006866f0d5614dc347869921e64634057884b0a1e44ac162885d221e2212895c50f225e21bc4358671073244aa897c50f001e00348ce912f0ce20e642a489fb222612548c2889a909715c40ae857d001e0a542bd85771f7a2234454884b0bfa0db47868e0505363ca28d1c6710e7d468603e86150915466e30a84929e3f3c7c3a9c3f721f215c48cc8752a31b03dc8c64f1f8afa15c48cb919b0d1e1a648cc86ad206e3c7c087866e9e3f0034007916d233e04c445c888b114e212435e85fd1eee3c7c1a18eaea33f200c40087f90ffa1b248cec50f0a96129c33883990fc1466e35491998af615c42ff51978af615c487985ff0d5146562a286a8a327133428051818af615f42bb8571117221f4438888b1dfe132a4f5c54b13d5338613687ae8f3b16d48c0879d1b620664670519187ee0fe42918452a31f23047eb518d89760fe419580f30cf61402787c3ab07dd20be44588b910e220bc18a800f001a21248b6836d028e36e46f68de1068e077c19b8f0f1bf9462e34c86a8a3130fec25d88a3821a1a642a3489d91461264251889c9147228c24e889aa1f3147487c518787f612ec0848546a30b0fdc1fc805b0a46113a8c1c6c70d7e2262551c497154546062da8cfb1baa061c71f4eff8d863bfa8bfc131100545f60898546a2f71aa48bcc36322d731b41b34f0f8756215a77fc57f0d7a22e26f3cde71dfe37dc1508f2a9dff0a6c14c8e069bcf379c77f82ad1e1d454e1368e668edb127c7f6876d0c9d45462828556a1e3375475d82ad1d9141a6030809303a9318e2d985ef0afd311e2a8854f0aa6263c560806914d9310e27c84e900ba040261bcc4718fe0864109821d186e310c8a88c0e988f311c6078211042e310c8a98c36988f41a461b820d209a310a61ec51721e227f2611c54f0aa623944be813114d90b4628b8673019627f418787cd0e7a0b4260dc39f07322a0a60bcc1b1846311c1018c16984707e46114c1b98c6306c0fe8c3c98db07641d386fc8bb3165c2ec4c2fa2d630bc101820918d930be60d8207185d45de2cf904298cb31946135175877e05ac17b5157a2ae2042646cc27189f313c0fe8c8ca2e71b0c8b8c6bd16311e6e3078bcc827f04fc3cd516f82da00e2632cc650406323245dc135117545b60f9857b0021308e0fb8c22a2d732546318205184531ee2a786d2987316e40bc4c1f8b3607240ac4bff837a30e25fdcbfb183e2ffc0d08c7aa2d31bac38e51678ae617fa8b2c25d0b76184a8abc1310ff531ce63983d922ad31ce63183dd18e527464e883ff1395458e1cc8b609a3f1c5480b8d1e987316e461ac02b02f917862f081e4985716ec0bc4c0b806205da4cec60713392fee5fd81a9033a30aa5fdcc0b033e2fea609cc3522c6304c0cd8c38a2c7063c0c18c2a986b306c63481891869283e2a886090c0e283a82ad05522b145862868bbaa2bf0e341c38381136545761cf8393137945461259150a2b700842d85159804608bc2d8515787aa317a4b3ca090732259a8aac0ef008116c62d88164a2a715442f985bb0c3945462a885530062021a7a0c2af0566382268ecdf91e82066c75f4ccd999a067c0ce8d1c999b38340d48ccca29b092c0f8514983ee45160098faca0cf17b4833513d808a44e63b386ec9b0744e46c182b91bbd44e615182a11ad544de1d7909aa267183c35a5131881e127423e512f914a004277dc6710d7a1ac26f8c28107d1364e8978d931be20a9c77d512fa25e36241598de2a25f0a6c14e8d70a24b4494159829d1bc944966fa82a71df944862539120a247126c24f8bd8a24312842548bd49663141c598511f8a1a12742ab40a5814a0042386c6930e19431e2508607223a1ac426d84df0aae431c23d511d8fd2) (ReplayFast.packedGroup 6 0x1e74511521b87320e8457a5219862e0c7c51151fb980a47ea90bce8f1cda080c6e35215980a101c26b5213862e467a908c5f91661483e0b780108107020c008520d8a1e152c3318fd4a417077c74752098ce2467a903c1471c15421e32d9086a40b0e5c3f051cda39a3a92901c399024523b603388ec9ffb43347fe52018196132a8ffc0db16e947f603d8fe2940743b450146d98ce61b628fcc67123f13f5625183ff1faa155a8fdd01b09ad42d61cc86710d26198c85a86b2a3f3128c3f051f780b6148c02a9092896b0c0c25a51f58cfa016c86151f38d5624b40f851f186561f248f7c10d0d320e941b28363051a37c4263c1d903e21aac2b6866e828714740a1445f8cc6132222ec3ab1be1100e20d91a88167077c1a840b18a36100a004c4c7016602c4346878f098a117422f84130822198432e8008986f30dc62f48339f5e41f42b7c56f0af220ca8f6c3990e7d47ae1948283197946fe02791bea3d317e432d86aaa3cf0bec8f2d0c30201478e189831d122947868f1838d23c1478e138827711c9478633887af11ca17f48ec864ea3bf171486b40e58cc603928cbcfe50d3204342a783b1232e12e417290bb8a8e12bc85d51dd8c1642b27e1cfc30d15476e13c8277069547663dd87bd0ace1dcc35990d98a4e43628ebc5c521bf144c2a683ff0cc6437a3b4c45b081e1da28eac55b09d612428e9c0c5022947466eb82c31ccd3bf67948e7b06863bf28e7cd5b1a8a07f46a64f17a39e3a4478b83431ea1473e8e78e89067e39ca8e7c34706823c328e6ce7b0cfe3ab28e5c3f9097614025c5c4bf171547262fe864aa38f152c60451c580ca16548b351c384ee17f477351c197121efc5d850c389de430a8dfc07504fe05b404d8039083e12ca8ded069176146ee03a817323551f7e3ef91bb040a07dc75651bb9de207fc73551b99d8a37441048edca36f139c27a80fca0db13b483651b581a600e28b7c075083645ba501c52300b6280c86a51b3904a148c02d9092a3630ffc2e58f92a35f181c5a24d219a423e1c0d08e12940313ac5004ec19d820f541ee8ed09d833b041ec8f2ea35b04347f2874d0d3202fc83e86a906ce17b469151ab883600e2412c05b104a46428d4c455089e16648214fc18a3a16b27d8c871079127de2848fc0903f148c87c80c3088a03ea3dfd0690d260da414487918fca1d2c1a7468d896e15343c8404b8c0e012432684d90f7e1eea024c67113ed0006024800100951a1634284db0d190dd625285c506e920362b390688f2f19c437bc6070d6e3ec485640e58a9a14242e283ff01ca1a3225ac673096a1e4a301c0d500b20cb408045fb901a004202ac0d300aa03ea2f2c5130a9a0ffc331881e8b5b43e42b4814287eb148404a855a8287030c26a40258ce21424343865d02860b4c01282ce869b0ed44b240258ce212dc284854d0dee1a2c34383f50b5a00942c286930b8e059439187970bf6180c22e85e5069a1e42457c8af02551f5625287d4925b15b449651a780fa23b625688ec8ed319c43498607216d046e22d840f086e1da43bc878d023611f23eac54d07fe145c66f85c50f9e1f547e98fef098e03a421e51a586d609dc1ef51a18a3e12ac2ad50bb821a42ec1b2519f8a2e02d488351978d3204341d883630516031281dc0b506e111ee06e83b716e9105e303849b0c95105622d86070d6e1f9c3f487990ea21dfc3e0847b0c9a192c27084d9082a105c2e385c30bf60b3c16986870ca640ec0b2518d8ace1e342968fa0a2bb12bc2ad84eb09de12342a18124a2a3153487f40db81b6028c008514f8b8e171446c50c78d86431a3a1c50f0e8527c608389f0a293141c8a744578a1a115a4fdc50f13f50dd6283837486e3141c1b85147870e4572891c4a122451ee633a87b89e8306648a442b7856e3d02161c1f705851bfe21591468ccb199437f49fd8a2e27f2834c6c120d144ae2a49150a0ff16cc032423b8be608ea0a7c51720fd04f609e814ea1370344411506f8a4233e24f9c51b13e541a634983811f413ef630390a30d693e8633886b29e3f124420f80109c5b302425487a50f82193a6c9c4b920dd207e40f84c499cf04440924cb18212426a621c109226d20263a983fb0af6003c1fc85770ae246647de815d231a20248cb83f1018a0a047f38c430c2a36d442a8fa31ed63e847118209196121562bd857d0aee15c477f4809a31a15f442a800f1f7a0a542b8815d23321d4c8958e2d188636d440482c519ce04240898d931015310e1fb83f90aee15c428d8f1e90130fa41bc86bb0ae23ef40ae885523321d4c2bb800d0ba60b1462186db075e05fc0ea9069101146362b88fbd02ba21542bd91990ea60fec1fc8577012a025c04683f107d244ac8c684ad0926174c30a81dd075620228c6c3f707f612ec259851b05961cb4089869f0a8e30bc2a991a0a25715f40078571018a19bc817d0f30d553ef6368855f012e0fc2716c3fb0af60fe42bb8fe70916123481783e89bcf3a7477081f91ec9339e1fb85770ae20a0c1f280930116025c2ea812908a2201c40a881d19ce204a621c815103a206c40787ef0a96129c28b91a290ab043434c91990d5221542bd828107ca07c41b24855821a15ec2be800f07d232f41d3829303e20d9a3a9c3f70afa15c487c87530d324664621475387ee43e42be85710cde)) (q (ReplayFast.packedGroup 6 0x1d8c16f865b0162365439286ad0d560f8c34b8d6303e617f47488ed703f23d42392c76301620b7c32d9015058a35fc392837311fa0cdc60e876507c61a84611882f1ac5308e03a816d184520be25c81ed0226151c2f585ff13e6165484685c51742253c68d8b7a81631d8c17d82df0cb60ca405886ad0d5605541f1868f1f0e0e646e288f70696145c3388d1d1f4102c639280c1065240cc6808295105e35fc05883ab02e601d4611c26504ba179c0f940b18e4a03046808295065240cc17d921b01620f8c16e876516662474064921c816347141f780b1069629b42e3826f1da91d8e1f882df0cb630dc611880907d2045c3b1815502ba35fc027859b244d1d8e16f865b07e230dc40483e9022e33048808373078635fc3b18d630bfa02c43558f871dfa395634b81f281631a848e280b09ac729fc47b8a9d151e346e06484ca99830b7c32d83f1186e0304404845d247a486468d86ab1f0e1a3c34a8697052a07bc77e85fd11ee0d2c53685170ce2330468ec5c7224d346e35091c5016229fc1a58a6d0b8e09bc8784c37a46a40ba16fd0dd05bd30c6802901b233911162228406907f1a64086843f9066311a16fc2df0d3230dc086843f0182311c419828d107e48bc1f382811861311e34c836706c631b41f186a8907f0b7c34c8c37021a10fc19483a506c60b6c16c82d70d3204341d2836507de055425c82c51afe20fc35584cd0cda311c1e6807504ca10848058501182630bc1a54c478972040c2a88c2f188e2b04536849b07421e5a41fc6a50bda07648e285ff00ea20fc4f9811d2222358a61bc2df087e303e34c810d0972308c14182810116486460783e5190642ba607c10d09720d940818c77023a303a611c10d0d32030425c8cbd07d2440441983a706ce07c408181d91f6630bc61b8c228e03145c06480f08a531a4c91f43458836364a16fc43f1a360bec16f83e707c20a0c14081552436384c7ab8f8d206e3c6c1508b33123a2b641a2867124810b7e68d843f05be0dcc19b88fd0e0234741f186ad200a3bb42fe85291eee0a847174d1d9b2a3e0c80281c71f123b6431b8f848e0323f419b8d95022e405468e87650cda17fc2bd85e70bda1c046bf4d1d87c61a9478c8f550542384216fcd1b087e0ca416f81551f0e0e6489285fd1b8a0f8c7798f770dbf080c71742df865240cc8e28d1d07de0b5441782df0bfe27cc33691111f550b7e1f782d505be0b741d583290bce17b46bf86df1826283c65a4d1da0661a841f186a5107e02c41cc8a9c816340cc25c81130dfa305c8468547222217ac058483f9c223b647aa8f85040620fa68dc43f1a3a3cf491d91011b2a0dcc68d828307ca05547998def1e463be42fe922a9a3710fc08b8d1d1e7a48ec88083e90786346c0aa8f87248e395268dc80906e644047a48f2d1d7e3c047a382071a3629fa7a4d00520e61d8e02787629e7b1ab41f88fdf0506486404b8f491e76119c79e523b887e117490d8d1d2476486492483e51e6617f49218a9ca49348640aa8f872486491e2fe92459e523af41018df4a48723dc53686710d26490628b923f8c12391291dc43f1a3a202414180c124761aac34a8295221a1cb47ee923da47235fa91dd00520e648e6027816f03a5347606081e30d4a347488083731cfb3c0479686fd202a39f46fc81fd24570a8453f4d1d88ba486c68e41e387e20fb414191c52066078c90c8f431bf639fc79785c703fa0d2a68ec6a5245648648198f2d1e6e37e41f28ebf0406471468e834aa4572024141922b07d148de28d872ca4574054914910d0e5a167c203805d03a605bc6bf522985ce35fc02781d2887f3f9421f4d9187420e7c574446f88de1494239443f887e364487986a90d560f8c1f3866d02ba3e0c1948f8707323714892513f8ace3e827c3cb33153a28d42fe814704ea375a7c1cd951b8a3bb654e8e5591ee44fc5474d9587320e7c5b44d91887e1c96915811721e604542ff92350d4e1bf48cc85390216179c80780110e02471419b80d90dbe0f84140809724363e0c7c386291f151b7e1f783ab05c20b7439291111e3a3dc47768ea91caa3ea410c86de8e4b12e428d80510e4a46aa380c32905061c041e1807502da0982681c2a306862cca269c1dd03a616e47e3443f822a1514085843f1b2a48640aa84d30502024c045921b1a060f943544d039aaa364468185fd01d223da269d21907d20de4355900f09a617f454e912591ee29fc1a586930a2e436c6948fa09b2b471491592350bfe0fc42f3809724323d2c79e86291e8510fe08a810b0a8a14e414183f107d2202491a86ab0cda403c0ae843f2202134c2fe8a9d11ee2a3c28b906489a73af46ca8f291bea4494914443fa21a134c203805d03ba074c21f82ef05da364a91ac6a5242b48ac90a52338b8e2922918cd2919bd330e2e38cc28887110c3ed522f86ca0d9c1d28faea41f029c1b1510d89de13b490782f69e7f153c089910c9a133cfc6fa81a11a113556799811d1aa9489e0ed816f02da0f0a90cd219123a0c544705101a202489c48e4f459d7a3cfc3158f44a087168c821522d89d2151a915c59d0b3e135a914c20314fd489e1878b24a44b14242898be2a447116c24c860f223a1ada910c41b08a9487e24c90eea43b145c05781550ce21a4c7d087e70f321c0c343868b01e2196c2e0803b0eca) (ReplayFast.packedGroup 6 0x48e1f8809301f1009605880250656048c7f280bf107d048e0588025065619c419782fb0b9e171c09180af01860bc441784dd0a12186c5ad42f1966644245d84123878a02c4012832f0656173c2e38d9507c60f9c071811502160a3c09185db0a46015433b41239daa368c78a8f4f04ea0a8c1bb813b0e261d3a012c0b105e202fc01283e50246134c086869910660d8a269c0b105e2048c46a802507ca173c6ca84d3146b1d4c8fa44d38b8e176c79884d302aa333246ac2830049048e01283e501620bc414181228b7b296451a85090a9a42d2091d1f1017e035409188d505ea13b42de8101005637c40bd48d5a3e202fc2b7d037052a1a542b7402581620bc426980248ebf1d7c5ad45cf946a28ac06685ce89a71d4c603402589a602c40128fd701a646ca2e7ca23099628aa012c8d501620fa417880bf0cd200941d38699022620cc1b38c6d23e5009605883e911aa045c1e1820b09a6176c88882f10cd21d4c1e481550b9e01d408084eb007209248468a9d06962a3c53f8ac5062a009246ac4d3016203547eb85db222219a491283e9075632f40aa81ed211a2a741a58a7f062a20ba2e7c0c701a646041e444d38162016446a80b107d20bc426985cf0d320e9c355901503ba074c2dc859502fe174c0698fd68b9f235405885cf1fae031c8c091f48b9f02c41f488d5022e0f0c17880bf0ea6004486191be89a70fa45d783a7200a07740e984d30b9e3f5c069817e975f02fc5d78fd7018e034c8c08010975f401426948d581620bc405f805907d243b465e88d5052a0b9c2ba8cb891ab1d4c88686028ebf2c94599830d00490bc6058811502160bc407c467782160b140084669a1f2147406184690b5a0fdc02a8fd885f3142485e42f18ea61d7a091c2f905e219dc14a40b18162048c33488d4954b1ebc48448d58da233e428f84090a06291c8a785db11aa0bec3b1882f126e307449848d58da233e428f8409148e176c8a7855f095e1254273854f0e4a0fb4134828121620de43d788d5121246c44814a47807a0a0c39248fd8b8a20ba334caa51fd6145c3688725080a0fbc6c382fb007a1d8c1bc85db175e12dc2a68c1d11fa171c334882f165523f651888fd148d2ebe2ed8517175e2e7c52485c7105d2ebe2e28cab0192145c338882f175e3c8260ec5c51ff1303e07580ef06e92a9636888df812e157a46ac8df11aa237425b854d11fb041c349845b0a6a3e82204ccd90811002634983991f421f943f38fd300111c9636883f0824702c4215812305f600f439288e10ec6171c49c882f8ce21a4c1cc90208fb319c4893870c8e4b02c409187250ec73f943248aa48e4b02c409182fb085619c43928bb1233e2cca392c671007a0bec34983991f421f9c3cc868b0b8e29648cf8a228cd3198c05a913b21b519462b685730ba911962fe864e8247048c141921902460a0414180b108ca1a647f286491b2219441f28c83190242c2328c10d18ea31dc294c10306c91196338812304d202c4215921b08ca0f948068e7f0ca22bd454e8a350c1217f42e3852888cb11943288af5153a28d430485fd0b8e3cd4799907f1e61194633886931f421f9c3cc868b0b8e0d2c0ef8a128c931a6408683a5241e474a232c1ed1ced00961cc86931f421f9c3a887990fd61f940668024824702c4091895f08560fa433884651fca32f41d388f7015e24ac48585fd04da1ee430487e50fce1fa47e987990f821e1c324867f0ca1119609180b10ce20fa41bc895f1272041c3498fa10fca1f9c3f4868d0f321f04328846508ba4402232c939121618240f688f70cd209b40ef91c922ee1194730465193ee2472294c6b713f2192216fc4ad0371048e058811707d20de406482df024614a488083c3041619445928b5b1666404c3f287e70fd61e643a880248ca3198c5d8861b89962e22294c45d0a52198c56c8a7f166618240ef826d0ca217f4777861b1ccd19460f68e690b873f14815452996b62b145d88b15062e0db41368eb885bf0fa408686991fca32f41d391d3220212fc053836718da3ffc0818c5f18fa189463f412381620fa41bc842b0e4a048c355868f21e602bc294845d22020b7c6b145298b861e1c89f878282471c94680812322020a4473e412381620fa41bc8809085611742e1854d0a5202bc3c387830ace1d8c0918b328a53045480a8fd90ca248e456c8b33243219c4294472581620fc421586a50e4a11748808d630bfa3af4794820303f237d43c58e7a8e4b1c942e14763862e4822392c54d03da194456c8a7f166619a60ef85fd22a5194605a83170ce242f22e1cb5b17622c5433886930c120c5c72242df8bfa3d1a058d0dd0161078e1fb918909d21cb2058c2df0cb602c40f18fe50e9a0f9c60741e381620b7c32d81e30d5a1aac1f383e50d2a43cc060829505060a0404592192436355477c8f230bfa0a9453f41e381620b7c32d921501820a04680901524360a540f681e307ce0f843b28e131d263d5c0fe8a7e83c70a0c90c91c5078a078c1f28f311df239dc7918def0b8e170c152865081631d8c17d82df0cb602c40868fe50d321d3405780c10d560f8c6238fc5233220fc2fc836505b20b5c6bf832903b217b41e6807504ca27cc2cf861322221cb420f8503007200ec334870111ee23844a7867104ea12947e146698cd21f64338868a8163))) (q (q (ReplayFast.packedGroup 6 0xc4c2f286d319be171425287cd0f9e0a2c2b3877317623e8434c85270a5e32ac3544927865a433a488c025167e00940a78927179e19c48eb8bbd125202bc88482fb0606244433e49299fca280c0018b9716e60db434989f0924f225c88c491181aa2dca467c8cf04651ed61ff8f3a88e71e644fb434f8f9a27da173c69907fe15342848fe5015e43fc3c48fd30eea1f3c23991e90d050a2e338810707321a4c4178fa10fca1f9c3a587990d060ac414f834e829f00941458baf029e0b9a29ac1070a690b9e0048feb05ce252c338838d0936181c35b87e90f8223bc33bc27723910b9e00485c5094a0b9c33b8fe5015e1ed418491e1232e249c494840f06e11ed625285c50a26317c4ad88f50e0309dc02442e7801217147f5854f09720b9433b810d0d3246247f285471862025c04a8f3f0ada15cc2bc85eb0bee174c1b2836723863ebc7f9922905ce1e741a54677894a19dc18989190ed2244233bc5c50a2619c44178cdf0e0224d21e7c4a51a5d053e00484af18463fac33b8405029e0f741ea83cf23c617142528f631eb23b1c2ed83ff04fe2a920a7cfe5015e00247f58c23029e1ed42e284a518be23d433885fd04ee3f0a3dacfe5015e00247f58c23129a19c488489148cef00246118feb0cee24c449b85c50ce2437c488467780123fac08b837f19720f7466091e3095e156c2758feb18461ed403e84910c0219dc40687ba8f6b17141df8aa51f020ffc3da8f7c998312948f14cb986fe00247f58cb920d21fb43ae91a511dd32e67f58c23029e23f25d7c025051600245d78cb912812ebe7f5893d081e116c25285c50c0e2ebc84a4cb980123fac49e85c51846250c33890df122532ae2fc84708df313143c48fd31fde1f3c37c4c838b8e1a12640c36518fb17dc23149fd8b8a27f2255c51f083212ac227448987f21222004c12f001131de18b830f163900267f5800898eb17e42374c5f8a9a171487f83711fa6137c3e78cde90c302bc7f240098012218418b830f166e2c742e284a5232e000c5678b9387423382430c0090d3204342a78fe5000617f443091d3097e029c2a3836306ce17dc0818f3f08c6094412791d490c33f9408686990a9e12e41728547012e3cfc2b685730bd617dc2f885d306ce0d947f98f44801304bc00447d194ee29f42e284a519be0ffc3e840098012218418b8b2890c3002459480090ce2467c5ca851910bf19c47f58b8f0ab612bc66f8b930e031f343bc90a080131c0418b886110be1a4c1cc8fa10fd23fac3bf8b372142002459d8c2316792be60e6833a8e033fac3808c5f166e48245dd47019fd6041c06485170a320b942578c5f166e2ee433884cb0d260e64417860716da3e8438585c10b8e39143f38af91472196c381816b04fe1cb426a901b015e075c01d870098bf145c47e4c378bfa11c2004c3ff0a9a12dc08380c90a2e19c40044c23895e0b92602c1f71c1523562ca85d28d1b116c346483f84e209dc53647599846004232fc16d03ad0f3603a816d04fe1bf4130428b804a0a2c19a9101079a24744a288f706de1b4c79743cd804a317c097865f05164404012833516e619cc8cf8bcf09721b4c64190b08517197c012828b0d3224744008945021a0e34369874d0d5216743ac890b22ce0f323acc671062609c430486b70fda23dc3ae836f07bd186e03b8f1e8517009462f812f004a197c08686990eb2186c1d8836306ca0a2c0f5883f23a5186e28b861b15fa1b4c33886090e9a421c35b47598cbe009434c810d06f20d8c1b2828b23a61d640f5883f8da61a643a686a90cda17fa3acc3a115f9197e01288d50cbe44040128c05128a247441f892b0f261cf43ac8c36980b197c8808025066a301462fc12f167d30160128117025e2dcc339879307220a248cf873d179e1f347dd89fd0cb6170460283b919be171c5de8a410a36017413f872d1fba0772602cb730ce63be41b98c0519be2ef232fc0250cbe235260ec4ad1f9919de2e284a50c99197e012865f0ced14d6349853520d1197e012861b0cbe04bc60e90690fda1d7461bd1a511ed2e2624d806923b9197e012861b128a197c28b80250ce220bc8cf8bcf0b8e17145208bbd02d609fc4f9815d1711197e0128c1d0cbd308e06c816f009e01dc20f80388e17126c034811f0e16477232fcafd128a145c30d81170da60efc79c8671105e197c19d919f0b82171430c8bcf177a12b428d841900ba115260ec02514692ebe2fe8002971317042e281d700ba2ef251ac399071a2e5a46acb97025e24e241fc94506fe24e23afc0d9068919de59f812f1239186e18983171289173e79682b91bf102c66c18ded1dee0a9c6c74025816241bc01245bd8aee15f433d91ca89a715c42bb85d2851f074c12981dc824715dc1fc857b07f6466a012c0b1004a134c09180bf051e04343a6869920fa45ea147c0b10246030c2698025015e19c46ca85bd05f60cbc17885cf0d26171c7d0882f0fce14243a8828f16b516f608b83ed07e20f0c105827d0b9e055430d875e851f44243c98b888247134c01280b11fca04542a286a90dfa042c1478123065e173c2e391c51b4a3dc478e8d031d51134e01280b106561f248f88123015e134c51a84092222176c7a185bd16b630745a445bd862a16f230dc0af0b7a0c547978dfb05760a847a690371e05134e195828307e1) (ReplayFast.packedGroup 6 0x448618b5106de09dc33191bf0b8a1a6c1c48b0a809704cc3ad80b904e628742e280250a26109459685210c06156c2d684af0516144c0258ba706ea2e92596c82f17512876099802504e6144c2e28a1c96432d445908b258a42180a0f5c5210c0607aa50ec82f16591d6e139875b062604cc0978025122d1d6e099812f004a23c4338838d122e0dbc13b875b19bd20ce0b780388f03029c4194385870a1e02380c10306cd0bc62e2905e817302e417882730a26109409987bf0a42156c24a84af004a1c041898a1c8e0300941a584d50e02293a3dfc02514a502e63df8273084a176c2e582f1022e2d6c13c8155164a1b4c2a7852103d646242ad80d52126025c0808c670f3a05cc05c4b25995a32bc85847bf8f7e0bc208dc3ff02351efe099831b04e6172c28980250ce20e34417868b0f9a159c35b8ba90a42156c30384af17491be6338902085e31be42aa812f05e2009446d42f1825e09cc21286f90bb615542e5831b004a0cec0aa891711e2051c6f94273964a0bc429082730c063fac2aa811703d6180c1c6802517362ddc08387bf168509ce1788b250a42156c25784951fd615540128fc1155a2f5c52284d517aa09cc284831b0091280e02d8a0285e30bc45928fe5018602fc5ad8133004a2ccc55d8b510a4612241b791a9012e1b4c13b8ed096b73f9407a8c07012631cc8c4434f8ce60d3c3c94a0381a645ba178cb2505e22d6a46ecd2913ed0bc609980250cd22d8c1bf8b7306d20bc45f78b81096b142433184b485e30bc450190ed0186294c5f7866311b92dce0998b65804a2d425b1c02517510bc617d830906260bc25adc13316652d1e87a864c966700945ec4b258df23fac2aa812f163f00944a44aa5804a255a510c18d22b51be609980250df1237613c85c70d352346468806911b9287e0b791aa92b7014406f91ba926f3fc466f493585f61a2a488c4af0ab510e620784970871243e2cf859d0e5920a659b8a1910522c720a7c49f081e01a4305814e90cb127c207806910c923f628b830f0ce63c82433c131127d1d7e18a875e90cb0e543058b6490bf129462f48298a2641ea3e8c01302a11e268ba82f48f030e2456e404b80962d8a3bac49721a51d7e2e586848df304bc4ab469b8eb61a12333c77d090113562e385c5148911ce290855a888b1d7c83943df8a1e325a1bac4b70ce6033437c414f8c9a1e04240405586120c4c18e890e804b053c02a85210ab6009487c80c309aa0fdc2d18445222903962e2828a804b009402580e5029e0154290855b092a12c42578bbb150a2f22025c0e5029e0154290855b092a009408b804b07be16b425781eb06ea11cc3338b47150a2d52239c69b173d0dd65bc8a85170907ae290855b0a9e04347f28699231202fc4198c07011a424c1b38363218604041e0833302da07ac01c84f11e7d012e072814f00aa14841ef8fc106ea053c02a85210c06053c02a852107be3f04072855b092a176c20a84af08e6012c289882f0d372a145d6404b882a2f74524845b04f2012a239c5210ab6153c0868fe50d3246248ed80971d763b2463383cb0a8e3cfc76a856d0ae617dc16a869a86eb180c1ba44158b8a48ca1bac31b06262882173c39f22c50396173814f00aa14842ad802506ea19c41ef80e5082a2c7459b839f223612bc59d44158606475c5b640e5804a0b9c1ef814f00aa19c428485210ab6125420a80af1fca03943498399105e1acc2e287e708e62cda1bac2e7029e0154290855b004a03543ba82fb01fa0404057803b0962180c1ba8b37062a28e23bac2e70a12053c02a85210ab6125401286710962180c20a80af1fca217c41785c70b8a28e2072cb8f01ca2ca220ac509220e317c59b42e7829e0154290855b092a0b9c184831307be105458f84af150a2c8a20ac14f00aa14842ad82e706360c4c1ef8495095e180c50f8a8514350f7e7f5805485cf14240a780550a42156c24a84af07be198c1738a850b8a317c41780af1fca2cba173c14f00aa0b9c290855b096212bc1ef8663071a19c428484c1092a219c4328b1f168a46bc37b86b700d21f9c20a8799208a09dc3e842e78a12053c02a85210ab6125425884af0c060f7c3318cc30ce20e34417868b0f9a159c35b8607235e0b9c59743df829e0154290855b096212bc2a68509092a0f7c338838d217a1a1c05787cd1fca159c35b90690c0e2e7237cc40f1e410f7e2a683ff07bd186e2e38a308a6b0c5464143df8b8a144c37c434f8e7a0d3a178c67d01aa2c9202ac91100aa053c012866905e2148c02d83df015e21c45ad8671096e14242a685e516ae116c29a8b3323ce42f432d86d30e99179620c84ad23510f7e7f28a3521aa0bec53f8b3305d341a417491a485e3053c33492250ce20e3417880af017e20a45ad8b490a9a0ffc87f87830f12159c3ba8fa10d6e14bc300846d1f62125424b861b16ad0bc60a782f105f60c6c8678a2285e3053c7f28669244a2d2447e8b3280ab24440a780250cd21794291805b0ce20e343698055015e02fc1788699235a1d34354904321da4714244845285e30c4c88482f1237a041c1b487ed23821d7487683df04f2296202ac05b0a463f9402a8a0301f6031c8c090929253106c84945e5829e19a418986710bca2f8c4fb91090f9a02bc2b38fe520d22e822f2c14f004a19a41c68671244a)) (q (ReplayFast.packedGroup 6 0x12542578a570c0e29545ee87751fd629325eec7790f7619dc1a5446d8ef61dcc23646f789361bda5e4cbc917ba35d41518dea97bb0ae41508d8c9793382c6d082a71e252ec668c84331ec12ebe36286c317a51e5e24d8796975b116c8634793a2d204f22e8c50f0ba11a0e57a879315b10bae28785c518120bac34140a5820203f401380a490b7216c03f8aca88db0ffc23644e18b0e04fc20087610e45137626e84e108750a365368a6f051a25f25c4cb891bd23c441568f0097132e24704829b1e592e2614c82a11bf122c614488b0970b04348b54b798aa6461a5bbc1df06da0a247374b7386da0a240a38de096e3433459a447f8ef2159c23f4b6f8a2e0c743434b6182161d6a0b2c023042e05920d7c02b035e01825adcdcb1be6063c6d54b33821204a2211c21508451b561d383b1066901561e2805505f90b4e33a82d283df17d40f740bb8daa02ea534c6750d8e1f82533c38b21cd29961e286c1015129861d489c888ff120423f84df214d297e03d915c91cb0cac33e412b81a204aa2d6cd8f1b2e0aec6b544658d7a19c45338feb14ca297c472846514d212bc172869b14d5119628984a50d7a19c43b4840f0b5a298c23280c701920de44b2897c94bf3fac53286bd0a4228e42ad84af14d114a62fb81f0898f1a64294428d851a04c4472428d96b60a3453080cd1666131c52f84cb14c6043434c84371fc92d6e099800296670a3453086731666298c0868fe508d202bc52f8a6b098e0c0c3318a0496672ccc146833d07852cce287909b098e0eb45318a6120261f9c3cc8b350186297c3ea8a6a898f1afc8378a6c851b035419586db12fa1f24535906f14da1afc2a4828d14c6480c3f5872b0cfa2cca146c10d074a1a641b18365051a131a599cc0914c92cb6282914a9653143c9124b218a0e454258ec5f703e92a1628990d6884f14542134a3989362a121a9c49f06a528763619112943319d46374a058a12445a1adc49706b5280e00780c4936f401480a86aa92bf1adc26f8fbc9287181c5894069941601a451e445f8a1e117a491cc7712260c0c4914935894e4362493c39516c112ee25d902690c3322c0fe8c4c90533dd474681fb1d9d1f5e2b8857d0cdd1f5633186d888bf152422f475f82da46d221bc78106c50fae1d5832907d50e260b991b486a31714716434f86a21f92054c0a900960e2449a834f0a2610dc5e28bc30a42156c25b8495095e19c45e0840f0c0e477c854434f8712012c1a78feb004a2eda3adc0d3002110de1c4802484df09bc3d743898096143c1c484370eb61d7c5b78bc30ce60c0c430475f8eb610dc1c48555069e143c02584a30a9648342ab8b710f4619cc181909e8eb710dc1c48555069e109428780a900962ce459e8b1d0946152c86886730aae02bc3d187991052433c17d8cde886f0e242aa834f0152012c21b875b1786198c3ea875f1476249c05784a913f51f562a487d70e5630223adc50f0a9615541a784a30aae1e8c3cc804b01520e2421b920d0ce247b45ca8721147e180c27384e90da642c2390c5cb062a1a2a21bc50f16722cf4251854b21a20ffc2ab80af0f46249c3cc90451432172c21b87d508790e262aa834f015210947e0434f80960d3c1c444658c0e42fc3e1434f80961d6c49a895f08ca2ce45b78bc30606198c1a787210e851196232854b015224d44af86d3009619c402d850f094e26dc8f68a0305f60c0c07c80af1285280e28785570f461e641ef89f70cb61d345ca49b78aae1e7c2b38863163a47b43dc8b29159e3f9450183c888cb24d423280a892bf24d4054852300b6143c02580d50cfa03ec17d80af12be2ce45e186712259257e05490ed126a119602d846491af152c911475b8152012c5db8b370ce21d6c5b680cd0606132c5c78fe51f8202bc8848bba8eb7012c5db854b0152257c3ad88d692bf3f0405448618cc60d3c88b872190c22e4229ac50f0a92198c390853492872c744fd8b70926b19a4054475ba1da180c4938b370a3a02bc3ad89fb17751196287854b094e155c3d287c10152148c50280af009624d44fd8465143124d60258a3f08cb171c23248d78a1e2cdc51c8bbb0eb6198c2ab82eb0a69230634986f88fbb13b486444398efa411421c47d58076137c49a80f88f0f171c808469b981e1f522d6c4a52142181c22d840f0efa42dc296878e815302a402585ad0ff624fc33880250a96129c2aa850f23da43bc369892f0f3e1e843d1874d1fca1de47e987990cb63f7c05787870d06250c2e085c51afe1a6c49e45ad8096032428b85ad1fd600245db85c50ce21f745c886991fca04340578b39062e337c3e68779118226dc5e148c19fd62edc2a784b905ca308c2a384951782116469647dd8096145c1458b388b5b012c2d6475b8952129c5db43518e960d4234dc05d118211448b784ad12022e244a040a980961d6c2aa8feb004a1a6c5db84d5167224fc51d8513007e0324338828b0d162e443eb8fe5015202bc078475b80960e24287813111ae24fc2e3854b094e155c3d287c108cb000c13a84648d371a6c46b831512251a6e18b831f143116b60988389804a2f121bac0130b1a0542139c4af0fb907ae1ff895e817309c43d7404b81721d6c099802500960c241898b20809704cc01280b90eb601641398425022e012c7f281eb018602fc55d88a717de) (ReplayFast.packedGroup 6 0x1204179807f092a21ac8c28b7080ff1b1c24082f3166a02fc0688fe300ce40e41da912b0f3e11fc307807f109a3ff456843b5966a030c43790cc80ff1b1c895879f0ace11ec1da885b00fe404c42e4481966a1dbc24042f38ede0bcc59a848190da4332179cb35017e03447f1806720720de429286c70a5e0bcc240886300fe2b3a240d039075e2b6a179c52511821aec24e840f166a02bc0688fe300ce183c35c84810d1e1dec7e982f316591ae6292849d081e03447f1806720720de4363852f0c1e12043bf87e90d7219d45a086db164d230659a80c301a23f8c033903906f214bc5ae4525893a2cd406180bf01a23f8c033903906f2230488f912b0a4e1494437913100fe1dfc56b87e92265230681c879f0ef2103c24e856706f23ef2435c499168514be35f850f093a14bc89887790efe1e7c3f485570a4e3e82297c50f0ce214bc29287e0903f17142e8476f81a247f205cc10908d1020605c80811f8221bc65640b9810232bc4ff86bb08e603447f1806720720de48d0881f169e1e5c5aa40819fd632bc05c80810fca3f4c656886b0ede21a205cccaf0a1211cc24a89ff0d7640e41bc906f19722d1459d85c501722b5423d83b516462cbc18488c0997332bc239849513fe1aec0688fe300ce40e41bc8cb90fd21dfc3cb86070902103c5a14cb98ce20de430386b6995f21cc656c4730a423c1a040c0810aa641bc59a80bf00224624431906910b91dbe084876f1641325e02880108f071e0c3bc877498ef19ac34c8faf06c52e16363838b11ad17c62f8846288d7152c24c846a96c31aec4ff4b15872e0e844b640a581a2029256fc4a509362c0a536cd391f5210cc7cb49b38d8219c435b49959d2a10cc67548578866385217cc3130ce21b0433182f880bf017c7eb408181a602023e8c663062e0be23d4c9a707fe26b21c1c4bd05290dfe408802511210dee1bf837b13660df44ca437b86f60e0c4cb475b8ece1bb4021473d81a600b21c2c4d506b617245ed437f86fe0e122c8c5910fa11a26576899907222b7a067c0cf0eb51a0e33889f68b9f29b4232c46514dd0b3e837800285870b0c7dc8f630c3e3d92161cf671ede18d47b9428b81160492143c28706460b0c72e42879b9a38140fd8db8839f2c6435e8671050e242c28b85cf039e196c1f283790d0e1f342b38fa10d1e1a4c3548af5170a0a2c7f24287850e267c1d68ae907522bd42e781cf0cb60f8442b8b61162a14248324287839e0f8414385c10b8e17145098b0500be03e47ef918e850f1ea45748673019a173c0e7865b07ca0f841bc885716c22c5428486890f9a1cf416782870d0631dc8c54b618a3a030c2348b6101f91ea60e7865b0b9e0e9457a86bd0d0a34a490145cf8506325c50942a987520eb414b41cf87c22b64154828b195a073c2d6c5ad0f52173a0e7ccad05520a2c58c8ad907ca0f841818317056e0c54574890b142643b407c8b05039e1af42e28da4995b0f9465642a987ca0aa4656d0150d590aa656c83e117120aa415282b119570aec6ef4c6f854a2e22154cad907c231bc14fc2a9053e0ad46f042a99bda0aa477b4c6f87c22b646378d9f17120a2e1458c8298df0adc3d48f2c85170f945368c6f0515325e18a8ad898df31bc57a836d15b131be32a874c85172c64637828b15ea0e94574830315b10a2e6378b1915b20c0c18b831515d2242c50983ad21da267c58285130b8a1af41454c6f963209a41f283790d7a31ba641c0a71f5e0e9414a47c381a2339a358c7790ace1f0c26f86b085d71b0c33882ea98ef1a6408691788c9319247f24c73865632f23c8c2890f22404a637cf2f1da20f847ab446b8c1e116c88e9132825709c423540a58a4204ac052812687670ecc81c4c5f81ba2dd2618cf771c1607fc7474c0781ba049a5eec1f1074e07ca243c4870c312ebe233842f08011586290856085c713bc1718a36949b1af45d74a3782d205f401a8500945b41540a8411b896e046a4faca3713ea28b415d82a11b1528de51b8a4d1c120aac6f04a4d85460af46f44a379ad235b41528d72945b27d46c282a91b3d27d615f82b9054e3c42418c0f50229112e22585da8f2700543c980448e5f01b437a872e8f6b16240a8446d830a054221fc51f19f10d6e21f88e306b6290c097897b106232fc4fa8a5d087e238c1ad8a431fd62934097897b14be295c52a849708b6103c172855b14b613bc2a68fe300ce11b423e435b93ea29747f58a4d087e29541ad8a37145a0cdc8828cf90da2146452d84050f692dde1ce911a946f27d452e8feb149a289436d897b094a27d452e843f11c633e43688d870a32295c52d895f016a1e0c590435b887e238c4fa8a5d1fd6293428a86bb1b0e043c52b8a5b081e15341ff835301d20d6a4fac43f11c604c44bd81351486310c50a86db145a20c459a834b144a298451b81ed06e62dda21fc43f12f620c45b8443f97ba29740998a430d8610fa22ec675019a041c1b68693051227d221fcc3118be301c21f8609142a11746f88a2d074e404c51b443f865628b422390130d1e28dc7f2810d017e10fa62fc7eb0e5619a452d912b0a9230242508a4d14ae179602d85230bc930c61cf83a1145a2854607c32b08b9301e33486b70d6a19d43498a2d146e0cac8f7495f8ace1de4303847f023a257a5eec521200241bc2ad86bb1486))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37406b8837002103f603981090aa61a648c48fe52112004425f80a70e01012607e811b009219d41678a5f0aaa1034368800306ee0e1c13943778d720c2466f87cd0ace0ddc53385ce86ef4224658837906ed10361678a5f13fe40042af84ef0a06109c206846500f23f8a213d09104e5103624a812b0006208c20685c50d721f64660830f0ed223c2206c6b915322ddc54b43778a261ae466f85c50f9a1be43bc85670d2609bc54c42738d722b0c88d8abc841f171437c4049823603f4107800315220b3c35c8a5f151609cc474831d093e1714289860700920f4410f427395220b3c35c852114722a22107c0fd0da241bc548867114e22a440878a8d11d21ae405a831722122a2208dc0fd0aaa1ae408d898115220094544411b859e1ae4107811b04e623e483785210006156c55e838d095e446c5614273859e10942aa812f00061b446c3810f0abe2b0c2028ac7148e125455e840f0bb632ec81d837682370b3c2aa86b901521b448378d87021e157c24a86730a26171413988f311ea046c47842738b8a033435c8273156e2ae420788fc84e71ae4012420f859e1ae44c8867304e6000c368906f021e083c45e4273932219cc16786b90612337c3e6842704e622f2107c20f131909ce06586b90ce60c2466f87cd0ace1de42898387043e09bc533918d0c02262c4be840d04e5109e2b3877913220b3c290855b04de12bc4c5420f8d36262207ec0fd041d09be207849f0c0e428c77d40fd81fa09bc3ad826f025e000c14086d11e1d09be23d826f0a3226344c882cf084a32bc4bf8671059e1ae486f898884df11ec4c8867101fa22f4167854f0d7233e42ad8003063a337c3e6856720d2260c34c810d0762230485d40fd8d7241bc001847b059e03f44bf8991062619c42898cdf0f9a159c8348983021a3f9423480af131a217c4c440fda0de2c9413780fc85e7061475d426f8a4241bc001838d01aa09bc1fa80fa84df0b3c2128cbb08e6176c24a80d50a42153c35c80af018602a42028ac7157a0ffc1b88ca11efe1034170850081fb0b3c2128cbb01aa148435c87c901fa0404057803b01522b1c8a48abc841f083c2aa85cf04de3fac47c906f164a11cc3048003050a176c65d84af04e21864774426f84de000c83786db0eb622f2137c5550b9e0e2c1e286b91fd60b3c05482f3164a11cc1a58cbb092a09ba179c8bd0256297c24f88f2841f0bcc1078525059e15542e7838b0d72182410f42f3841e15542e780030da2038c35c82cf021e19241798a9f158e2a0405a870d0fca3f4c5908abc85e7043c17986710d7225fc4c68983062e1a0c69490e085e719c408782cf0aaa1ae40648025084e02bc53c82f31571109e35c81152286151408586a7201e2f2453c42f38cc60c5c213420f81ba3f8c2aa85cf041e125430486b9059e157c24f86d100060e2c10f8a5f1585087e338831d246226ca107c0670aaa173c30486b9059e0d240f682f300061b441d6855f090e3e2c7588397041e087c54f8ef51cae17142d58fa885e70b3c35c838b02562a7c3498a5f05e62b0a095c38b0255281687b870691fb12dc47e470781960a2438348418cc619cc1818a048f2f0cac554470b8cea2e1221fc77108e10b3e7f582ce882f01e41dd434d81a20d32167c417059e105c420843f195a261a21fc3c5156a1ae402544179fd62ab47f58ab50aaa1ae401289870ce223bc21f800314be2abc53b870b0b9e09c41c58a670f2e1f9c3f480670f321f047f18b3316de105c06e865b0bf23f2c1dd470b9fd623bc35c908908f62a549008a86848f091c1228b32887f10fc385475b8aaa1ae4478802511f11c2e47785550d722ad43858987004a2ab2385cab510821ae436d8a61150e2a5406584cb14ed1ae635e86c50d721d6c35d8003200232e42ae84ef156a208c54f8693092a155452f8fb515862af42e78a190db62a4235cc991157a1aec3ad86c500064004273854f0d7242c41f68a9f06f2041c36280030d721d6c392906f11f203242aa86bb1b0e0a04561870b0b9d3306545830f11e532e63ad86bb0abd32be4c885c5130d108e820842296ab0eac0b14b4599e6336c0c18cc8965b0e741c98a62964f04c447a4b23874a0fb256dce43033638e2501ce3b1a9e088472e486f94fe21bc47348c1897e12e429f91d290df04c44bf486b81ea3f7c2294869826a000a42dc13111d11e0e5018b348eaf3f9459a83c28d731d6c35d86b90eae27fc19b474f807e3c2a1bbc34b07fe3d6c1bb874f0e261e0c01f813a8f070ffc04a8d248edf40cc397d03d0d591ae635e86bb0e5e000c3b788f913fe1ae23b7c7570e5e038c19d472f8d760cac47c872f159204c43b7472f86561cbc6c38ac28e5f23e454086070aba043c55a8ac70e5e2af23b7c6db13211d5e35d87570ca61d6e35e86c315911d5e36280028e5f02d41da449d8e5e1274818472f9566126455646b98d821b1c5644653821e00f2292c12f1321130e11080231fee01ac240c6f50e4d07a6031822908ee1cbc0f442ab803e00542c5842f0eb62eba05ec7570b99027e2618019013e194c15580bc88ff01cc00840b386d602ca179c40f05e50ed63c18b2081031b2c012407f81022cd403f887121990bce307909c80ff0bcc59a807f10d2433203fc07f0a462cd4068855300b643348c8857d10c6472c36d80e080ff) (ReplayFast.packedGroup 6 0x7d403c861705a23c8419a8c7885a315ec2be85770ae20d1a0afc15b1132145c35986f710ee0c3c35a888f081e134c065857b0afa15dc2b8860b10a601e413f861704ba057c16883478d7622bc77f42d1861e032c33985171e420b446288347193d185e1bc86930d7a1be2305c89910ee19cc0ad857b0aee0034105817f0c2e182c269888f1d4e394c654840f093e08843c786668def1acc44c833d02b615ec2bb86f7084a134c382847b10a607d430b860b1d4e077c001470590221af405446fb820e219237bc8990a2e223c35ac15b1f36225c25088990d7a1a4c3038efb0fd61cac87788908d6722640ad83f707f217042e2888f1f36017444b86bd08a6128428d88952156218a358c0a910211a6e2828fd48b9f1b6c383887c882f2dd420b8fe28b6b2e242c88cab053d16465c482b1053d12ee1c082a888730ffc28583b50eea03a421c42a98d26181c35a415b8b2216d43e684bb05521ffc0ad889307ee22cc18e86710a2e1a1c32d919d11561a0c43645b582b6224c2b385b5102e044444390691165044634c81108b6b0aa43ff815b025e224a2c8c2a90ffe056c4498135115912ee0ad86c511250aa60ad88930552205c25d88ad13fe1aec02588b289b704341de42a9897622b4290854f01a2472c26d887918be3f8c17082a889b712ec456852101a2153c16385bc8977056c44984db116619c425d83f721f222ac0ad889320722de41bc868f10da1acc18988dc89b704cc40b44bb82b61b3c44941118aa6044425d415b82b61a645bc84da8a8b153c8c4443f811a3f8a0adc86d110e056c455843f0a8a21e221fc8b3087e1aec35f810f1159056e007857d052a221c45985710982198c3eb854510f20c0c1448f01007a20b40ad8de9028e21122a2c6db09b70b1440b446987ee43e221fc3f70726151487c87fe881b12548c2889c86e70ad42c843119fae148c831430b88b61e5421f40db81b60ebc188830b22e10d866bf803c86170c4435d855d021e297c18583ad075e33e428186bd15d62c1c5868b13162e032c33a840f214212dc6bc43118616036c1d483ad075e0c4456e8af50cea33e457b851f0a322bbc579869b15e10c4618580db075a0ebc1bc831115d2151456c431194be1a4c18583ad075e186418883af0c320eb45758b13128633e43688cb30a06147c85c840f160d0c461bc8fa10fce1fa43cc877f0da215741b0831115c627f4580436195ca27f458143118a2e181c8508ae1061e1e1c7a5865314190c2e06d830b07520ebc47f890b14be241c67c86d1121a147c2af89030d7a241424a876881b70c2c1d7836111f61fcc1d488ff06220eb406d8b3501fa0dcc65f890511621bec24c890686c30c441d483af0a221b0c1b08acd20261fac569872b21f50d861d783a906221b0c1bc86750a8a21440398b351afe02bc57985490fa22bda06dc28301b50c4636183ad075e2bac18583ad075e0ea456e869306f219c47d087e70f3201cc4278361159627dc6bf8ae6861703441d683af06f20c2c575884f1fc647f47fe870500ce2b94570852f15d10c2e185832f01b50c2e3a990cd219e036a154c5210f8e11ca0bbcccb031a36b206dc0db075e03f42b8882102b20ebc1d48851001e15f41548b731099036e5b88675058e0ebc039817702120ea407e855301b623fc504830b166a07b483a8155159a474c46080af06e62bc4579908f01461534145879d0b6a0c44816801686230a1c20582a517662bda06dcb35021201cc83a81550d260b1c1d78177075203f41b980db03da47f41888a0711f62b5c5698ad50616153422d908f0516103401f8ad11fd6431c56c440d866e2d12188c36d0512378473781f705163aca167c55300f2422489b8fb505020b3c29f84ef09fe28dc2b985bb03e6098a167c07921120a04139c25d0fa6099208dc1d321d6077207ec11b000603f436d8b35188609cc18882cf09fa034406d80490aee15ec1fd88490c2a20d423442cf8cea1ae47f191fd00ce103416780e309b61bdc4218b70859f012435c8469059e1bdc560431180922a3c41b8b71214a47f4234427386f22cb45ba883701b5046e08d837907020e2c07e8cb114c5046e07e8311023609cc2e78693059e152c25386b1026a23a2358ca690a1e144447c45cf826a23aa234c0fd08d2103454144698d260b3c2a58469175a23ca234c4a70d261ae4288846921de2a2c3cf83778c0e1ac2167c6b914f223c42a28a8884e703f423d80dd1fc647f40338377059e09ca08dc0fd078a03447f1903923fa019c03c83bb058e173c08d8671152e2a645c28a628b9f2af41678ac2862303f40248849153a29fc1888b7111ed0c461b486b90a8a0c44547847b0b9e20fc828870c8e0f0e4c2a2c675140a404a292c39d11ad136e4228b7111e511a635c90130fd61cac3f38751072619d4288870714f6487c53c440d81fa012454e883d152e2a645b888eb081a0de46588b2c881b19d435c88d7081a298a213c3fb00211036621886886ef04d447842cf8d72126416787790efe1e7c3f490ef09b6235c359869314c50b3e22d84990a961ae4856847d0c1e136426f873f14c5046e35c86931f421fac395850f02362a2442180dd0db63f8c8fe800300ce2adc2978135155a3ff4478411b8d7243bc24c84a302362a2c4228aaf0db63ff40018273826a23ca08dc07323fa)) (q (ReplayFast.packedGroup 6 0x3ae1ea80ea88db061425c846d0972164c2c68c4b22ee315a236c46d029a006c62591770bc316f462245c1897e0a4a2dec20903fa315a2dac4e7245916b611680408b1f11dc8ac87270dea01b22b2c56b0ada18521acc4b90a8d0ade2d68359056e35b415a8d9e853f159414f8b888acb31bc2da43598b5a0adc15682b11ae50d5e1ac835689ff10cc69542e389fe0b8a2a2c37b0d11138600a84e088bb0e4422e45358d9214d21c3c6bd070d0d4e207835281ff006c07f448784b6121a04fc58f013d014e029875e8a5f162c5d745098a961a6a0d2c1fb03490dce0ce837280af037c02b4123824601821d4d12f00c1092e125903f0ae645321c3c49b0ed10d4e283835286a3144c39043138d920d42179c54d21d10b9e28487d480af015c50f42e1871a0b9a10fc5b9037a2d545ff413d86560fa207fc59301fe04f20f1d1771ade2a4a0d2c21100c617820c5c18b034a374c0c78e1a834b06240c18ede8317394471e819b1b5d057e0d2815f16b6062c0c98dd4834b069456d8197033e38fa0d2cdab1b5206946d8415f83060624179415b8b1a4512075c0eb064104461d4807b124103c65b080a8811f0094453406180c2057c35e82c5015101860af808f00c204443fc82e111020c740f18b790d1e145c0ad83f707f21b0418984ef018e037443a90f3070e159405786070df21f9c10f85c10e0603c4441431383c6018418981111116057c04787f905c2220418e86c116f21a3c5ba83791f421f9c3cc83f70a2e19c4343865b233a2224341885c85c3078c03083130222103444541118222078a047c1e30222078c1898061111615dc06885530a42472c2be867b0ab6042406885530a42472c093812505c2023c86244bb8efa1f9c137431383c60c4c08880610a8a057c0ad86710db6310c43a88510a4a2212189c1e300c20444440867700c2078c088888102be056c06890391fc60de403383130a5e220a189c15f09760c4a2a2c6bf02bd11ae2358810861f04d440841e383c6056c2bd815f0d7a018440785770c26181c2de41e38a8a078c3a986d283c70184407810d02b6151440d84a102be1af42bb85710fde1a1436986070d32462418783a510160d8c18b90ab18fe20641f382d70652078c2ea8805207a304a187d1890fde0434007800d0bf60c3c63f83e30ec63f9463b81e28d0b15ec2bb86128a8b01842a2880e8cef04d43fc4667874e37c22deccb5231111ae09a87ee887f06940cf8cc6869b17247f6415f80c2223421f815f08d622e41a6881d02661d4c44c44d3826622620afc15f117211ae03085451119057e0ad8061111a10fc42c88a908d62074099815e88d7426c44c83490e1621fa21fc061111a151445c880300c2223409881111039057e162889880c315f42b880610af615dc2698eff1172057c21f881d0d26056c36d8c4310fe2164454839308d5134e030815f087e103440e44cd8c0e3dca234c6710a1e1a4c35f9204887f0b140af406182be0b14030440b9d0a398c1018dbe80c3057c2058061081b1b4467c855f09de10fa030c15f08164374368855d09a6291c368855d1026171483787ef001a2014030803f0d7a34da205c15b0816206c364850f0d26181c77d87eb0e56487c40a440b881a057c36d840b066e20240af440b82be1e0c2058b7907ee1cb4351833d001e15c40068283101245b4050815d01fa0db4143440b82be0cf4234840b007a2022205c28309de15ec5ba83af03ea003c2be86db052e15c45bc90f31012133407e80a10bfe057420587df054a0a1a234c6db066e2022206c75302bf057c2de8469081a056c7cd866681e342cc07846678d96229c24d90690c0e1fa43e086771f362122206c66708d2057c36685bd02b602a418986b30942143c36690ef0d690c4e28786cd07ee43e402d840d2322170435883130dee1e8c3cc86850d16198c339887a8def43bc89588a48d6301fc405466788d2057c36685bd02b604d409984bb0fde11ec34983810fe611ac3fe44bb8a46180c412446982be199c0ad85bd08d212ea333cf9b0b7911a62348f9b1171185e800869f16f116f60af86170cce1ac445c846988d216f2358c66707ee43e40af861709a61bdc72c86b08def056c42a850f0d66487c35ac1350ff91ace406879e8ccf185c0af86670d96185c6da84b302b615ec2bb86130da6181c7d146b18afa15c42bd85771dfe056c30986d30c0e3ea2333c15b097722e436784a1116e44ac3cf85670975185e0af86670c2e056a333c15b009209dc36590690c0e1fa43e086671136126c8e44667893e1e1230bc8a10d8a12ec3f4877f214222a2305c803025e20722dec13510050d1e7478ed103f63dda168c079219502ce1be80b282bf226435e815b11320b4444b87050ce21a4c2a7815f068e20940688521111e22442de840f092e116c23d90b70c1e214a1a3c15b11320b4444b815f105615ec2bb8571001a1fec7cd85d50c26171c303888f00c200fc69a42d19132056c8c184a10d620b442a5889085a3226433886932306143c3f08393072e21dc23d885282bf056c0af87fb068e0b442bd88990d7a225c287805907ee15dc30986b50c0e134c536888e868f1b4c168c8990a9e148459289ff0d7602a440880d10b79057e44c870511321bdc43b830f019619cc19e86b30a2e038c0ad857b0d6a134c447840f02be) (ReplayFast.packedGroup 6 0x7bc354453b8a7637b473a81f71d7114ee29d8e5b040636da29dc1fd03f2372a285c6950cd61a9a24ec49d15822adc2518aae89e7369c6d481f91b5913862708e3503ee38ea270c20303fa38ca0f4c5e303d10f5e1eb921b072e267a25ec025157511be10b8e348857234c511813112d10f5e90d89c687a712941ff846e878f16d467c434f8d26077c1cb834f21c10e467ee8390872b2a6c1cc898c87234014396438f8bce414a1c1c1a31be90bce22d82f286f724b40f94367814207721afc6bd0f7d0d562ba905886770d7c83b83648643143c36c42b59e4637f419082b505663d5481b8d9886433c8c6fe829b1e090c0658a896685ef1af43618a5c85bb149c87e42c993f2191a14bc37b0a8a0a5c1c7839b13790a5e49389b4845b0104116915a852b0a5436486cf15fd0a5657e86cb16310956553855a84a71bfc21585050a16258a11fc2870d7108f63f181cf1341087e15b9003053d073e1c883951595065e0cb8cdc8397171c7b841b981aa23920cbc1971c9106d611082291c99065e0d08dac830b12fc1c14175916a01820b3c05904fe07720a6c3b70149049e25781b881db181c55f4091831e0242023c2dd04aa302a00dcc450a7e14f425e84bf024e0d941b3829305aa0e940238c3b0036305480a8c57029a011c61d8c4107a612e425f8bfd0296031460880ed055e244a0a5c4f509ce0402093c4bd097e0a54093801b182a13cc27a814b05ee059c0b1c1b12031052e00d8c15202a315c023814b1875049e25e84bf052a30fc622801b182a12e409382a52282316a093c4bd097e0a5461f801b182a405462b80471876049c620814b829604b60e39018824f058c5fe801b182a011c61d81a3024e40640964127988a011c61d801b182a405462b820702ce06c461982c9024d059e0238c3b0036305480a814b18ad058e0238c3b0036305480a8c57029b307c0a5c63718a504b6629803b0036305427884e72012312c22984331435049e14c8a70808f006c60a9005024e006c60a8c5b025a06040d581bf038630cc6208c530b0a19fc7ee8c530b5e2ff401084f109ce312c2298015086617343d887b3206a1bac0b3804706022d2a096c01b02aa3052093c01b0a623052048c5af02c901a610c8a208037006c04884e7012e156a00dc01b00d21b4a08dc187145903ae21984e08037006c32d853d0d4d01a600d865b012201a4620853d07ce1a9a00dcc5b0036167425e84b90cdd006e2f08c5b012201a462086b918ba0f9c62b858d097a12e433785970b46012462980eb1896006c629809100d2310435c8c5d07ce000c27884e706963eb40e581b30e3a2ff42298c330dd610cc0108ab3026a011a075c069188214fc0c081a1067620c45fe409198760244629819b188a080c25c806918820d2c01e83d90005024662282030d7231740348c41097202446198183069600f402486d2812331141018069188214fc29e81bb069606645fe8bff05ba0b5c6248365187e0a8419f8a7280d303ac6198185188a01a461d83d30406065c09380910e361c5c3a4873504f6082c0968c0d04363124001834b043e2ff4077811a825b16e46228c3b07a6094c81f82c7037a0c840778bfc812301a461d8197188a080c0c2814b029a02442c68c56824f01a461d8c53024e18dc62b412780d230ec0cb8185188a080c6298589029a1c5c39a83d301d630cc13d862b04160d5462c40918972006c8bb8c4a80d301a429d84f11fcd01a60348c59025a1862034c0eb186601a42d58c53012218a46264069836a05d40938601025a31140758c330a7613c46068493039e314c2dc816317fa067403441cf89e214ec3008493181a06d40ba8127025a31140cf806987aa01a20dac18501d630cc0c081b5036e2ff462980130f6a1c7431486eb189a0244606801f22a905d60ba8127025a06140758c330a7e14f41f28c4906ca047460685ab18a6067c1418117162a281a0bac1270c0204b40758c3305f614ec27884f509ce31743578c49039e05d40db85ab043e30342498bfd0202067407788d082eb05d462e41278c0214ec278823d024e1824303812d188a0f5457d41cf825a31140758c3307ae073c11f85b9036e058c5fe819d1416183c51e423f98a61a043cd8afe839f18040758c330a7613c424985ab02eb189c6294127824e3124096860909ce0f948008c5d0d86073a093c601025a14fc29e84f506f20d940938175072e267429d84f1047b124c048848a82eb18244cb412d81d630cc29f853d0a7613c427a8241047e08f42498c0d189204b41b28175023a17044e1417581d630cc11e823f1892303408e80eb186612f429f853d047a0d9425f8c4518920cfc61f829702ea0f1c13e84f5047e04b4278853b0482124c2e089751316067c2de806518a517060758c330482181c62c43c7988a03ac619823d18920f1c29f84f5047e04b460684f10a7609042498c59023a181c4e7437589ea139c049810082372ff40098c3b032e061417d814503ba170462b8375040a1c7408d86eb003a01022e0c0eb186616e40098185097245dc2ca8c4b0b26054438e86eb21c6000208dc19705f605140a5871b0e2e1d2439a832104f60b1c105811a88db007c02240eb81d606161568c4481d703ac1648c3f097a0b1c2e040eb988a11b438d8749030a12e425f83d501d60c8460880e30189))) (q (q (ReplayFast.packedGroup 6 0x9e45478a9d0cea404c3f387510f1e0b4c208841302ca1204038430585f60c1413f8ec0869f2dec5d08707169107ae4008d7f080a07ac7b04291978a225c5de8d7f080a0a42123c24709250c6e1dd8f570d5e0e7457e42a998860aa4183c6191ef218243ad42a9988601ec09190a523f9090e58f895083d7255c0f5894e83971efc1ad40998396026412182a9063604bc183431b81521e0a154c31b2002043c2ae82a90a0610247b0836907d60c741a743eb93ce1a144f643698d1227121a7c38120d21a4c37c87e70b8a1e644ed8683134d0c6e087868c860f02a43c242a9821e1574204879685231ac45e742438486232c4e989c713de0e04834831d0fda1d748d2898e848702a44ea40998486072c04c82a90aba400428c84051ec2361c37b86190bb63de47b88369070a00941ff8609160d02662ae90010a3210147b08b6705223cbc392879101de026468c42a985021c943ba8ed0852340042ae865308961dfa121c1cb04860a4414083ef07e20eac1548963176a2e343838b5e855300945d4895717021c1c61e80a10b8e294a148c8cb138e0a444dc83eb12f226bc390898e85231c1c4d7424384860a440128ba9161619c4083834f1575090e4e3899f03de482c4c741cb93fe072a055c0ab0a8d072e0e5876f060e28d40548f5717a62fcc5da88b9020e2b2488c85fd04ee2fe47bb8ed1055209fc122824317ee29748e28c1d1ee217245f343078ede274c4e389ef070241a43f6875d131e09dc8d28ed1063609fc4bc41cb839641bc183802517522aec5a88671020e1a4c1cc89f1069e3d5c5c083ab16150c1e5da829116be041c1cc847b1eae0eac5c6429183de0c1c74741cba0de27944c785fd1eee1e6c6808fc503960fc419589af138e26e41488718839727bc13e8065039625e2183cbb5060e2c623cdc99f138e263c0f0920a8f2f3d843c8c8c711920ffc462468d8aba101434647858aba043c2028f6112a225641ff89608f07157408784051ec22efc5e383ff17a11a363468f608eff17747b84775a1ba00f42ae90010abe112c7b885dd070a00941ad81a70336063c68c8e0b035e393a370cb1d0dc11dbe1df83d71ead1a364e889cc85531a4c34687e505511da68098a91240626023afcfcb0d563954143475b8c0e2c423a9c1dd11aa0a1a3a3c2751ba91cb6702829b1e191c863b792068e371a7c8ce439d872e0e745b4412b8ce2181c38d840f02551c6e33885c50976103c542470b87c60f9475c470580c201ec09147038cfe3b22220c4410ba509be24f85c504dd193632d921084df181c32687bb0ef2159c137447b8d2611ea37fc3231e3d0b3e1d782ce8b230bec2c842e389ea0b8a37bd0dd148d14be00a852e898f043426346d981ee21aa23dc3930f2100260718008859f11ec16744c380c6130a05ac0b50fa1012e1e2804a88ab122422a46cf82d609fc0eb40a587f20fec052430783be2b22182c30706091b360fa823e8d6b12845a64319891a0182183c307063228aa359c0611a611ac61ff8f608d5f0e2c1c08af48d3701ec3e1468b8492074a069c0d3009a0402344c9bf07fe2702343c7a913510ede1db8c068d0b0ffc4ef4371881e125c1b8452d8b3e1142295cd4f0e8e3972182c92b060a2382292c19d1b990d3624f834c89bb40d409f44d1830638021b4c6070c122c3a073c4dd01ce337a1b1c6750a490c262a0854306c50af62a086a684e33ca41028dec829b2b1c546830314f903960ec848a81ab0abc15e8aa0814b124c030405f814a03544f1805f12aa22945b8405f81aa278c36d8b7f169e05345d3805f17de1b0c38340d581aa09c45bf814d174e017c5f781b9169e2f5c361850d01ca2fc2138c0cd029a2e9c02f8bef169e1b0c2658bf0829b0294452814d14c2278a0a6c0d517e22d3c0a683a523d60cac0dc8a510cce176c18a8b0907421354798414d821a1a647f28b4f0f0226dc82d8363188e0a7c4968bdc81ab017c06a8bee814b2f0c02f8bef014a278c4528b71026a255206ac13112a9017e06a89e3014a2f0c368805f12aa03246c3855d17d240045f88bd70c0e127c20785030ce21af425d878f025714b429540d597e2035402f8955062e2d3a06ac6bd0ce2035202fd06f1786017c5bf80a513c613445f883090d7619d406aca5f1fd62fa45eb909f097502965328bf080bf017c4aa8bf10d82145c18e812f13c611ec7f5834916122f5c5d385c50fb1017e1e2805f13c6148480086bb0d09017e45283490d0e2e9c5e1836900be0bec1968bf114a2134435d905c80bf22943438bc30a420354052814d06f22c242ad8bf1092a04ac13887af17ae171c02f8a508d0f14843d5879686d30da45a7468581522fc2211c49f063e24dc1a642ef98fa0d5a176c2ed05de108a295c52b216d0aa61cc82a8869b145401f834c8d03346470581a11ee1183e5cb86bf1731168e2e586730ba115d66b382bd1bb5102e20585a303fa15d22d1c5a31c0117ee19790ce8807016c29190930cd2100a2f1d0150bc3401435645cd83fa39822e0ccf503fa338a2decd8103ee35ea2d5ce8b043a352a2d1c40b03f2374a2bace8503ee3b1a245d21709163014768448b9c6207e46ee432387f20fec2458060850f0a1c191857503f2081c6e145759bae08046d94323850e0c8c10491d08a8b1bf472a86a88a7f07141f841ef83c2) (ReplayFast.packedGroup 6 0x74418d819483a30c1c1b441a582460a04526412381ae07440ec804f02460aa40d241d1814a013c20881d106450a562dd85e70482185213ec5bb04ae1852052c04f01ae02940db828304fe025c0ec827d052a0c6e18d83070c4e3d9a13ec27d01490d8667281f719950d5635f8bbe814b035c02780a502460aa40ec81a5834a45ca154c5e70b7615941aa857e814b293402781d1014a05b41b083f083a3013c12b83ef149904a60858546809f11b452682a9071e14fc52682a908da07440ea838f0252035c01e87410ae2013c6bf41d1871e11b452681d105510e3e23682a90252035c1c7901503ad0e3e2f3838f0b66184c16f88d488db04a4154827d949a09f42e180d688971af43618b5e88733d8c68884331eb1109e21386450c7e3b22213cec70c823d8a06ed12101b90aa606b812920fe0bdc21390330551109e52685e705023f1430a44178212136a18cc3f907f60c62209c5ed082504a606b81290bda1bf4209c5ff0b3a1d321a2c6c314450c8e1918ecd0c4e3b22191c62f0c823dba0dac6bd12c504a606b9015025229340da841307e20ca404481d7007a142c07080d7011a0c8c35c8fc51afe305c46a802f0689104e106826122e506d6094828304fe06d414a43078c7e18b47b741b5811606d20caca130d922852094c2f7032a04a404a83070c5a1914766419581ae47140498194860f3b1c2688e4685530aa471d8eb71d9104a618381291c7510462dc8c70834b0694295416582ca373467a81a11d91100600a858b042e11b437286eb0ec21ce420085fd04f507460e883f0805b1bbc3714029805200b2106c20d14050c1e09483071b99102632a8cf102290fae73a8f2903fe37b206bc409000e035c3548697012e10441f585b318e209f430a43eb87d618e431f8f6c882310447b386211ec9104631686391ee51026526800687d73d943198f628777381c0ff8e8a873b0e747ad84351a1d0e76216842f1a25088e1118f6c86d33d8c70081a11a210d3e6658d1503fe339214ec29b1bc20a746b6429b85360acc6c2423f847e3d9218dcf6f1d0e08a46ac41979d0237f40ff8f50832b06540cb42d3a04605e20f5c1eb1c95088e70181ff1d0d06561118189032a332a148cd4103fe352a111ce031a26061c72441b5836a393471a82291a9106d614881b504463572148ce8b045e352a121cdff03fe3a0a11fce8503fe38020f5cdad03fe38d206bc1eb000e035c11f872f047e1aa434a86ad1d960b4c3198ec8847f293411f824305210c1e0c38cf485970b2c7e384d68523462c11f85f30d9907ae06b800703d61cbc35686a90d2a07ac1698290860b07ec73a42d38b4a17bc2d981c70392318c3098fc707ee12ac1f88a4c83d707ac872829083d7462c11f86a90bde1b3412886950d5a0fbc0f542a98552060c0c78e02855336b40cd8e48854f3c2470082a71b350a4631d86411ed909e68528fe2841b09e46a5820d1a9109e6108846e848709441f74213886611b20f5c66f021e29320d2c5ab042608446ae4177840a3db20b2c1651996069c701416583360664689412982ee06640c18cdc824b08642d840ff884a10bc3ed8f5c81af001c06b8ecb0c423b3206bc63b0c5e3dca039c0f50f95001e039800701ae024c07f40d781fe02547b58ed101ae1ca409240d79ed6035c76841258c863dc207fd01501fe34647058013024a3dac0948f710d0210d42c4808b1abe007c02286e50ec23efc7b0859f0e8218a47bc4129824a3dac68c8e0b002603fc64d8c9d0b2a1d0400b90831ef20c8c2f5902d1d1e042c0898da101d2022c0088d5f091e007423b822900c6448403684250de21b9c0214125812e03fe80a81251ee203fc7b586431da1049607f8ed10b2a3dac3a080d681ff3464768808d1abe03fc7b881290b3e1d0409241299c16346400f8ed10332004c7b08bb108da1e4c371848b206a02443158e4f049a3de207fce0b1da2165422185ff0e823d842f68f790b263a3c2458d1f1e81035e3188f78800f001c0498f771da2001c04a80fe800f001c09480d70302055206bd01d1a323ddc06b809702b711441fb85a70a3648846bf40d7812e022c7b58d5f003e035a094c00702520d1c0a9d18b0a89035e80d80d71ec2005489e852e82533b447bb81290c6e3dc2094c12d07e23b0400140079a32001c7058ed103323ddc102815b02521c5480b81531d1e06940468d5e82a73b44102819902b61c5c39a871d0dd6004c039808d1abe007c020813504f618941058fff1ef104a67688f7701ff18f47b540079eee382c00381ff1d1e03fc11d8f790c463dda003c00701ff025c7b540079c1634640038f6101fe060434081870b32411c72740ff9a32004c0ad871d0dd603fc2cc86351ee103fe68c8407084a011400f808b1abd001e705858d1a32004c21784670a5e03fc83881810d02061c0ce871d1c9e3cbc31181530b723de41208c3905ae001c3b241258c563de206bc435085e3dc43ed8f6080e701cc64d8c9d2161034612188c48133181c21c40738132042403990010abe13bc046812480e7026408482a901a2018403980d7142e105a06ed12317be12945f540d7876e0c1a068c09900e647f403d84fd01ae109c246809900f6042409483791abe47f406e80d1018e01cc23a82a9022e3264256831b04160a440f5834f0a2a0c1404b8ed104ee)) (q (ReplayFast.packedGroup 6 0x4f41788a7705e204f406a836311dd035609e82f10092152435c80d5015e17ec1a58ab5062a19c433183df094e2ab206ac2f1027a2ad4178811f022204f402486b90a6a03541a591eb15290bc617881b902210bc608f804902620bc408f81110092130435c88e701aa192447540d58ce2141434981070732480c3f287e70e963f4c3cc845f13ee0354555436386c6047a178c3f5023f044436d813d130e06e445e86b913222624338921312fd0446178839502221e847e987730f3e159c1c98675009214142a486b901fa3f9405784c90cb63f2c2fc811f1312129c3dc89350eee11c44be85891315047e2b387090cea012428284b70d7203341cf84470f1a1adc2998601023e019c23c8c1d126a2ada1cac1110f461e641c9813d0d722ad41738a7682231ae40248395026244ac178850521f612844c48111156d0e5609e83950d720124895850521f6128455684c10bca2ada1cac6b9009244ac25388f087270bc454480490a0a1ae487d84a70f3e159c7f283a7015e27ec53842f185e204f4543839301fa26021c9ca830d2601242828549096e1ae41ca8c1b020e0e4c2ab91ed0f3e138c384879512be047c22c88ed15150e4e24a837c85e30bc409e8a95107a012435c80fd130604c447591f714e602bc4208a9e85e319d409e80490a0a152435c83930e7e129c25080fd156e01242608aad131204c42f288f0851b01ec0a0413d851a01242a486b918121e7c2b384c101fa0bc44c883a7086e2a7c386813114de23e41d5813c886f31cc32443a781fa264435c8a910ed21ee42238a9f14de1a3c0868fe5074e10da178c0490a921ae4134828305020d2c26b860914dd0a3602485490d7230243d287c10ce20ddc17d80fd087637c41f4826905e21824146443b8092152435c8c090f461e64338837705f60bac32e86610cb61e7c2b384a9078a14141bc8a1d21ce1cfc2df868f0d22119430286ab0756199c23685f915061cdc189878704f50fd689a8048872b216c0244363826201260248ac901fa263c35c84bc86a31a643c0414d9bde0aec79b40ed81da012456240ed81da03f44c640ed958e045c0a680ed073e0e541d08a8d14d60a046398b26829b1ae405440ed8d7202a40768351151903b609888f50ce2143c2aa81b9029a18b424e80ec829b0cac0a6435186a22634316805f02620e7c33a88f506c62afc24c80ed0a1e2b1a076c6b901da16fa1b1c62d00be1ae40a685e505f60cbc5588ac70696128c2d1435180be211c35c8c430db609e45358a8d00f60d8c55f414d958e211c8fa805f15621ae41a8834b029a17ea1a8c457108e47d455885cb0a26017c35c80f900760fd456284a321de1e8c3cc90450876137c1a88a7c88af211c8fa8ab100be1ae40a6d0cd131a00942518a7d0a1a211c35c861b069617ec05f862d0aae1e8c3cc8759151a053433984568c371ae418a85cb0c5a186a341c2690d061a12232c0db051b119414646ad840e07ec7438e8d0cfe39d2346c34703f2081c757468998621a2471782011b8d1a260fe82091d5d18a659b8b3b02562d02268c4d11dbe3b9c3118ee889a3134431a86291ddd13462688ee08d0b212c318863d1f491a0e31586431f3d1a061008d3a872f09b430481df0e1a0e5c467465385d623ba322c1ed050d09c61388eb88b37166c7fa463b8372266a2ddcb5f16ca26ba18cc4a90b750abe24d83190c0e1eec323429b80fa1aca14cc0b105360abc14c8d688a571b0c29545d18a9202d22ddc6710a1e174429386f8861b04341b242ff861a0c5417f89ba861b268418689b083eb1b840fa45998c6a3b2227ece291e86067469b410189d613f4080453f8b3216ec29f4639a21e1fba316c54b0a92017a2ddc7070b7518862a5861b8ce217422f7c9af16be16ac5a845bb93722e345c085ab8d7a00922ccc58b0b1b2ed45b189c68b171af45da40cb97062f6c5f680cb0cea17243a7458988b2469a279c18109e51076175897083cf1234247841d03cd06d636181b48a7f258c55288ca8397072c4bc452b8d7a27ba285ccc3144a17245a544f38b96186a270c9a30e1a264a26dc5230bb5135e60484a90b922d1a268c61f1dc512ae2a2848a879f129c250895286ef12a440f431989360dda091c6bd02450bf628383ce85e31b2417841418632050202ac05505f904a625f812885370ab414d40df81be20ca137c6bd04dd0b8e27c82e288070254044831904f10df68c28402846713842794047808e3b42082c6bb008d02ce0ef869306fa09ac304870d0fca1fa43a58731016608cc0828a7488df04bc4f2446d907620e43d644278266109a174c38105d110e64638133127d109e09a88c2882309b413a8a0a873b14148b0438f8d8a251a1c3c2ed04c10da635e8bbe834b457c0d2434da08a0d3216ec3170c0e1af416e4323a2ca098a16ec5170ce202d433182dc8637251c49f893d12820e1c49742fd92460bf2183ca43015225ba174c399072e2662170c56d19090aa64b78399145d0a565e380a91399069617081a4832b065446641d18dba337a0d2d147136906561cc893a82470e0417440ad815a156a052cf911c2e07fc74b404f803e07a2003c007008f0294045804f0246029452683f1008e0fba091ca4d014a023402783f10376109a06bc39d0871029606b804f014a048c0d28295012e024c84281d92066) (ReplayFast.packedGroup 6 0xcac0c082d304923714167824b014a142c2ee8147023a34f40d38cb6814b00340af879d065606040b48003013a47dc36c875e813b00640af832b019e1bf200cc15f065606040018155182e059c8e2801902d202940b2809d1a023f1404282e302fa051c0058c190cf60a4c2808dc901ee0a8c6b340a5865606047e28c34813b42340d3819b02ca016e0fc8cc48033000c0c0815502ce47148468233031e06040af8155000608cc7f081670656038c846879d03123adc02d80f5014a02246d98a931ace0a6469e8dd1054600642ce802300c60fcc6e4907d0caa027433784c10175057e0c0815502bd064e75e81931dcd0a761008e608327064c720415f87d2060414e816717ba15b42b985d502be09240bc83a504610a7604283f10d4a0fa414f82b71a02320a14cc5751b9908c63228002829b0ad40a682b1055a38420c2c19d19d902ae0c280aa845708946db822b046236ac1268df6850f26a40988916841f3094613854683df077c8b941db8116025c05641cf8b6a156a0b8c2990539059e14380028287387471086a51c4500c6006817f006209e2078c00d139100460068010814b016c02c81550a16176c84640858006023c052832f06560554067808505021b0c25580f10dfa07cc334892d0ebd021603f80a506560cbc0aa80cf011e07b404280f10286155404b837d02cd050e1e183ee81e3003404780a500060cbc0aa808507ce1a940a19177238a4234285852300b624a4229408580061b0c04240cf9fca043434c8781188d0296006800300fe023c33480f102ea076c06780a5050617ec02c83e907924794030814b09d205bc0b8810307861d4c0a7d0051f950296047866901e205d40ed80cf014a07b40f8892d1f950296006800302aa023c33480f102ea076c06785db0a16101435d807f050e029413483e506ea024c04b808b0d0e03e43ee90c323ca02fc1e484e909d6131c8da81ef05ea30ac37f9121029e073c7c041efa06e40a480141db800615541f8828303b6462c0f786c30725076e0ec816682eb00348fa4167a02a000c2ed850b089604ae7e88f70819f033c07886a10255053e59589a3159a053c597412b801a0dd4049809701163f1407c91e5022613a427585b5205a118c30a8490819f003400180f103b240547e280cf0cfa2354846850b00b21d4a078c0f10cce0a04334800302560554143837b0ebd04ae00682810bf601641e4816d00c103c600680031be20a0480a8c6d1f8a033c33e88d5211a059c285408f811e01fc2f7408f93fe1aec290906f0ab612bc7f584950c5201fc7e0808f015e03c4063860702562d4c1da8b5c81e33fac4d380f11695031e5a68b59010226aa047c00d0a42156c04a911480c3076c82b81d2801f0db423d400d8ae201840ae800d001e05d48b68003064215ec40485ff010b0a1c1f3868880c302140638061011e0fdc87c9156818f018404783f721f205d419080c7072a200444588710b9e225a063c061018e206c1628896818f01841b18321061e0dfa030c17506c6031c030888b072a2214040880e80c30d8c1a3831d0a2e031c190806107f604bc1a58b790d1e0e543a28381041e227a1cac08f07ee146430b919c8697023c0308c2310350d1e06383c5011e0fdc87c88010a32467430b8346818f0f1404783f721f20d8c1908061072a0d2c09a81090e0a47f41db87f5018e132c3fb4395811e0fdc87c81750ced0d8e04783f706c622e428c919d061e226487c86170c150d8e04783f721f2200c1b1813511310d8e0ba888d072a21fc36d8362872b023c1fb90f910060c84383887286c70b1440e430fa1ba023a123c67f1de1023e0ba806107f615ec00783f90ae200340478003101245b42ff803d02b23f9c143408f82ea02141908061048e179418789ff011e0d8c316808506422074408880f102a204c5948693070247e2187c3a90da5091e0ba808506420ea431c808f06c60c3a042c32100c20fec00783f90ae200340ba8a5f00f61c142498c43010a000c8b687410da6047a042c06107f60fe4042824687170e2c7d04393a2861a221b1c0a909a50d2e1a580a908d50d2e8bf881c811f22e4047881a868f1fec3fe880301021fba190c6bb00c215ec2be85770ae2361c77f4317862e0f641ee8f28862f3b2c1ea8ebc862b08246ee42f19e4637bc0fe8e76823f1a341a38e6d04023bca07ec3db020903b65ca8b8f07fe2e4206ac0d5132e0e3457640d587420e2c4de4049a00a47ea001c0fd009203540988511000603b435c89910ce2047c4bf8989062e152c87d84a706ee27ac3d089870cb61dcc91b8fcb07fa31d208fc04901aa04c44c189910ce2201c00180ed0d7225fc6bf83170e0e26044c4854b094e0ddc234898712b625f206ac11f11e2047c02480d5022e1fc400180ed0972155435c854b10de35fc00584a705e223ac0868fe511f2143c877879f0f421e8c4af87730f3223cc2a890c1083e228c230845908e217e47e5865b0cd619b419086530afe23a433c844485e3012408f80d5094e152c35c839911f204f628791a2823f000c33480ec81ab000c07686690279000e178811f01aa000c024854901fa3f94057897f05f22642178c0fd01aa000c178811f0092141435c899120d21f9c3cc811112fd0bc608f80fd130504f607e88bc823f03540018133009104463388fc881ab)))) (q (q (q (ReplayFast.packedGroup 6 0xc0e8ca864d0f4d0bfe2a284132315097e0f9825e85fb07ec0fb8f51202a37f217bc1ed1cb90bd60868fe50d320d9488181d920d63f2a175c01b05d607e40fb8c2085d731840fe8c188093071c0e281ad007a0bac0248391202a030427584ef029600e403b808d0536186416142eb837e07140e3803d01420ca40d68ffb05d607e41039005202a3ecc0f98e73054a3ab2175c39109de13ac024901502ba03040a58039053602342b284d085a744a42dd42cf859e04c43328dcf04da18ac4cb836d1ea50b3e3328dcf04da24342e2890284a70f8c350830d0d4a1b441f386bb1f8a000c085810902260b3c90a803d22ee40cc03289f5211a16ec285862d05a6125402c8011066e094c4ad85570f3e159c270813105c7234c2e3891e85a708cc22842cf9a0233c200cc155166a0adc00c842a858b189c6ec42c19e5219fc7b642b58402397a156c2b5055a3b9a15ac1f9040e3a92039c073056a080441487031d710ad67358e5b0cfe3992158c20119c50abe4b9813111b50ab61008e6482af045481981570b4a41220f7c1ef02f10a7e0828f7685333d9470082051d8d0a1e2538286851317cc05b400d801a11fa13cc00d20f1020e006808284df003413c4269801a2daa125c00d23c9091e00690c08467003464b4225801a42920dcc00d19fd067e006875881b3003406c419b801a44320c2c00d23fd05f600690c282eb0034839414b801a35fa0a4c00d197d039e00690928197003482540c9801a3f6205bc00d0afd017e05b90dd0292017c28384b7081a3fac2a78059000633e45b386d10dee139c24a84af2162039c4ac8bed13ce29545d580c901961bec58682811e1d039e2e280e7149e254c4f0814b1749039e35e86710b8a103c13784bb04ea1e64822878f01ce236a0a4c0b7000617f4252814902de1f3c3b587bd02ea171417e84df0d7a337c32782fb04d21c920bac0b70292000c2fe816f0ef61dac1ff8507094a016485081750d76361c4ae86f714ae172401f843c82eb0ffc86e8feb080a2d9c36886f7095e176c52b85c91f2505be3b983d2829302dc00185fd029205bc02c90dd12c214540018b670dee12bc52d8bf50b9200fc13a876c82df016486e89610d76361c5fa86f72142296c1a6877c829302dc20690dd0aaa016433886bd004a23245b386f7095e25dc21189e8816f10347f590dd0aaa02dc5f2805f0b56276a05bc40d1fd6153c0018cf916ce1b442738495095e42c405b8be117b62e8c4ef85fd0d26041c0a440b78a9e1b4467c84e72162140c37b840d1fd6016405b8949148a2e6c4eb84d502971af418f882e816f2d9c257840d1fd6155405b85ab13b102de00185fd0a9e1b4467c84e721623fac37b840d0aaa02da0a4c54d096e0c2a05bc6bd004a26fc2ee8693055d01868a789510b92238a02cc019065e016414185fb00c202dc0a4816d010905260068019065e0a0c1f48059029617ec86683c323ca1a6408684e9022f1e0438040b780320cbc14180590bf601840b78085801a0f2200cc08500320d6a042c085001a02dc334801920de045c0dc91f702ea28a451580af05f6198c3a14117816e19a400c8149181e28a408b8a26829341bc0a486690032000c0be8a591492105450884a9172505f6837801905ee19a45948149022e292c50685490c120e8433885bf094e291208bd06f00320bdc0a481170396198c2a482ea829302dc334801920de033c4bb897912d6152433181b9083902de837800d0292006405b8b7112f1052600c80b720de0d7a067c00d16e102de28783030ce6038c00183c50d9205f42a482e71082198c1bb87cf016e27ac39d8fd3098a033c1b68289096a0b0409b81490e3e1c3a067c6c902fa21040578673060615241bb80191fca033c518417d801a006400186690d920c0c5b8897702fa1174067417d8d9225dc5248415073e0c62067c00d0cd20b1c00c91f702ea02bc0678841146505de0fc91cc80e73b9c1238ebc803302140bb80730d760064001906f000e0db40be832b164605e20bec0030d76001c1b6828103b205e40868fe506a2416a0bbc0730d76000c0bb8007010a0db435d918b02f31b0c2c5417796c201ca0afc1fd030902ee79380bb1c0505160a28e2503fa3a920a2c2090402370205dc19d1a2501ce00681450176006414081810116025c0aa815f07ce0f943ee80f906fa02fc86183c923ca176c2758073007205dc2b782f482ef05e46158fc50585057e2b08006828b06040aa8019012e0df400680190116057c0a280bb0302000c285814706da09e40bb85dd00e60f841f38d21023a351a039c01901760a04039837517f60f94263417789e617245d1415f8302176c00c809706f9051600c82810302000c0af814502aa38a20a2c14504123f440ec8fa682bf02ec00c82810302000c1f3815502be07f41048177033a34240ec8e7882ef34cc0ec8cec82bf003400c83e501760f9c4e4818102aa2fec04b831106ea022c1408cd31be638346a18e1b023a0bfc554851d080a040c70b8dc1085e089431d40bb8126006204ec5c90b8e2f9a039c4fd00e6067c0d08d0a80e7335c6fd40198302057c039865100320cac06781f280e706040aa800d02be02740268072814b02ec70181771d91027604e800302ca029405dc0bb0406082477340bb9c4a081c6ea40a58006027400c879d02be) (ReplayFast.packedGroup 6 0x17c00580e901420194089901500060fbc0038c6d00b6305c175848b205a17fc2ca908d068a1e740d381a104fa0b12074c05f202a000c02c88c101d20fbc0038c6d06da000c24581790006305c85840e980b20194089800b202a0f8c0c280bb03b217b437e80cba2061a643b180a70f020b5c2ff8175121e0a6c11e405b873e080c02d406580ca3f9437e406581961674032901500061a940448095022a2d9c20582bd0e82042c247823301b9032e80a8b3501762612032c00b202a019402c80030196122c02f81b4819702ec1f180f080cb000c80a80618196019403080e900b7016c66340cb819604ac07485bc825717040fb8ce4819735b40748cca80cb080c0fe8d0c80c3359c0fc8d6480174054065806518da000c0308c1705d60fc4350800b0212151c0a4828d1aed032e0328c6d00c2000c7e283e5057a1d3435380cb0b4216542cf82810506024c04b808b00b2017c2e18451091e09bc06e815f025607bc74d40db8896036c7d18d6104523a8a032c3e9003a0fb2030c6a507e216742ff857300c2045408585430d4a0fb4636859d00061d0432d85f90506024c04b808b00be0554003848f00ca175c06e819503fa3a8c74d86271d3d06560a18e1b0c4e387a032c57300ca146c8bb865108a10196032845480c3018435283ed18da000c3518113200a3f7c69185eb205a0f1c2da84f10642006c0fe8093012e3f9c22780dd18490186352859d0a7204547ef85ff0aa213dc2a7855309d215cc1418093012e016422785d701ba328c65380610a5505360d4843e817702ec352800a803340b42ff400b803a017c02c800305d6305c05d86bb0032044c816814d07c617fc35090810b2a151c84682f70016023410a84ad04c6057c0508329059e14fa005c6bb00b2017c00e8019029a02ec0018c1705d6044c350854705ee40b42ff8595211a0f8c8408d010816002c0a59003007a01dc32185c71b9e065416981471bb637341528dc882f705ec2e389e682f704c42e3895880ef072c25382ae8017002c03b809b0dfe00ac12e85c2829b00740018c1700320bac08980bb0d42151c17b902d0bfe16548468d0107d214ec02f80590d76320c2c885bb050e102c04a84ad06ce01847f44019803a017c02c80bb0d76000c0a683e9056e3f147f281150b760324143840b011a0064187806500ae1d5c39483cc80330074001814d056e016402f86bb0b760a1c20580950a7642341b382e300320c7c169414d8176094c08a40bb82ce007602f828300b20fdc14083e507ce024c04b808b003a14a47ed823b03da07c40ec81e70ca23f2c17a8fe5022619247ef85b506b216dc5fd80dd141e329200ec3e521020f9c1f2828107ee0a0c02f8093012e022c0bd8227032e0164001801d05e205348e28ccd085500761f383e505020fdc141805f0126025c045817b044e065c18080031f8a34042e191c5043e02ec00e83dc817702ec06d419780b2000c1bf8197047e0a4408e8fcb03d1089e0bd808b012e0f9c1f2805f050601641fb828100061a9434f837f032e08fc148811d061a07a61fd84a707ad05ee04583de82bf01842ee40bb844e06840d48def045634fa030c0610262444404e8a5c803b333405d8d0702be05ec6e08e271c36350c00e834103d10fee4b988c7063e279a1fccd331a26080467643f7850605521fac22512c90fae70d82091f310e5627a84f1097e0e5211ec4eb09de00e20cbc23d032d0a468e7829104120faa11fc23f07ea08041048dbe87eb3a740fe8e1c87e733141008cd487d71a048e743df87ca2cca1eece791e4e07f48198df287b33aac7b981fd1c550af62f58d230579088e294835703d905160a2822287370bf41018dba847b08f410081fd1c1d08f66dd82091d2108c606d823d13460e6c58d41e183c208c21e9c9690262234a1e4c02516810bde63e8d7702cd09ae135836b03be0bda1e1c91d025e26ba06dc0db11f60164567807f13260f0c0998ad88787036c47d8555011d036e06d8ad90786017c56743c381b62b647f58ad115a60f0c13c81db14be052456b840515aa0ffc551849707b23b6a1e1c12f13250ede17590150731036e06d8135159d036e1db899301b603c21dbc13100b223ea17ec1f905f904f635f813c82231b0408840498092000a179c49705e50e2e360838a85b70b6c32b404d809a03240428114875303242a340b38d8a02ca1d3c18d08010e861e08658873f1704663439980360e640fc820118d50e6663081fb19250e5601c80108727069415a4391885a10d467481fd199d0dfe1f5837f1b6e082473d437f83fa08046fa437b86f63064616820718410dee1bd8203041231aa1bdcc93040a31821bbc3771dc10dd61bd837f06ea331a1bfc205040e332a1bdccfd19aa080c68a43778412374a1bac20919e901a6010823900d10aae6338c690a8d0a262d98288842b12142f840f781de0aaa079c0f301ee08521b2c2e901a90d8e2528bbc8497021439e824a828301e40a0435f90ce2f121a8c427138d0d360b5827f04c10d2e11291fc868f1414288891a856b0d1c15a8ed703f23a4215ac20705690d1e7a88e8103f63b0a197c00300920fc2195c4d10d0618dc3424321820a326a08bd089069204242a986991fca230408b40d381a6021218cc36d02f1091e12386fe862316d4229430f9f8a2352185c1490abd)) (q (ReplayFast.packedGroup 6 0x6641c140439d7a06746eb403182aa00c4005814f009100c6007802d803a0fa47d98bdc801f00b400e828107d2003c1d683af0016059c018906102a900c60b380310ad60572016c403001f0a04368801d0016059c001805904ce003c04480951bce00b402e8154805b059c60f81af04a60ab432181932246399c6a98e4100c6088401185af00da12047fb400f84ce0074005805905020fa400183c5005a109402182831d963a2468a80ef0346000413686e30dd21bbc388813b019a0f3c6f3808d1ab6018c00f806d001e1864266400f803a0a041f486670016010c14182671a2a03bc1e2802d084a3b2c0d180010dd21c4409b80030276016413680cd079e379c0468d5b02321d2435d800e8087000c00e800b050200b4212826700b20f1435d804303f239ec67782910346000413686e90e221d2409d8137019a0f3c6f3808d1a9a04640838667001f01cc00183c5064e0c94007893a820f1aec48289070a96116c238895f0ee1033616f84ad120a129c6f34043800600740058167050200b4212826700b20fa41e282731d7a33f409280010dd21c4409d8043094e0a4a021c425000600740b381250002399c6f3808d095a354c00f8043020e0332092c18103524064773410780c61b8c377860700d9033600f83790d763bbc30c82571c82064400086e3206a058409f82cd0315010e10582290c323bba016c267003a002c02c828107d20de4368816700061aec80d8107019a09cc7338cfd1dba00540168949129e129c6f3808d0966354c23a8063003e010c37186ef00da08a40ef864b126232f4492867523b100b60b3901b1dba00547338433085e3b9c6f390190362023425981811c82354c23a802100c6088401640cd803a059c80d80030d760a340fc8e7b18aa33bc14881a3002a09b409e8433085e10a42188ea51bce40640d8808d096638dc6a684750042010437190350dde05840928071019a0b3432387c109c904f602c837900060f144a48001129e240c374854b094e199c3a4893106da04f41934107803a01641bc8003078a1aec1418ecb1a2a03bc0d1826d05322314000894f12061ba433383ab0e9224c4492810708f60c9c4a4854b094e04f214cc16720363d7400a8e89086610bc7b68de7203206c404684b31c96356c23a802100c600b6020802d00d90a4673d80ef19dd0a367ae81f91d31099e005801d02ce000c1468c1f012a099a146c01d0016059c14083e9000601640aa82910bfa0a34149c07312b10a4600183c5040e18dc31281fb0c7a3a1c7458e850362307c2cd8487088638d467284251a960e9c741428d803a000c14680ef056233d2146c01d00060a0c1008e5a80e7059c802905700e50a0e0018f29060a1c2a140c01d0016059c140810d00920552140c01d0016059c1f181150226055401e83290092030419d427d83f233ba139ccfd01de3af2133c25d055a081c10086351cc5097612e863d0b3109767b186371d8d094e76586431ed905de7658f6d0c563dca039c07304a61ab40bb82c084a720a410381f91d5907be31a86431d9507a612981ef0caa007400186a5185e0dec678825d014e40dc8358c8306ba31cc65e82d9002207a410f82db083e464a12ec40903dd094e00e822b8016059a0f7c00b03dd089e3508546843f33c408a80a723a507be00e875f0005079e13881a30a4905f6253836282eb00842198015008a09b426e86e282db0d444de40fb870225b2079c01d15f1039e4ea80a912f222ec183402b8056362415c8de280570a8c1508d70804f009c015827281330d7c4e64053949a1af435d805313fe0e3a029c6bd00a61b145e340538d8a293435e86bb021e15745e883691b0e02645e64029800614847f58fc113fe033c23984af0052153c04a808d012e039c0be80fb022605b4029853d0d3e1a6472a80f30d3a1d7c0aa81ad164a09840f340538a9e26dc35582f702ce24b42a381f109e2014c1c4833282db1a846bb8547076e0e540ec817302da0cca069c1a5077a0ad2014c52101a614842a78115236e41b401480f881e703cc0ba41e99902151a0f3c3c1012e0e841c941e3934a0f2459c41d196722cdc5988b3c836b250424d893e832f0a641bb8207040638720cac6d30d4d062e16486b68107020c37f418585aa0b5c133417b8d3239520bcc34f07e608240fe8cee8237004c08d4175884246d20b8c3bb07b104ae2c385850b063e5207ac1bf039a16a2058c171016103ae7628cf51d9203ac71d40e98be6179c0b3402980520322065c1051ef502765ab806589362d42005c065012e022c005800307ce0af414083e10b86123c04e805f000e0bfc8408b3300b20a0c8e280cb01b711448bb81e30836052a065c0dd02be036c18c8f9c8177334c0fe8cec814305e41b6844a813b024c032d0150006019408980a1013a0fbc6368c1705d6122c81685ff0b2a000c84680950c7e102a04ec06500160284089901507c602ec0ec85ed0dfa0fd404a86d107c61aec07a803b015e0bec0018d010bfe440c3b18595014e0a4c00889f304d205cc06580e9028e062c095809d0e8d04ae001814704ea129c0bd8dd481d3072c0af80e911b2236c47184a90c4103a6098897112f619c425481d0819716ec1e98287031502860328113001602841f180bb03b217b437e8059019502ee00583e300ca40540c280ba8143) (ReplayFast.packedGroup 6 0x3b2c01d818d0306345460f8e048077000401d803d1a2900ee00085b301b6356c011803b0136110c7ae801500e201040778f29025a059c0748fff0c26049c01a829e80e3000406d85b31ab63b2c10b80230dc61bbc82b816701d23ffc1288f51023a01c423a86128003036c6ad8ecb042e008c7b680910e4e1bd40768e8900c601b423a818f0b5e130c0b390350e661bac391902501ee025468a80ab04f6079409785df0002184c2b5809e8157025468a8ecb1eda063c0ba80aa81ef03dc76540ed9d963db40768d1501f3025407bc6431ec903b601d80db013608542f98c93192a228c0f940db811a036a070c18d0042086411640db81c200d406d40e19eca022c0f78f6d1d9618c47b98feb0b3641340b340db8abe0a7a016d01b0b4e00b46c940b1812a3d92055cfdd1eb9027e2128433080e3d7204ec249044501de2cf85fe80c3167402ac0310bfd00de1cd8dce80630154086810b0212006c00585e70bda025c0468011006e098c01883bc806f17b42f380030016006c02a8109021604340898097012a02340089015006e0efc03080df052e373c1cd82fd1d01018603a83651b9d00de03084891402107c01b8261077e0c6c1b282771b9d01d613b841080ab006c00185ed0ada025c02a902d02ba305a02ac01b012e000c2f683b6803717ac2f48055004a405400d40258226073a00dc0750036015459a85e70bd609542aa85790ada3fac172855f0cde1aec4fa8025093e126c5a140758bd217ac02a857919e2073a015c08b012608f200dc5e90bd601542a78003013a043405580550abe1aec2ad851f0bce2cd42f582550aaa00ac00d80250c0e3d9a015c02b054d015600185eb0bce01dc682856d02ba002c2f6837d013e042c08681130466015404d840b00c20a6c1e781b5121609ac49c4055800601dc2b6815d013e042c089823301b603242bc8cf1021a04241be800b0bda022c03a827f039a015c058805504620ee4178407580ee027c085823300e9027e00185eb00ee15b40ae837d118217a4037800b0bda16d408a902d182e024c2278fdf032902762f585ed0bd2083c4308c4f205901de80a85e70bd217ac2b680030bda01dc09480cd152615e400d81051ed63d6464586a5205a45f47b48cf11b36027c784401b8bd217ac2b6800b0bda000c03b81290bce15e42b98a930bf2038404e801b1d2a3a7c816917d19e235f40158e71013e3a84352855f1d4603f431381d105963a6a04ec00b0ada15e42f485e7000617ac2f68077025203842b98a930bf207f41078e1f013a044c90a82cb0cb6386c313814281c30334172855508e619bc35386bb04aa0034062821f1fca27d401281e3093e0dac59540cd848e037204ec1fd041e3854086811319e235c46f18343013e03b41ed814280ef153c2a884b301ba057464640758ca2036a037c4f70252122202cd01502aa415c7ee8f6d1eb601640df85311e4e01bc6894073802a14bc89c915480df022c04b8d5901ee3d8a02cd057202a3db476481fb1d0e01260a7878a807b024c0018c1f02ce054c3af80350006307c0498c2f06f6059c081809501123fac7e382e10b7216cc0f9826523aa0bba01ac00f0da500c603a817304c100965a68b59004a26aa016c4ed09f5009e42b8cd0801f016402f80270062003c00e800b0006022404a802d07c62f742b685f50bee17cc0ac848f03d230bc1bd8197080645f40588287013900b600e800b001e00c4078802707d20554001801d1b8a07a40398095032e022402c805f0d760cdc163802d089200d401e8dd71d96354c75a811d054226a425385ba807b000c1e280490406356c08e821b007a01bc24d800480df1bcc38884a7027101260f483c51c0a35146f2811d04360cfc1d187550dea1c4c09c803d09320016037800500e100f6001827512e500d631e8003003a37141bd8c2f03d246e423380351b9a372469e833f023a228c4e040358412353c08e8973028e26a2016c003003a065c02c805f0d76029403b82750c6a0cac6eb824d03123902013c003001e002c00e8031005a07141f181e900e630bc01e84b90206228c72a802702520042016c00f005a00d2021c90321a2242201ac01d001e0fa40058bdd0bee17d4018800306f630bc0dc85468063003c00e8031008600d4024800300160074018875f001e0f8c0668043037600f401a801d0b2e19ac144826500ea052a066c03500860074018865f03ba052c01e40b78cd619b405b40358086003c00e803103d207847ed803503ba0f8c80f4035801e00740188fdb03c207a480f8003001e002c00e803103e215e42b9856d03c2010c1bd8c2f07c60e940e980e102fe0a3c01a84410135012634583e880870074021800f006207a462181e11fb624ca021c00f006207a402183e300e605ec02440738612401a024c04300620124005801d00060f8c3af800f03d2407c0f986691259012601880430da2000c005801d001e07a41f1901f03e61944052815f03da30bc094801112b60cda021c01d001600c400783e917ba17d42fb804900060dd40218003003a0dec61781e900e64914077917d0162234a039c01d000601cc0778271040e08246e54073800617f446d404380160074018800f07d22f742b9856d00060dd40f380430412081c6e5814d0baa0292024c00306f630bc07c87dd022616d412540438086))) (q (q (ReplayFast.packedGroup 6 0x2c01480b500121b14460854f021a19c409789a713ae000c90985fd06de276c0008519121e006205cc12f13bd02d600486c50aaa0342056c0ad12a102c60998008815b04bc004c00b00122efc05689cb002602a2056c00b015a09e45dd40ad80162efc338800900960d5405880ad127a174459b40b180162edc004817c815b002c81c83790012012c2a486710a1e1cfc2ab8b8f0f460ecc3cc8b3705ce2db2004c00b176e02b44e58029127a2efc0298008815b002c014893d04f20c2c5df8bbb176e1aec2a68b370ce202d2055c0cf13bd028609980a113bd027e04f80cf0016012c09980030da6001c1b789a6813f012c0558133026a027c08b88c48157012c28790690fce1e640998135118a09e44a681111229028609a834912a22df4168869b0cea2f6c5838b8500e1012e0058bbd009602844ee404b80162f9c3388bbd0d82012c4a7831d01562e8413c8be31fca2f6405791091691012e0058be7177a02b44ee8013009502b60058bbd17ce02ac05c9039166a2f8c5948fcf169202bc08882f90f9a149c2b3838a8157002c19e8bbd015627740848003044a09bc145807904d62c12055c00b177a02865328be6813f2e8409a893080e3002c0388bdf00522ee45ea8be10d9602044ec8149015a000c08b806700f22e741cb8b0280e301c44ec809f019e252a04fc00b026a2ee2038c00b02662ee2036cec719ea10bc762406b8816423421a805b01ad017e0f98166808f002c077826f008e25144ab83d50bfa0002023c00b094e10e200eced519ee10cc769401380162932007c0e50039002e007800b00be004a00ec04700d60074705406b80da1b7a023c04700da3bca009d18b0025007610280008027004c035801304561bf4038822a802700742f1801d0006002c354869703e6004c344409186da04140658e0b0eca0afc8018da080eb01d413e8cfc80eb08041038ce280e3003c0a9406d840e0c52035c155001e0cba034cf631d3607f470d406380c63a640fe8e1880c708241008dbc809f0aa41c680fa808300a4369403b8a9e45f438d80c48047023c1e1401381420412002c12106ae07d2000c00101b6356c04980971a2a3d9400f8005203a3db421a90051fba05740aa8f7502563d7407a818103560b0400a8f2922aa392c37685af0179001606d8d5b0002024c68a801f1c0a004c0028f29033a4554372871706e63dd401180410e5a0acc01d86551b3a04047d780a701be0042020c0230002001479480931a2a381400980db1ab6007c0ce91550dca1c5c37190350f6a05447b68563036e392c8ac8ff71ee608ec744403b8002024c68a80051e5203bc7028013012e3d9406d8d5b003e06748aa86e50e2e00ec3da8f6d04de03fc14389151fd6247201dc001012634540028f290046381400980971eca036c6ad801f033a4554372871706e63dd439682b30caa36747d780a70022015c10f819f05ca0372011c0690002001479480931a2a381400980971eca036c6ad801f033a455437186ef0416008c744806300da01ac23b811d1ee609147a840238002001479480931a2a381400980db1ab6007c0ce91550dc640d411d82351ee6456472540058002381404b8f6501b6356c0118071041601d40278e4b00763a2411d82371ee63d4423b9159023a1c9c37a8004807700040498d15004601d40278e4b041600ec06d8d5b003e025c7b2806300823d44122858f1ee501060318013003e047403586f10dae1b9c0b08041058e038c198404f8002036c6ad80931a2a025c7b28235209e09047448f511ee6047423b804f1e2e06140b48491196225d203ac001004600ec04b8f650126345406d8d5b192632540c381a11c963db411a904f048216e47448f73009e0cf478b81850c1a28dc26d833880e33814011806980760a14000403b8002007446f829e804700040498d150026036c6ad801f012e3d940c0827f039a0b0c0d98fff1eda392c74485af086a08e47fb40019d9600047b9803b00e206040488e4b004638140b380751a2a075c0098069084a0b840f8409181b6356c0488d1500e200ec76580011ee608746498c950c5e05dc7bb81b10376059c794800f062e03bc48090cf0a523f6c8be409180e200040de817680eb3b2c0008f730c6202c2038c03b1d9600047b9862f1eee003c03a8002807700047b98ecb01b6356c0118e0502ce18c43178f651eee02540078d15033200ec0388e4b04923d441e8811d166625ba038c03b004638140008f731d9618c47b280951a2a004c0cc817700d210942ed403b8046381400081771ee63b2c3188f6508863d742c980951a2a004c0cc80db1ab6007c0b3803b1c9609940e9806901c2109407182e10daa07ca01dce05002605ac0dd8f2901de0104372871702a2209c39682b320d63672011cecb0076392c011818d031e345460f8f6c8047036c6ad80231d9600047b991590e4e1bac318817720323d940e381c91e5234542218f5d002a455201dc00102c605da000c0011c9600ec0b18f6d1d9603e401d80011c96093406d8d5b1d12018c76582111a2a007c0d3807104ae3d4459983d1023a01ac37987110c823ddc007896f035a3ca4077813680e33b2c01d80011c9609347448d1501b6026c30c81a701b6356c00f8063042211d4256806d20361bc47ae86e7002a084a01dc0011c9609340b340018002) (ReplayFast.packedGroup 6 0x139c27880b508a60022017c02900aa16842ca802f000e006c0ee800f0d42023401f8009095a35dc03784530186148c1d4805700cd00fe01480550b2a003c2d0802f000e0164350801b017a027c019805b013242340fb803e806701542ca85a103b21bf404e86cf1fca1e0480f402f805201542ca800f0b4200c47e2854f1fd6442c25780090c2602d404f802f114618ac37e908c805301b401480332036415c007406d814600f67f58034806700241ba8197007a10d43ed80a4805300a400081490066017e2fe800c8067052400084b10012017c03d805900da00cc80d824d014101ee03d800080bf0524000805f00f7014c2fe8ed104ee034202fc0cb01ae415c7f282e100bd0036048807b0019035e089905706f630bc0b38035099e12bc17b88a2819712c401a40a18142027a036c1670002029401986330c6e093402c8ed0805300a4074403d86ea000401e806c817b32446448433180502d66008c870866323a051c55d000d016604b801b03ae000c02c80a2814307ec31b8e8680b3025c05080010c6e0162051c097011a006c0eb8003014200042fe80330146053c3e940a383ae08347ee80ea81433edc02a403380663b3431b8f6e813f33d405a8ec881333a1c2198e82812302444ab406b813e0284098806a807f10cc6ff403d832e08142178dfe8037006c000803d0006001400586bb0bfa00fc46380a912b100fe35d807b01223fac00483850bb60344689812f007e25ca048c46f015d01ee2aa807a807b006c01e407b826a026201ec001007a0254049825c8037006c03bc59500a9006e03d80910036026c81986bb02ca001401886a100ee17fc05180cb121e035a05ac4331d8902ae00480b5017a02ac0b780db0c5a425a06bc00906b602a44b985dd12ee0ffc7ad40cb8d76006c03d8091013640cc0b2800500061a840188077014600242fc8559019619a406e835b039618b413b8312819701ec048801b0136156435d903302ca001407140a39fd612b46bb806f08a6148c07140918036025c8e28087001d006e0498095009a1aec0018005010e006c2ff85950122028c13b80dc8147001404a807900123fac0714091800a000c04a827500f23b2400485c71fd6020203dc089011a01ec0048a9301ae3f142eb407b811a022404884510b2a01ea048c08d010f167c03dc01b0bfd01e67638ec9085a3b12030c10d0f1500ce312861f1d9100be68b8f5f08663dba016cec5053a3b72011c10b00060e640ae856b02aa008c002814f0d3a0d3400c4023811a008c016825b005d00b6011808d005a0964017d057065500b6011900502ba3ecc2b586ab0d32184c12f4023811202340028003010e00cc01780ed0a6e3f6c7ee905708a2008c0048075055a10d46f382011329008e016800f88a2035c004400d918e04cc05140058aa6042413780f10292003403d8079011612fc08a8223001e001482b815d1f6615ac30e832a801f042400680a720b612fc0a485530006405400d806101ee2e2c185800f00461a5407e80910195001625f855305ee00140b340f98aba176a07bc16705ee089a07acc2f02ce0dec08140eda00a1aaa074c035000d039e28f844c8083024c0b3400b80160102072c00b02d9038e00580e68053002c01440e18016065204cc00b0131014e005805281bf002c17440d58016035206ec00b060d036e005839c81a7002c0d2404f8016013a068c00b0529033e00584168197002c30740c780161e22054c00b0151030e0058c7a817b002c52040b980160a1205ac00b147502ce0058bc08163002c4e640af80162f12056c00b179502ae0058a3e8147002c49f40a180162cfa04fc00b1225023e00583be8103002c4ea407f80162bfa038c00b13a501ae00589a480b70e7c02d836080cf002c19a404b82f208fc21a8144804701ac011804b026604d44d4807f122d012e011804b16a1008e025807100d6008c038804b00ce0d2c5ab407180ce012c0358013026604d4038807f06962462038c4a7011e02042a588bf1356179400486870a1201c432d8984811f19a40474071815e01c404080c3011f09e445f4081935a01fc48d40718a0a4262033c0670936012c0358013000609dc047891d025e26bc0848149044a0a2c772406788b6126c025806b002604cc09a854b00e21dc43b987790f4244ac87784d908fa019c13788bf0cd226b2035c00b0096004c59f806b134a09e403f8b390c5a0d1c25390fb0f421dcc1a58b3b08b601c661b800280d7002c025801301522d02025c55500d6012c005805303c5012e0358b35015e012a035c55d0012157c24a810f0aaa052425780c700e2020403580af06060452040c9ad01022d72038cb5314ca26a2035c2f3076a187c1b8404b80161574004855f021e155459e8149095e078c59c83531675010e03584510011006600580d28013002c004804300961b1400c8029013e2e8c49880a9137e297c13c807116560b745cf409f8016027c021804b0052002400191e30245027e021804b00122f6c04f89df001a000c59a814914be076c5a580a304ee0dbc059814115be3b1a04fc00b0086012c01480ac8087002409a80b100121b1c00c809f126223140848115015e09e4001822504de252405980790085027e0048555013e02aa00cc0090032027c050804a8033002c01481170016002401480b50172)) (q (ReplayFast.packedGroup 6 0x3480286ab0d2a400c01a80050032005c34b85410a6e0e64003812d038a000403a800f00760ab42e28021086612bc016802304ee09b403f40078302001400c80d90732031c00384ed0cf20ad42ad8911011e0bb40468482802f055405f80168027004400a800b1fd6004c01a811e801b004400a800b02ce43cc076400b802205ec35486bb000a002c0068fe50036000400e8feb0055007600a801b0022003408a806106ea3f9400081f30ae615b40048407005e10cc2e980a4803700347f281f30ae615b408a810b002205ec35586a9002a02540dc823302ae006c2ec8009080e065c017842d014900360058005002205ec35580150226401407a837b185e151c26785f718fa009400e8095032e007c06280a7203e09447e691d500121294006401f818202dc3088082803b05ec00a80110d564014617811306f6151c63e80f50d52049c01a400b802205ec00586a88023005401885ff0b2a167c01386fd03b205ec086801f0022002416f8c7d00de0c42008c01f002a009c37e81d902f63f94012809b000200c42ff859d0e9a1aec086859f0b2a160480a80050bf200a401985c50b9200441e5801d0492075c1ad4033892a33ec6ea8d5105563bac327910b042a0aec3e28ee90e56046c71f82491daa0f2c08e80b1238e01c2014c015202a00c42ff85950b3e007c01386fd03b205ec7f28025013600042ce874d0d7600142fc8277040609d400885c50186037461480331f6d004624a80290a9e442c094835b0cbe0042014c425000a020487c80850cbe02aa012c24f0536029c80f401f809a025401885ff0b3a009c37e874d1fca05ec0ec859f0b2a40540028015004a00a400f8009006e00e4252800d233a422a01cce1b04063b7a01bc04d1fca05ec00a8269014e407c12483b100ce0752014c0951d92006c7b1863104d200a47b74025806217fc2ce80270dfa1d340bd81d9006e006c0c0805d001217140124037804e05ec0ec86fd003e00242e285c9004b013404480951fca0014040855b004a0d6c2758c7d04d21244014c0a704a2407a00fc095004e05ec0ec9015006200547f58051003e00440228c651715009e01885ff0b3e16546809015000a005484680370d7600a404a804d0816190c01c80091fd627cc02e8051001a006c06484a7004e087c82d858c8073102c846842d00f217346e84037802a014c245402b810202a401380e4805300c480a8fc5002a17fc2cf8595008600a401a808d002a0bac60b8feb0ab212bc07b83230c260e1c0674029a02a005401885ff0b3e1654021800105d6305c00280352216228c01b402786da0dac03540178c060cb40cd40158116005c049803903da08d41ca827f200e07cc0bd80270d56401404b815300020054061865102520ea4014802b08aa15a201cc097002e05ec01386ab200a00540a9809300023f947ef8029007a00fa013c093012e005c37e817b03b208dc80f82350bda419c11d810d072a3f9405380110dfe2e1c27c84f70071005e00a809701260104018801700aa021c2d080268083024c04b8015047e01040248046804f00040348451001226540fe80268093015c004901b0043008400040479d363e641008f628083407411f401f80fa12b40254015808e125400a801f0bda08ec0bd81f103e608d411b8fe5203e029c00880cd0056156a00fc01f002a011c00480410b2a167c04980010092013c2178e1703fa3a5a027c0bb000101261c880008083015400a401fa02a00560238009003e010480d80152032024c0074041801201040008179085e10d40a287db00c500560e181c1001f000400783f9002a10bc1008e96803f01240238009012608ec000817b0d5615a400f803f8bb60b8401f4047892a024c0238031009d011e24a809300ae00040458feb00260164022837d08323f34246823b0a82150c0bc86ab022a011c7ef837f01e6114202cc1530d11015e80e815a809f17fc00b852c808b013c02b836f008a019202bc4a1093602ba027c04f06de02cc25380ac809f01145ab404b88323f3424687410e5215042cf859d01ce0382003c379000e034c3db804e808b129c35a4037800e023c01b402fa372081c8dc82031c3100864ca8201004100a6228800907d600841048026804313fc7c7401f803e10d42168ccf0412349a00fc0150412188c71340159a6610bc7c8400f886a10b4693820119d1001e06f80d4800300a40178001203a003a000c02f0052007c000800f048206dc05c40018052007c11d80570e520164014801f0476015c3948179005e0004121801503d60084217852f0ece1bb40228181000d007e0178029001e00a404b804b000e09fc0ec8001003e345c3118d10803f012c0148097000e09fc0ec8001030200bc00f805b0c463d6202dc0150002022c04b81cd036e188c7238d57004208bc02d401f8052022c04b802f1ebe3d9c6ae801f000e060413f81cd03b23cac039800080af00bc00780288097012c02b405b9c8e3c942d880ef0b59001e00d80f9000d015e02b802902e2025c00081ff0c463a1202bc0291c0e012c02b8059812e08fa02bc6230001012e017802900ee003e04b800e807f09fc0f8402f805e01b4202402f807e00a401780090ad23f74355817b012e1f6c025402f807e00047f582790cd2017a014c029005e00fe2cf8054805f00a402a8595005e) (ReplayFast.packedGroup 1 0x18011002a002c0b385e100220054005816702aa0054008800b02ce053c00980092036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30941 : (runProg 6 (evenMask 217) (s30941,get4 s30941 0) p30941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h63 h70 h72 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4104,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1104,(R Z5321 u86 86),Z1104,Z1104⟩,⟨Z1754,(R Z5994 u94 94),Z1754,Z1754⟩,⟨Z2787,(R Z7455 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z344,Z4516,Z344,Z344⟩,⟨(R u72 Z1235 72),(R (R (R Z5440 u86 86) u90 90) u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2021 u47 47),Z6566,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z3070,(R Z7597 u94 94),Z3070,Z3070⟩⟩,⟨⟨(R Z616 u80 80),Z4969,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1416,(R Z5551 u102 102),Z1416,Z1416⟩,⟨(R u107 Z2241 107),Z6833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3433,Z7695,Z3433,Z3433⟩⟩,⟨⟨Z989,(R Z5210 u86 86),Z989,Z989⟩,⟨(R u63 Z1576 63),(R Z5682 u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2522,(R Z7229 u94 94),Z2522,Z2522⟩,⟨Z3686,Z7803,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4260,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,(R Z5346 u90 90),Z1160,Z1160⟩,⟨(R u107 Z1830 107),(R Z6314 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2842 56),Z7477,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z429,(R Z4612 u124 124),Z429,Z429⟩,⟨Z1312,(R Z5464 u86 86),Z1312,Z1312⟩,⟨(R u56 Z2057 56),Z6634,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z3186 126),Z7621,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z764,Z4991,Z764,Z764⟩,⟨Z1434,(R (R Z5590 u90 90) u102 102),Z1434,Z1434⟩,⟨(R u107 Z2275 107),Z6862,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3498,Z7732,Z3498,Z3498⟩⟩,⟨⟨Z1005,(R Z5235 u90 90),Z1005,Z1005⟩,⟨(R u63 Z1592 63),Z5720,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2555 113),(R Z7264 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3759,Z7839,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4336 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,Z5377,Z1181,Z1181⟩,⟨Z1869,Z6410,Z1869,Z1869⟩,⟨(R u56 Z2858 56),Z7508,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4925,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1329,(R Z5489 u86 86),Z1329,Z1329⟩,⟨Z2155,Z6758,Z2155,Z2155⟩,⟨(R u63 Z3271 63),Z7651,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5014,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1468,(R (R Z5614 u90 90) u124 124),Z1468,Z1468⟩,⟨(R u109 Z2325 109),(R Z7073 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3575,Z7761,Z3575,Z3575⟩⟩,⟨⟨Z1027,(R Z5260 u102 102),Z1027,Z1027⟩,⟨(R Z1623 u127 127),(R Z5761 u102 102),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2628,Z7418,Z2628,Z2628⟩,Z3829⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4431 u90 90),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1197,(R Z5419 u86 86),Z1197,Z1197⟩,⟨(R u109 Z1930 109),(R Z6458 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2960,Z7571,Z2960,Z2960⟩⟩,⟨⟨Z559,Z4947,Z559,Z559⟩,⟨Z1393,Z5523,Z1393,Z1393⟩,⟨(R u43 Z2223 43),Z6801,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,Z7674,Z3339,Z3339⟩⟩,⟨⟨Z957,(R Z5044 u124 124),Z957,Z957⟩,⟨(R Z1514 u94 94),Z5653,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2486 u80 80),Z7162,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3633,(R Z7781 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z1063,(R Z5285 u102 102),Z1063,Z1063⟩,⟨Z1656,(R Z5799 u124 124),Z1656,Z1656⟩,⟨(R u49 Z2688 49),(R Z7435 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z5329,Z1113,Z1113⟩,⟨(R Z1781 u66 66),Z6008,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7459 u94 94),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z4532,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1255,(R (R Z5446 u86 86) u102 102),Z1255,Z1255⟩,⟨Z2041,(R Z6576 u94 94),Z2041,Z2041⟩,⟨Z3076,(R Z7601 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4973,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1420,(R Z5560 u102 102),Z1420,Z1420⟩,⟨(R u43 Z2245 43),Z6844,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3460,(R Z7699 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z993,(R (R Z5214 u86 86) u102 102),Z993,Z993⟩,⟨Z1580,Z5693,Z1580,Z1580⟩,⟨(R u49 Z2526 49),Z7242,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3712,Z7813,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4272,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1164,Z5357,Z1164,Z1164⟩,⟨Z1841,Z6330,Z1841,Z1841⟩,⟨(R u56 Z2846 56),Z7482,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4640 u102 102) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,(R Z5468 u86 86),Z1316,Z1316⟩,⟨(R u56 Z2066 56),Z6677,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7626,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4996,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1444,(R Z5598 u90 90),Z1444,Z1444⟩,⟨(R u45 Z2301 45),Z6869,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3517,(R Z7737 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1009,(R (R Z5239 u90 90) u102 102),Z1009,Z1009⟩,⟨Z1601,(R Z5727 u102 102),Z1601,Z1601⟩,⟨Z2574,Z7399,Z2574,Z2574⟩,⟨Z3763,Z7847,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4352 u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1185,Z5384,Z1185,Z1185⟩,⟨Z1879,Z6418,Z1879,Z1879⟩,⟨(R u56 Z2862 56),(R Z7534 u94 94),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u43 Z519 43),Z4931,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1362,(R (R Z5500 u86 86) u124 124),Z1362,Z1362⟩,⟨Z2178,Z6783,Z2178,Z2178⟩,⟨(R u56 Z3281 56),(R Z7655 u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z901,(R Z5021 u102 102),Z901,Z901⟩,⟨Z1480,(R Z5620 u90 90),Z1480,Z1480⟩,⟨(R u45 Z2330 45),(R Z7086 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3585,Z7765,Z3585,Z3585⟩⟩,⟨⟨Z1031,(R Z5265 u124 124),Z1031,Z1031⟩,⟨Z1627,Z5768,Z1627,Z1627⟩,⟨(R u56 Z2647 56),Z7423,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3848⟩⟩,⟨⟨⟨Z320,(R Z4436 u90 90),Z320,Z320⟩,⟨Z1201,(R Z5424 u86 86),Z1201,Z1201⟩,⟨Z1960,Z6476,Z1960,Z1960⟩,⟨(R Z2971 u62 62),Z7575,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4954 u86 86),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,Z5527,Z1400,Z1400⟩,⟨(R u107 Z2227 107),Z6811,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3355,Z7679,Z3355,Z3355⟩⟩,⟨⟨Z962,(R Z5195 u90 90),Z962,Z962⟩,⟨Z1520,Z5658,Z1520,Z1520⟩,⟨(R u49 Z2505 49),Z7191,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3652,(R Z7785 u94 94),Z3652,Z3652⟩⟩,⟨⟨Z1068,Z5292,Z1068,Z1068⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5817 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2712 113),Z7442,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4216,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1151,Z5334,Z1151,Z1151⟩,⟨(R u43 Z1792 43),Z6182,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2832,Z7466,Z2832,Z2832⟩⟩,⟨⟨(R u72 Z389 72),(R Z4560 u102 102),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5451 u86 86) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2047,(R Z6584 u94 94),Z2047,Z2047⟩,⟨(R u63 (R u45 Z3119 45) 63),Z7608,(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4980 u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1425,Z5567,Z1425,Z1425⟩,⟨(R u43 Z2249 43),(R Z6850 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3472,(R Z7703 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z997,(R (R Z5219 u86 86) u124 124),Z997,Z997⟩,⟨Z1584,(R Z5709 u102 102),Z1584,Z1584⟩,⟨(R u49 Z2531 49),Z7249,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3721,Z7823,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4304 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5364,Z1168,Z1168⟩,⟨Z1852,Z6344,Z1852,Z1852⟩,⟨(R u56 Z2850 56),Z7488,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z463,(R Z4663 u124 124),Z463,Z463⟩,⟨Z1320,(R Z5475 u86 86),Z1320,Z1320⟩,⟨(R u72 Z2093 72),Z6692,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u63 (R Z3232 u47 47) 63),Z7631,(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩,⟨⟨(R u16 Z784 16),Z5003,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1460 u90 90),(R Z5602 u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2310 45),Z6873,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3540,Z7743,Z3540,Z3540⟩⟩,⟨⟨Z1019,(R (R Z5244 u90 90) u124 124),Z1019,Z1019⟩,⟨Z1609,Z5738,Z1609,Z1609⟩,⟨(R u49 Z2588 49),Z7406,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4380,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1189,(R Z5391 u102 102),Z1189,Z1189⟩,⟨Z1886,Z6429,Z1886,Z1886⟩,⟨Z2893,Z7552,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z545 107),Z4938,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1384,(R Z5512 u90 90),Z1384,Z1384⟩,⟨(R Z2202 u110 110),Z6787,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7659 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z907,(R Z5026 u124 124),Z907,Z907⟩,⟨Z1490,(R (R Z5627 u90 90) u102 102),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7113,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3608,(R Z7772 u94 94),Z3608,Z3608⟩⟩,⟨⟨Z1035,Z5271,Z1035,Z1035⟩,⟨(R u16 Z1633 16),(R Z5776 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2670,Z7427,Z2670,Z2670⟩,Z3860⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z4452 u90 90),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u56 Z1210 56),(R (R Z5431 u86 86) u90 90),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1967 u6 6),Z6528,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7582,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z589,(R (R Z4958 u86 86) u102 102),Z589,Z589⟩,⟨Z1407,(R Z5534 u102 102),Z1407,Z1407⟩,⟨(R u107 Z2232 107),Z6815,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3385,Z7683,Z3385,Z3385⟩⟩,⟨⟨Z972,Z5199,Z972,Z972⟩,⟨(R Z1540 u14 14),Z5666,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u113 Z2509 113),Z7196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7790 u94 94),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u86 86),(R Z5313 u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z5825 u102 102) u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2719 113),Z7447,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R Z5342 u90 90),Z1155,Z1155⟩,⟨(R u107 Z1815 107),Z6302,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2837 u120 120) u127 127),Z7470,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4580 u124 124),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1308,(R Z5457 u86 86),Z1308,Z1308⟩,⟨Z2051,(R Z6597 u94 94),Z2051,Z2051⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7614,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4984 u90 90),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1430,(R Z5578 u124 124),Z1430,Z1430⟩,⟨(R u107 Z2269 107),(R Z6855 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3491,Z7710,Z3491,Z3491⟩⟩,⟨⟨Z1001,Z5225,Z1001,Z1001⟩,⟨(R u63 Z1588 63),(R Z5714 u124 124),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2551 113),(R Z7257 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3735,Z7833,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z139,(R Z4325 u86 86),Z139,Z139⟩,⟨Z1177,Z5373,Z1177,Z1177⟩,⟨Z1859,Z6384,Z1859,Z1859⟩,⟨(R u56 Z2854 56),Z7502,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4700 u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1324,(R (R Z5482 u86 86) u102 102),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6735,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7643 u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z5007,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1464 u124 124),(R (R Z5609 u90 90) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2321 109),Z6882,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3550,Z7747,Z3550,Z3550⟩⟩,⟨⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1619,Z5754,Z1619,Z1619⟩,⟨(R u113 Z2605 113),(R Z7414 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4412 u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,Z5403,Z1193,Z1193⟩,⟨Z1890,Z6438,Z1890,Z1890⟩,⟨(R u113 Z2937 113),Z7567,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4943,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,(R Z5516 u90 90),Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z6794,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3325,Z7665,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),(R (R Z5033 u102 102) u124 124),(R (R (R Z932 u66 66) u81 81) u86 86),(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨Z1507,(R (R Z5635 u90 90) u124 124),Z1507,Z1507⟩,⟨Z2478,(R Z7140 u94 94),Z2478,Z2478⟩,⟨Z3614,(R Z7776 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z1039,Z5278,Z1039,Z1039⟩,⟨(R u16 Z1639 16),(R Z5791 u102 102),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2678 u124 124),Z7431,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3864⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4488,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 Z1219 56),(R (R (R Z5435 u86 86) u90 90) u102 102),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2015,Z6549,Z2015,Z2015⟩,⟨(R u107 Z3045 107),Z7592,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4963 u86 86) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,Z5542,Z1411,Z1411⟩,⟨(R u107 Z2237 107),Z6823,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3412,Z7689,Z3412,Z3412⟩⟩,⟨⟨(R Z984 u81 81),Z5203,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1572,Z5674,Z1572,Z1572⟩,⟨(R u113 Z2515 113),Z7216,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3680,(R Z7795 u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1097,(R Z5317 u86 86),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5854 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2734,Z7451,Z2734,Z2734⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4112 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1106,(R Z5322 u86 86),Z1106,Z1106⟩,⟨Z1771,(R Z5996 u94 94),Z1771,Z1771⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z7456 u94 94),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z345,Z4520,Z345,Z345⟩,⟨(R u72 Z1244 72),(R Z5443 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2023,Z6568,Z2023,Z2023⟩,⟨Z3073,(R Z7598 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z617 u80 80),Z4970,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1417,Z5552,Z1417,Z1417⟩,⟨Z2242,Z6840,Z2242,Z2242⟩,⟨Z3434,Z7696,Z3434,Z3434⟩⟩,⟨⟨Z990,(R Z5211 u86 86),Z990,Z990⟩,⟨Z1577,(R (R Z5684 u102 102) u124 124),Z1577,Z1577⟩,⟨(R u49 Z2523 49),Z7238,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,Z7807,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4263 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R Z5347 u90 90),Z1161,Z1161⟩,⟨Z1833,(R Z6316 u94 94),Z1833,Z1833⟩,⟨(R u56 Z2843 56),Z7478,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4624 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1313,(R (R Z5465 u86 86) u102 102),Z1313,Z1313⟩,⟨Z2060,Z6656,Z2060,Z2060⟩,⟨(R u126 Z3189 126),Z7622,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z767,Z4992,Z767,Z767⟩,⟨Z1435,(R Z5591 u90 90),Z1435,Z1435⟩,⟨(R u107 Z2277 107),Z6863,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3500,(R Z7733 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1006,(R Z5236 u90 90),Z1006,Z1006⟩,⟨Z1593,(R Z5722 u124 124),Z1593,Z1593⟩,⟨(R u113 Z2556 113),Z7267,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3760,Z7841,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4340 u86 86) u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1182,(R Z5379 u124 124),Z1182,Z1182⟩,⟨Z1875,Z6412,Z1875,Z1875⟩,⟨(R u56 Z2859 56),Z7526,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4926,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1330,(R (R Z5491 u86 86) u124 124),Z1330,Z1330⟩,⟨Z2175,Z6779,Z2175,Z2175⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7652 u94 94),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5015,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1471,(R (R Z5617 u90 90) u102 102),Z1471,Z1471⟩,⟨(R u109 Z2326 109),Z7077,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3578,Z7762,Z3578,Z3578⟩⟩,⟨⟨Z1028,Z5261,Z1028,Z1028⟩,⟨(R Z1624 u127 127),(R Z5762 u102 102),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u56 Z2639 56),Z7419,(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4432 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R Z5420 u86 86),Z1198,Z1198⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z6460 u94 94),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2962,Z7572,Z2962,Z2962⟩⟩,⟨⟨Z565,(R Z4949 u124 124),Z565,Z565⟩,⟨Z1394,(R Z5524 u102 102),Z1394,Z1394⟩,⟨(R u43 Z2224 43),Z6806,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩,⟨⟨Z958,(R Z5048 u124 124),Z958,Z958⟩,⟨(R Z1515 u94 94),(R Z5655 u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2490 49),Z7165,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3635,(R Z7782 u94 94),Z3635,Z3635⟩⟩,⟨⟨Z1064,(R Z5286 u102 102),Z1064,Z1064⟩,⟨Z1658,Z5802,Z1658,Z1658⟩,⟨(R u49 Z2694 49),Z7438,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4204 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5330,Z1148,Z1148⟩,⟨(R (R Z1782 u66 66) u102 102),Z6012,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u56 Z2797 56),(R Z7460 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z4536,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1292,(R Z5447 u86 86),Z1292,Z1292⟩,⟨Z2043,(R Z6578 u94 94),Z2043,Z2043⟩,⟨Z3077,(R Z7602 u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4974,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1421,(R Z5561 u102 102),Z1421,Z1421⟩,⟨(R u43 Z2246 43),Z6847,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3464,(R Z7700 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z994,(R Z5215 u86 86),Z994,Z994⟩,⟨(R u63 Z1581 63),(R Z5695 u124 124),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2528 49),Z7246,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3715,Z7816,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4276,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1165,Z5358,Z1165,Z1165⟩,⟨Z1847,Z6332,Z1847,Z1847⟩,⟨(R u56 Z2847 56),Z7483,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4652,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R (R Z5470 u86 86) u124 124),Z1317,Z1317⟩,⟨Z2080,Z6685,Z2080,Z2080⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7627,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4997,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1445,(R Z5599 u90 90),Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z6870,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3519,(R Z7738 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1016,(R Z5240 u90 90),Z1016,Z1016⟩,⟨Z1603,(R (R Z5729 u102 102) u124 124),Z1603,Z1603⟩,⟨Z2575,Z7401,Z2575,Z2575⟩,⟨Z3767,Z7848,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4360 u86 86) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1186,Z5385,Z1186,Z1186⟩,⟨Z1880,Z6422,Z1880,Z1880⟩,⟨(R u56 Z2864 56),(R Z7535 u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4932,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,(R Z5509 u90 90),Z1365,Z1365⟩,⟨Z2179,(R Z6784 u94 94),Z2179,Z2179⟩,⟨(R u56 Z3282 56),(R Z7656 u94 94),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z904,Z5022,Z904,Z904⟩,⟨Z1481,(R (R Z5622 u90 90) u124 124),Z1481,Z1481⟩,⟨(R u45 Z2331 45),(R Z7098 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3591,Z7767,Z3591,Z3591⟩⟩,⟨⟨Z1032,Z5268,Z1032,Z1032⟩,⟨(R u16 Z1628 16),Z5769,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2648,Z7424,Z2648,Z2648⟩,Z3854⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4440 u90 90) u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R Z5425 u86 86),Z1203,Z1203⟩,⟨Z1964,Z6478,Z1964,Z1964⟩,⟨(R u126 Z2978 126),Z7576,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4955 u86 86),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1401,(R Z5529 u124 124),Z1401,Z1401⟩,⟨(R u107 Z2228 107),Z6812,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3357,Z7680,Z3357,Z3357⟩⟩,⟨⟨Z967,Z5196,Z967,Z967⟩,⟨Z1521,(R Z5660 u124 124),Z1521,Z1521⟩,⟨(R u113 Z2506 113),Z7192,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3653,(R Z7786 u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1083,(R Z5295 u124 124),Z1083,Z1083⟩,⟨(R Z1673 u94 94),(R Z5818 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2713 113),Z7443,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1152,Z5335,Z1152,Z1152⟩,⟨(R u43 Z1793 43),Z6296,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2834 u120 120) u127 127),Z7467,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z4564,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5454 u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2048,(R Z6586 u94 94),Z2048,Z2048⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7611,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4981 u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1426,(R Z5569 u124 124),Z1426,Z1426⟩,⟨(R u43 Z2250 43),(R Z6851 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3473,(R Z7704 u94 94),Z3473,Z3473⟩⟩,⟨⟨Z998,(R Z5222 u90 90),Z998,Z998⟩,⟨(R u63 Z1585 63),Z5710,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2532 49),Z7251,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,Z7826,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4316 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z5367,Z1172,Z1172⟩,⟨Z1853,Z6350,Z1853,Z1853⟩,⟨(R u56 Z2851 56),Z7489,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z474,(R Z4664 u124 124),Z474,Z474⟩,⟨Z1321,(R Z5476 u86 86),Z1321,Z1321⟩,⟨(R (R Z2096 u102 102) u120 120),Z6705,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u63 (R Z3234 u47 47) 63),(R Z7634 u94 94),(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩,⟨⟨(R u16 Z787 16),(R Z5004 u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5603 u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),Z6874,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3545,Z7744,Z3545,Z3545⟩⟩,⟨⟨Z1020,Z5247,Z1020,Z1020⟩,⟨Z1610,(R Z5740 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2602 113),Z7411,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩⟩,⟨⟨⟨Z175,Z4384,Z175,Z175⟩,⟨Z1190,(R Z5392 u102 102),Z1190,Z1190⟩,⟨Z1887,Z6430,Z1887,Z1887⟩,⟨(R u49 Z2902 49),Z7558,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4939 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1385,(R (R Z5513 u90 90) u102 102),Z1385,Z1385⟩,⟨(R Z2203 u110 110),Z6788,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7660,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z908,(R Z5029 u102 102),Z908,Z908⟩,⟨Z1492,(R (R (R Z5629 u90 90) u102 102) u124 124),Z1492,Z1492⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7114,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3609,(R Z7773 u94 94),Z3609,Z3609⟩⟩,⟨⟨Z1036,Z5272,Z1036,Z1036⟩,⟨Z1636,(R Z5780 u124 124),Z1636,Z1636⟩,⟨(R (R Z2675 u120 120) u124 124),Z7428,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R Z4460 u90 90) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1212,(R (R Z5432 u86 86) u90 90),Z1212,Z1212⟩,⟨(R Z1969 u6 6),(R Z6536 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u43 Z3009 43),Z7584,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z594,(R Z4959 u86 86),Z594,Z594⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨(R u107 Z2233 107),Z6819,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3386,Z7684,Z3386,Z3386⟩⟩,⟨⟨Z979,(R Z5200 u102 102),Z979,Z979⟩,⟨(R Z1541 u62 62),Z5667,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2511 113),Z7200,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R Z7791 u94 94),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R Z5314 u86 86) u90 90),(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5829 u102 102) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2720 113),Z7448,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1156,(R Z5343 u90 90),Z1156,Z1156⟩,⟨(R u107 Z1819 107),Z6304,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2838 u120 120) u127 127),Z7474,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4592 u102 102),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1309,(R Z5458 u86 86),Z1309,Z1309⟩,⟨(R u56 Z2052 56),(R Z6598 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3150 109),Z7618,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4985 u90 90),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1431,(R Z5587 u90 90),Z1431,Z1431⟩,⟨(R u107 Z2270 107),Z6857,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3493,Z7711,Z3493,Z3493⟩⟩,⟨⟨Z1002,Z5226,Z1002,Z1002⟩,⟨Z1589,(R Z5717 u102 102),Z1589,Z1589⟩,⟨(R u113 Z2552 113),(R Z7259 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3739,Z7834,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4327 u86 86),Z141,Z141⟩,⟨Z1178,(R Z5374 u102 102),Z1178,Z1178⟩,⟨Z1862,Z6402,Z1862,Z1862⟩,⟨(R u56 Z2855 56),(R Z7503 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z481 u14 14),Z4921,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1325,(R (R Z5483 u86 86) u102 102),Z1325,Z1325⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6740,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3264,Z7647,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z5009 u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5610 u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2322 109),Z7069,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3564,Z7753,Z3564,Z3564⟩⟩,⟨⟨Z1024,(R Z5255 u124 124),Z1024,Z1024⟩,⟨(R Z1620 u127 127),Z5755,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2614 113),Z7415,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4424 u90 90),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,(R Z5405 u124 124),Z1194,Z1194⟩,⟨(R u45 Z1892 45),Z6442,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2946,Z7568,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R Z4944 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R (R Z5518 u90 90) u124 124),Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z6796,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3326,Z7667,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),Z5036,(R (R (R Z933 u66 66) u81 81) u90 90),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨Z1509,(R Z5638 u90 90),Z1509,Z1509⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7141 u94 94),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3616,(R Z7777 u94 94),Z3616,Z3616⟩⟩,⟨⟨Z1040,Z5279,Z1040,Z1040⟩,⟨(R u16 Z1641 16),(R (R Z5793 u102 102) u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7432,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4492,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1222 u8 8),(R (R Z5436 u86 86) u90 90),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2017 u47 47),Z6552,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7593,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4966 u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1413,Z5544,Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z6824,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3417,Z7691,Z3417,Z3417⟩⟩,⟨⟨(R Z985 u81 81),(R Z5205 u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1573,Z5675,Z1573,Z1573⟩,⟨(R u113 Z2516 113),(R Z7218 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3682,(R Z7796 u94 94),Z3682,Z3682⟩⟩,⟨⟨Z1099,(R Z5318 u86 86),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5972,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2737 56),Z7452,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4192,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R (R Z5324 u86 86) u124 124),Z1108,Z1108⟩,⟨(R (R Z1779 u66 66) u102 102),Z6005,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z7457 u94 94),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z346,(R Z4524 u102 102),Z346,Z346⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5444 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2025,(R Z6572 u94 94),Z2025,Z2025⟩,⟨Z3074,(R Z7599 u94 94),Z3074,Z3074⟩⟩,⟨⟨Z618,(R Z4971 u102 102),Z618,Z618⟩,⟨Z1418,Z5554,Z1418,Z1418⟩,⟨(R u43 Z2243 43),Z6842,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3437,(R Z7697 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z991,(R Z5212 u86 86),Z991,Z991⟩,⟨Z1578,Z5687,Z1578,Z1578⟩,⟨(R u49 Z2524 49),(R Z7239 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,Z7810,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4264 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1162,(R (R Z5349 u90 90) u124 124),Z1162,Z1162⟩,⟨Z1837,Z6326,Z1837,Z1837⟩,⟨(R u56 Z2844 56),Z7479,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4628 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,(R Z5466 u86 86),Z1314,Z1314⟩,⟨(R u56 Z2061 56),Z6664,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z3195 126),Z7623,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4993,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1438,(R Z5593 u90 90),Z1438,Z1438⟩,⟨(R u45 Z2299 45),Z6864,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3501,(R Z7735 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1007,(R Z5237 u90 90),Z1007,Z1007⟩,⟨Z1599,(R Z5725 u102 102),Z1599,Z1599⟩,⟨(R u113 Z2557 113),Z7286,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3761,Z7843,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4344 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1183,(R Z5382 u102 102),Z1183,Z1183⟩,⟨Z1876,(R Z6414 u94 94),Z1876,Z1876⟩,⟨(R u56 Z2860 56),(R Z7531 u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4928,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1331,(R Z5494 u86 86),Z1331,Z1331⟩,⟨Z2176,Z6780,Z2176,Z2176⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7653 u94 94),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z883,Z5016,Z883,Z883⟩,⟨Z1473,(R Z5618 u90 90),Z1473,Z1473⟩,⟨(R u109 Z2327 109),Z7078,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3579,Z7763,Z3579,Z3579⟩⟩,⟨⟨Z1029,Z5262,Z1029,Z1029⟩,⟨Z1625,(R Z5763 u102 102),Z1625,Z1625⟩,⟨(R u56 Z2645 56),Z7421,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4433 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1199,(R Z5422 u86 86),Z1199,Z1199⟩,⟨Z1944,Z6472,Z1944,Z1944⟩,⟨Z2966,Z7573,Z2966,Z2966⟩⟩,⟨⟨(R u16 Z570 16),(R Z4952 u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1395,Z5525,Z1395,Z1395⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6809 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3352,Z7677,Z3352,Z3352⟩⟩,⟨⟨Z959,(R Z5193 u86 86),Z959,Z959⟩,⟨(R Z1516 u94 94),Z5656,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2491 49),Z7189,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3639,(R Z7783 u94 94),Z3639,Z3639⟩⟩,⟨⟨Z1065,(R Z5287 u102 102),Z1065,Z1065⟩,⟨Z1660,(R Z5804 u124 124),Z1660,Z1660⟩,⟨Z2705,Z7440,Z2705,Z2705⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4208,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,Z5331,Z1149,Z1149⟩,⟨Z1784,Z6118,Z1784,Z1784⟩,⟨(R u63 Z2801 63),Z7463,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4544 u124 124),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1293,(R Z5448 u86 86),Z1293,Z1293⟩,⟨Z2044,(R Z6580 u94 94),Z2044,Z2044⟩,⟨Z3078,(R Z7603 u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4976 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1422,(R (R Z5563 u102 102) u124 124),Z1422,Z1422⟩,⟨(R u43 Z2247 43),(R Z6848 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3465,(R Z7701 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z995,(R Z5216 u86 86),Z995,Z995⟩,⟨(R u63 Z1582 63),(R Z5699 u124 124),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2529 49),Z7247,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,Z7817,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4288,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1166,(R Z5360 u124 124),Z1166,Z1166⟩,⟨Z1849,Z6334,Z1849,Z1849⟩,⟨(R u56 Z2848 56),Z7484,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z455,Z4656,Z455,Z455⟩,⟨Z1318,(R (R Z5473 u86 86) u102 102),Z1318,Z1318⟩,⟨(R u72 Z2082 72),Z6686,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7628,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z776,(R Z4999 u124 124),Z776,Z776⟩,⟨Z1447,(R (R Z5600 u90 90) u102 102),Z1447,Z1447⟩,⟨(R u45 Z2307 45),Z6871,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3521,(R Z7739 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1017,(R Z5241 u90 90),Z1017,Z1017⟩,⟨Z1604,Z5732,Z1604,Z1604⟩,⟨(R u49 Z2578 49),(R Z7402 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4372 u90 90),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1187,(R Z5387 u124 124),Z1187,Z1187⟩,⟨Z1884,Z6426,Z1884,Z1884⟩,⟨(R u56 Z2865 56),(R Z7536 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4934 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1369,(R Z5510 u90 90),Z1369,Z1369⟩,⟨Z2197,Z6785,Z2197,Z2197⟩,⟨Z3283,(R Z7657 u94 94),Z3283,Z3283⟩⟩,⟨⟨Z905,Z5023,Z905,Z905⟩,⟨Z1483,(R (R Z5625 u90 90) u102 102),Z1483,Z1483⟩,⟨(R u45 Z2334 45),Z7103,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3601,Z7768,Z3601,Z3601⟩⟩,⟨⟨Z1033,(R Z5269 u102 102),Z1033,Z1033⟩,⟨Z1630,(R Z5771 u124 124),Z1630,Z1630⟩,⟨Z2652,(R Z7425 u94 94),Z2652,Z2652⟩,Z3858⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4444 u90 90),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1205 56),(R Z5426 u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1965 u6 6),Z6480,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2989 126),Z7577,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z579,(R Z4956 u86 86),Z579,Z579⟩,⟨Z1403,Z5532,Z1403,Z1403⟩,⟨(R u107 Z2229 107),Z6813,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3359,Z7681,Z3359,Z3359⟩⟩,⟨⟨Z968,Z5197,Z968,Z968⟩,⟨Z1524,Z5663,Z1524,Z1524⟩,⟨(R u113 Z2507 113),(R Z7193 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3654,(R Z7787 u94 94),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u81 81) u86 86),(R Z5300 u124 124),(R (R (R Z1089 u69 69) u81 81) u86 86),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5820 u102 102) u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2714 113),(R Z7444 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4224 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1153,(R Z5337 u124 124),Z1153,Z1153⟩,⟨(R u43 Z1801 43),Z6298,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7468,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4568,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5455 u86 86),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2049,(R Z6588 u94 94),Z2049,Z2049⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7612,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4982 u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1428,Z5572,Z1428,Z1428⟩,⟨(R u43 Z2251 43),(R Z6852 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3488,Z7707,Z3488,Z3488⟩⟩,⟨⟨Z999,Z5223,Z999,Z999⟩,⟨Z1586,Z5711,Z1586,Z1586⟩,⟨(R u113 Z2549 113),Z7253,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3724,Z7828,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4320 u86 86) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,Z5368,Z1175,Z1175⟩,⟨Z1856,Z6356,Z1856,Z1856⟩,⟨(R u56 Z2852 56),(R Z7492 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z475,Z4676,Z475,Z475⟩,⟨Z1322,(R (R Z5478 u86 86) u124 124),Z1322,Z1322⟩,⟨Z2102,Z6708,Z2102,Z2102⟩,⟨(R u63 (R Z3235 u47 47) 63),Z7639,(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩,⟨⟨(R u16 Z796 16),Z5005,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5605 u90 90) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6875,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3546,Z7745,Z3546,Z3546⟩⟩,⟨⟨Z1021,Z5248,Z1021,Z1021⟩,⟨Z1612,(R Z5744 u124 124),Z1612,Z1612⟩,⟨(R u113 Z2603 113),Z7412,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩⟩,⟨⟨⟨Z176,Z4396,Z176,Z176⟩,⟨Z1191,(R (R Z5394 u102 102) u124 124),Z1191,Z1191⟩,⟨Z1888,Z6433,Z1888,Z1888⟩,⟨(R u113 Z2928 113),Z7560,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4941,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1387,(R Z5514 u90 90),Z1387,Z1387⟩,⟨(R Z2204 u110 110),Z6789,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R Z5030 u102 102),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1503,(R Z5632 u90 90),Z1503,Z1503⟩,⟨Z2435,Z7133,Z2435,Z2435⟩,⟨Z3611,(R Z7774 u94 94),Z3611,Z3611⟩⟩,⟨⟨Z1037,(R Z5274 u124 124),Z1037,Z1037⟩,⟨(R u16 Z1637 16),(R Z5789 u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7429,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3862⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4472,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u56 Z1214 56),(R (R Z5433 u86 86) u90 90),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,Z6538,Z1996,Z1996⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7588 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z605,(R Z4960 u86 86),Z605,Z605⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u107 Z2234 107),(R Z6820 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3388,Z7686,Z3388,Z3388⟩⟩,⟨⟨Z980,Z5201,Z980,Z980⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5669 u124 124),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u113 Z2512 113),Z7201,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R Z7792 u94 94),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z5315 u86 86),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5840 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2725 113),Z7449,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4072 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4244 u124 124),Z88,Z88⟩,⟨Z1158,(R (R Z5344 u90 90) u102 102),Z1158,Z1158⟩,⟨(R u107 Z1827 107),Z6308,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2839 u127 127),Z7475,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨Z1310,(R Z5459 u86 86),Z1310,Z1310⟩,⟨Z2054,(R Z6600 u94 94),Z2054,Z2054⟩,⟨(R u109 Z3151 109),Z7619,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4986 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1432,(R Z5588 u90 90),Z1432,Z1432⟩,⟨(R u107 Z2272 107),Z6858,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3495,Z7726,Z3495,Z3495⟩⟩,⟨⟨Z1003,Z5228,Z1003,Z1003⟩,⟨(R u63 Z1590 63),Z5718,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2553 113),(R Z7261 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,Z7836,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z156,(R Z4328 u86 86),Z156,Z156⟩,⟨Z1179,Z5375,Z1179,Z1179⟩,⟨Z1863,Z6404,Z1863,Z1863⟩,⟨(R u56 Z2856 56),Z7506,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4922 u86 86),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1326,(R (R (R Z5485 u86 86) u102 102) u124 124),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6742,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7648,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5012,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1466,(R Z5611 u90 90),Z1466,Z1466⟩,⟨(R u109 Z2323 109),Z7070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,Z7758,Z3572,Z3572⟩⟩,⟨⟨Z1025,Z5258,Z1025,Z1025⟩,⟨(R Z1621 u127 127),Z5756,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2616 113),Z7416,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4428 u90 90),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1195,(R Z5409 u124 124),Z1195,Z1195⟩,⟨(R u45 Z1898 45),Z6446,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2949,(R Z7569 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z557 107),Z4945,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,Z5521,Z1391,Z1391⟩,⟨(R u43 Z2214 43),(R Z6797 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3335,Z7669,Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R Z5039 u124 124),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1510,(R (R Z5640 u90 90) u124 124),Z1510,Z1510⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7142 u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3619,(R Z7778 u94 94),Z3619,Z3619⟩⟩,⟨⟨Z1041,Z5280,Z1041,Z1041⟩,⟨(R u16 Z1642 16),Z5796,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7433,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4496,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1232,(R (R Z5437 u86 86) u90 90),Z1232,Z1232⟩,⟨(R Z2018 u47 47),Z6556,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z3063,Z7595,Z3063,Z3063⟩⟩,⟨⟨(R Z614 u80 80),Z4967,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1414,Z5546,Z1414,Z1414⟩,⟨(R u107 Z2239 107),Z6825,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3418,Z7693,Z3418,Z3418⟩⟩,⟨⟨(R Z986 u81 81),(R Z5208 u86 86),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1574,(R Z5677 u124 124),Z1574,Z1574⟩,⟨(R u113 Z2518 113),Z7221,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3683,Z7797,Z3683,Z3683⟩⟩,⟨⟨Z1100,(R (R Z5319 u86 86) u102 102),Z1100,Z1100⟩,⟨Z1731,Z5978,Z1731,Z1731⟩,⟨(R u56 Z2750 56),(R Z7453 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z4092 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4196 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1110,(R Z5327 u90 90),Z1110,Z1110⟩,⟨(R (R Z1780 u66 66) u102 102),Z6006,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z7458 u94 94),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R Z352 u69 69),Z4528,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1254,(R Z5445 u86 86),Z1254,Z1254⟩,⟨Z2032,(R Z6574 u94 94),Z2032,Z2032⟩,⟨Z3075,(R Z7600 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u45 Z634 45),Z4972,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1419,(R Z5556 u124 124),Z1419,Z1419⟩,⟨(R u43 Z2244 43),Z6843,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3439,(R Z7698 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z992,(R Z5213 u86 86),Z992,Z992⟩,⟨(R u63 Z1579 63),(R Z5690 u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2525 49),Z7240,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7811,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4268,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1163,Z5354,Z1163,Z1163⟩,⟨Z1840,Z6328,Z1840,Z1840⟩,⟨(R u56 Z2845 56),Z7480,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4632 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R Z5467 u86 86),Z1315,Z1315⟩,⟨(R u56 Z2063 56),Z6672,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7624,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z773 u80 80),Z4995,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1439,(R (R Z5595 u90 90) u124 124),Z1439,Z1439⟩,⟨(R u45 Z2300 45),Z6865,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3505,(R Z7736 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1008,(R Z5238 u90 90),Z1008,Z1008⟩,⟨Z1600,(R Z5726 u102 102),Z1600,Z1600⟩,⟨(R u113 Z2558 113),Z7398,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3762,Z7845,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z165,(R Z4348 u86 86),Z165,Z165⟩,⟨Z1184,Z5383,Z1184,Z1184⟩,⟨Z1877,(R Z6416 u94 94),Z1877,Z1877⟩,⟨(R u56 Z2861 56),(R Z7533 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z512,(R Z4929 u102 102),Z512,Z512⟩,⟨Z1360,(R (R Z5496 u86 86) u124 124),Z1360,Z1360⟩,⟨Z2177,Z6781,Z2177,Z2177⟩,⟨(R u63 Z3274 63),(R Z7654 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z894,(R Z5018 u124 124),Z894,Z894⟩,⟨Z1477,(R Z5619 u90 90),Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),Z7081,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3582,Z7764,Z3582,Z3582⟩⟩,⟨⟨Z1030,Z5263,Z1030,Z1030⟩,⟨Z1626,(R (R Z5765 u102 102) u124 124),Z1626,Z1626⟩,⟨(R u56 Z2646 56),Z7422,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3847⟩⟩,⟨⟨⟨Z300,(R Z4435 u90 90),Z300,Z300⟩,⟨Z1200,(R (R Z5423 u86 86) u102 102),Z1200,Z1200⟩,⟨Z1955,Z6474,Z1955,Z1955⟩,⟨(R Z2968 u62 62),Z7574,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z573,(R (R Z4953 u86 86) u90 90),Z573,Z573⟩,⟨Z1397,Z5526,Z1397,Z1397⟩,⟨(R u107 Z2226 107),Z6810,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,Z7678,Z3353,Z3353⟩⟩,⟨⟨Z960,Z5194,Z960,Z960⟩,⟨(R Z1517 u94 94),Z5657,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2495 49),Z7190,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3641,(R Z7784 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1067,(R (R Z5289 u102 102) u124 124),Z1067,Z1067⟩,⟨Z1669,(R Z5808 u124 124),Z1669,Z1669⟩,⟨(R u113 Z2708 113),Z7441,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4212,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1150,Z5333,Z1150,Z1150⟩,⟨(R u43 Z1789 43),Z6132,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u63 Z2807 63),Z7464,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u72 Z386 72),Z4556,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5449 u86 86),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2046,(R Z6582 u94 94),Z2046,Z2046⟩,⟨Z3105,(R Z7604 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R Z4979 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1423,Z5566,Z1423,Z1423⟩,⟨(R u43 Z2248 43),(R Z6849 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3471,(R Z7702 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z996,(R Z5217 u86 86),Z996,Z996⟩,⟨Z1583,Z5708,Z1583,Z1583⟩,⟨(R u49 Z2530 49),(R Z7248 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,Z7819,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4296,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z5363,Z1167,Z1167⟩,⟨Z1850,Z6336,Z1850,Z1850⟩,⟨(R u56 Z2849 56),Z7485,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z459,(R Z4661 u124 124),Z459,Z459⟩,⟨Z1319,(R Z5474 u86 86),Z1319,Z1319⟩,⟨(R u72 Z2084 72),Z6688,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u63 Z3220 63),Z7629,(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩,⟨⟨(R u16 Z783 16),Z5002,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1456,(R Z5601 u90 90),Z1456,Z1456⟩,⟨(R u45 Z2309 45),Z6872,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3524,(R Z7740 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z1018,(R Z5242 u90 90),Z1018,Z1018⟩,⟨Z1606,(R Z5735 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z7405,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4376,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1188,(R Z5390 u102 102),Z1188,Z1188⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨(R u56 Z2866 56),(R Z7538 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4937 u86 86),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1383,(R Z5511 u90 90),Z1383,Z1383⟩,⟨Z2201,Z6786,Z2201,Z2201⟩,⟨(R u56 Z3284 56),(R Z7658 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z906,Z5024,Z906,Z906⟩,⟨Z1489,(R (R Z5626 u90 90) u102 102),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7109 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3603,(R Z7771 u94 94),Z3603,Z3603⟩⟩,⟨⟨Z1034,Z5270,Z1034,Z1034⟩,⟨(R u16 Z1631 16),Z5774,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2664,Z7426,Z2664,Z2664⟩,Z3859⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4448 u90 90),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u56 Z1208 56),(R (R Z5428 u86 86) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1966 u6 6),(R Z6500 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7579 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4957 u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1404,Z5533,Z1404,Z1404⟩,⟨(R u107 Z2230 107),Z6814,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3382,Z7682,Z3382,Z3382⟩⟩,⟨⟨Z970,Z5198,Z970,Z970⟩,⟨Z1530,(R Z5664 u102 102),Z1530,Z1530⟩,⟨(R u113 Z2508 113),Z7194,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,(R Z7788 u94 94),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1090 u81 81) u86 86),(R Z5304 u124 124),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5823 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2718 113),Z7445,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4228,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R Z5341 u90 90),Z1154,Z1154⟩,⟨(R u43 Z1802 43),Z6300,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2836 u120 120),Z7469,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4572,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R Z1306 u81 81),(R (R Z5456 u86 86) u102 102),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2050,(R Z6596 u94 94),Z2050,Z2050⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7613,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z724,(R (R Z4983 u90 90) u102 102),Z724,Z724⟩,⟨Z1429,(R Z5574 u124 124),Z1429,Z1429⟩,⟨(R u43 Z2252 43),(R Z6853 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3489,Z7708,Z3489,Z3489⟩⟩,⟨⟨Z1000,Z5224,Z1000,Z1000⟩,⟨(R u63 Z1587 63),Z5712,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2550 113),Z7255,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3733,Z7831,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4324 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1176,(R Z5370 u124 124),Z1176,Z1176⟩,⟨Z1858,Z6364,Z1858,Z1858⟩,⟨(R u56 Z2853 56),Z7497,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z479,(R Z4684 u124 124),Z479,Z479⟩,⟨Z1323,(R (R Z5481 u86 86) u102 102),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6733,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 (R Z3236 u47 47) 63),Z7642,(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z5006,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5608 u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2320 109),Z6877,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3547,Z7746,Z3547,Z3547⟩⟩,⟨⟨Z1022,Z5252,Z1022,Z1022⟩,⟨Z1615,(R Z5753 u102 102),Z1615,Z1615⟩,⟨(R u113 Z2604 113),Z7413,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3803⟩⟩,⟨⟨⟨Z177,Z4404,Z177,Z177⟩,⟨Z1192,(R Z5400 u124 124),Z1192,Z1192⟩,⟨Z1889,Z6434,Z1889,Z1889⟩,⟨(R u113 Z2934 113),Z7565,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4942,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R Z5515 u90 90),Z1388,Z1388⟩,⟨(R Z2206 u110 110),Z6792,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3322,Z7663,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R Z5031 u102 102),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1506,(R Z5633 u90 90),Z1506,Z1506⟩,⟨(R Z2456 u47 47),(R Z7139 u94 94),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3613,(R Z7775 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1038,(R Z5277 u102 102),Z1038,Z1038⟩,⟨Z1638,(R Z5790 u102 102),Z1638,Z1638⟩,⟨(R Z2677 u120 120),Z7430,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4476,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u56 Z1216 56),(R (R Z5434 u86 86) u90 90),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2006,Z6540,Z2006,Z2006⟩,⟨(R u107 Z3041 107),Z7589,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z607,(R Z4961 u86 86),Z607,Z607⟩,⟨Z1410,(R Z5539 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6821,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3403,(R Z7688 u94 94),Z3403,Z3403⟩⟩,⟨⟨(R Z983 u81 81),Z5202,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5672 u102 102),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u113 Z2513 113),Z7215,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R Z7793 u94 94),Z3677,Z3677⟩⟩,⟨⟨Z1096,(R Z5316 u86 86),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5844 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2726 113),Z7450,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4256 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1159,(R Z5345 u90 90),Z1159,Z1159⟩,⟨(R u107 Z1828 107),Z6312,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2841 56),Z7476,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4604,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R (R Z5461 u86 86) u124 124),Z1311,Z1311⟩,⟨(R u56 Z2055 56),Z6609,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z3185 126),Z7620,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4988 u90 90) u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1433,(R Z5589 u90 90),Z1433,Z1433⟩,⟨(R u107 Z2273 107),Z6860,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3496,Z7729,Z3496,Z3496⟩⟩,⟨⟨Z1004,Z5230,Z1004,Z1004⟩,⟨(R u63 Z1591 63),Z5719,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2554 113),(R Z7263 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3758,Z7837,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,(R Z4332 u86 86),Z161,Z161⟩,⟨Z1180,Z5376,Z1180,Z1180⟩,⟨Z1866,Z6406,Z1866,Z1866⟩,⟨(R u56 Z2857 56),Z7507,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4924 u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1327,(R Z5488 u86 86),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6745,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u63 Z3270 63),Z7650,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5013 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1467,(R Z5612 u90 90),Z1467,Z1467⟩,⟨(R u109 Z2324 109),Z7072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3574,Z7759,Z3574,Z3574⟩⟩,⟨⟨Z1026,Z5259,Z1026,Z1026⟩,⟨(R Z1622 u127 127),(R Z5758 u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2617 113),Z7417,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3828⟩⟩,⟨⟨⟨Z187,(R Z4429 u90 90),Z187,Z187⟩,⟨Z1196,(R (R Z5418 u86 86) u90 90),Z1196,Z1196⟩,⟨(R u45 Z1899 45),Z6456,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2956,Z7570,Z2956,Z2956⟩⟩,⟨⟨(R u107 Z558 107),Z4946,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1392,Z5522,Z1392,Z1392⟩,⟨(R u43 Z2222 43),Z6800,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3337,Z7673,Z3337,Z3337⟩⟩,⟨⟨Z936,Z5042,Z936,Z936⟩,⟨(R Z1513 u94 94),(R (R Z5644 u90 90) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7144 u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3620,(R Z7779 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z1044,(R Z5282 u124 124),Z1044,Z1044⟩,⟨Z1647,Z5797,Z1647,Z1647⟩,⟨Z2681,Z7434,Z2681,Z2681⟩,Z3875⟩⟩,⟨⟨⟨Z343,(R Z4504 u124 124),Z343,Z343⟩,⟨(R u72 Z1233 72),(R (R Z5438 u86 86) u90 90),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2020 u47 47),Z6560,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z3067,Z7596,Z3067,Z3067⟩⟩,⟨⟨Z615,Z4968,Z615,Z615⟩,⟨Z1415,(R Z5548 u124 124),Z1415,Z1415⟩,⟨(R u107 Z2240 107),(R Z6830 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3432,Z7694,Z3432,Z3432⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5209 u86 86) u90 90),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1575,(R Z5681 u102 102),Z1575,Z1575⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7227,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3684,Z7798,Z3684,Z3684⟩⟩,⟨⟨Z1102,(R Z5320 u86 86),Z1102,Z1102⟩,⟨Z1742,Z5992,Z1742,Z1742⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z7454 u94 94),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30941 ok30941)
