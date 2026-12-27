import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s30483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304192522305566) (lf 57349) (lf 57349)) (node (lf 130303739125925) (lf 1135043453861691432) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 950363986388828202) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 1098981673909780540) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 4899282953) (lf 918841538581725238) (lf 4899282953) (lf 4899282953)) (node (lf 12550824083) (lf 1080973869248479278) (lf 12550824083) (lf 12550824083)) (node (lf 114912858267791) (lf 6936642379230459625480) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 936845490925207594) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678052057092) (lf 1135039055815114819) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 33539064487979) (lf 9298086856935755857978) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 1071971069651173384) (lf 1007643) (lf 1007643)) (node (lf 16980598971) (lf 8781505966376422457404) (lf 16980598971) (lf 16980598971))) (node (node (lf 855771900802187406) (lf 9150512888952648220702) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362584124) (lf 950350790370050062) (lf 4362584124) (lf 4362584124)) (node (lf 15638241445) (lf 1062937482922655764) (lf 15638241445) (lf 15638241445)) (lf 3162411))) (node (node (node (lf 1597579) (lf 100066497314856) (lf 1597579) (lf 1597579)) (node (lf 26941189349415) (lf 1135007173199233078) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 1071972721602969648) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127393965) (lf 1099008062188847212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476885643) (lf 927848738104918074) (lf 11476885643) (lf 11476885643)) (node (lf 16443220153) (lf 7600896327959819272246) (lf 16443220153) (lf 16443220153)) (node (lf 131955422773448) (lf 6125057697579801018376) (lf 131955422773448) (lf 131955422773448)) (node (lf 13724936103172250681444) (lf 7010564485504485965872) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282224791) (lf 819749700785061918) (lf 12282224791) (lf 12282224791)) (node (lf 9224218816401005428890) (lf 8855365002464456196160) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1024093) (lf 936845488911941644) (lf 1024093) (lf 1024093)) (node (lf 16980549869) (lf 1071984268622545000) (lf 16980549869) (lf 16980549869))) (node (node (lf 10773348921001831055364) (lf 136350985551912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953526449) (lf 950357387842568212) (lf 12953526449) (lf 12953526449)) (node (lf 15638257863) (lf 765703206855852070) (lf 15638257863) (lf 15638257863)) (lf 3162431))) (node (node (node (lf 13221568645) (lf 138549404860456) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 1117009267364134996) (lf 34637770711055) (lf 34637770711055)) (node (lf 486439342458880068) (lf 130856045183086) (lf 486439342458880068) (lf 486439342458880068)) (node (lf 16175194343) (lf 846777896021753892) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080497671) (lf 1080969471201902627) (lf 2080497671) (lf 2080497671)) (node (lf 531458844581576726) (lf 9150485880549023481910) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 134704470204565) (lf 828755799051681800) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147495) (lf 936853187909369904) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 6863008537417445982238) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 8855392030659290234956) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 114359947870222) (lf 876611) (lf 876611)) (lf 2040001)) (node (node (lf 1035927981061849222) (lf 927841584031383592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 14161674400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487591464) (lf 855777398426681386) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3228003))) (node (node (node (lf 11208302727) (lf 116561319460910) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 918836583665713198) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306960629957) (lf 1098994320709419076) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192107217) (lf 8707655927592038826022) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288457225) (lf 1135017070347386952) (lf 3288457225) (lf 3288457225)) (node (lf 135802505322663) (lf 9150449853951027707962) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 855785093397463048) (lf 2023635) (lf 2023635)) (node (lf 8121122920) (lf 855787295641944124) (lf 8121122920) (lf 8121122920))) (node (node (lf 846764701211852940) (lf 7379562407478526738462) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576082975) (lf 1062965519663857672) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 846777894545358862) (lf 1990819) (lf 1990819)) (lf 3326221)) (node (node (lf 10994736874783047434250) (lf 954868679756480552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893181639) (lf 950352991003951142) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 855781796473192498) (lf 7449960491) (lf 7449960491)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 927848736225869854) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 112161729380398) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 1062965521945559082) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314358860) (lf 1062953976402378814) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13422895238) (lf 1080971125167358006) (lf 13422895238) (lf 13422895238)) (node (lf 8929061901273685835922) (lf 1080976068271767598) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 936862535504150670) (lf 765699906710355976) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 846777896424407082) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 86864505929758) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232299) (lf 9150666026733141884986) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056413) (lf 936826797213990924) (lf 2056413) (lf 2056413)) (node (lf 16846315707) (lf 1044949475376562236) (lf 16846315707) (lf 16846315707))) (node (node (lf 12886220958) (lf 9298113863140357341214) (lf 12886220958) (lf 12886220958)) (node (lf 106115691421881) (lf 950362884998135822) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443547845) (lf 8707655917696434176020) (lf 16443547845) (lf 16443547845)) (lf 3309867))) (node (node (node (lf 872488965) (lf 107214866432040) (lf 872488965) (lf 872488965)) (node (lf 34637904994343) (lf 1116994973712973882) (lf 34637904994343) (lf 34637904994343)) (node (lf 5167996939) (lf 950367285460631602) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007367613317292) (lf 6567788577942053109796) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167489035) (lf 1116994970222805027) (lf 5167489035) (lf 5167489035)) (node (lf 16443220133) (lf 9297996782744185028662) (lf 16443220133) (lf 16443220133)) (node (lf 679955) (lf 828752500516749320) (lf 679955) (lf 679955)) (node (lf 16980549875) (lf 114361558761520) (lf 16980549875) (lf 16980549875))) (node (node (lf 180244) (lf 954857689606422558) (lf 180244) (lf 180244)) (node (lf 173727132655674) (lf 9150539929242110165056) (lf 173727132655674) (lf 173727132655674)) (node (lf 14832804045) (lf 936852085981806604) (lf 14832804045) (lf 14832804045)) (lf 2056431)) (node (node (lf 1026915284114751620) (lf 105557411610664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1597507) (lf 116012436586516) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 846768000148668454) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 107214867365946) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1135043457082949752) (lf 1450033) (lf 1450033)) (node (lf 486439342458830860) (lf 116012436914236) (lf 486439342458830860) (lf 486439342458830860)) (node (lf 16040911055) (lf 8707709969688055742500) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789794827) (lf 1116998271643877440) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107957927) (lf 8855364996966898057270) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 828759097586614280) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 8707746005082144538672) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550660251) (lf 7822239229252087496734) (lf 12550660251) (lf 12550660251)) (node (lf 1548461) (lf 950337595827666952) (lf 1548461) (lf 1548461)) (node (lf 1925349) (lf 1098966279539032078) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 57727112241189) (lf 1135007169977434152) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907571875973) (lf 950350791846445092) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 801737501433020464) (lf 132506789388489) (lf 132506789388489)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 138549404860462) (lf 13355835527) (lf 13355835527)) (node (lf 16107700401) (lf 1116994970222805038) (lf 16107700401) (lf 16107700401)) (node (lf 8117504253868195217548) (lf 1071984268823871592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194289) (lf 1044936279760633894) (lf 16175194289) (lf 16175194289))) (node (node (lf 3221340168) (lf 1080976073842098252) (lf 3221340168) (lf 3221340168)) (node (lf 9076626847213796245654) (lf 7822320309438543102010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 1062950676256882696) (lf 2023575) (lf 2023575)) (node (lf 16712114393) (lf 1062952878501363772) (lf 16712114393) (lf 16712114393))) (node (node (lf 990895282853150860) (lf 8855301933377975222302) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691405471) (lf 950356287794053132) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852597349) (lf 8560136005003482988558) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 129205167038635) (lf 927851479636181032) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 950362886608748582) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 104465953980478) (lf 15906726059) (lf 15906726059)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 1116979577060089886) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 136350985551918) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 101166881595440) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307900154029) (lf 127557308776552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 864793393975787578) (lf 2885787659) (lf 2885787659)) (node (lf 16443187379) (lf 1135020364117164078) (lf 16443187379) (lf 16443187379)) (node (lf 114912858317001) (lf 846764700003172360) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 7010609518202224869418) (lf 2007157) (lf 2007157))) (node (node (lf 253975) (lf 900806791724859422) (lf 253975) (lf 253975)) (node (lf 103916399648939) (lf 7600959383852160712768) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 855771899526365196) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 8707908141265799938108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 417827) (lf 11543101480) (lf 417827) (lf 417827)) (node (lf 106115691323553) (lf 1044951121556996110) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 792723705108496420) (lf 7449944167) (lf 7449944167)) (lf 3195187))) (node (node (node (lf 2483134469) (lf 109964249595944) (lf 2483134469) (lf 2483134469)) (node (lf 61027123601455) (lf 1080969475228827712) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772262603) (lf 1071972721737187378) (lf 15772262603) (lf 15772262603)) (node (lf 62129856897103) (lf 8560036937906308562980) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13758472331) (lf 900827140743299136) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675520901268) (lf 7822284278442500816950) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 7010609521500759752752) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 819741997224280094) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 9298276011418640646208) (lf 12953559227) (lf 12953559227)) (node (lf 1810637) (lf 738678309348737038) (lf 1810637) (lf 1810637)) (lf 16846348479)) (node (node (lf 88859811120685952419553314) (lf 116553870065704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1098994317488193556) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 1044926383753330726) (lf 66528037642341) (lf 66528037642341)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 107214597963822) (lf 1006706695) (lf 1006706695)) (node (lf 4362477615) (lf 918834384642424878) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871749) (lf 1098994320172548156) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946225) (lf 6936741474914936373286) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955783) (lf 1135012667535679552) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107859607) (lf 9150666024534118629430) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 936845488643506184) (lf 581655) (lf 581655)) (node (lf 2023655) (lf 1098992670099800112) (lf 2023655) (lf 2023655))) (node (node (lf 10805797005) (lf 7084387480700872769566) (lf 10805797005) (lf 10805797005)) (node (lf 35738356244535) (lf 950352988990685192) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 6936741461720796839950) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 26940786647049) (lf 927843783054671912) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 116010826104868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664621465828) (lf 882802294725836848) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195245))) (node (node (node (lf 1122313) (lf 878304194132918326) (lf 1122313) (lf 1122313)) (node (lf 63225878470707) (lf 927847081589604398) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707854109071898083468) (lf 828739306377019400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057856689) (lf 8560136018197622521894) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422740499) (lf 1080977173353726030) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 7600977394952135344186) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 936852085713371144) (lf 16711885001) (lf 16711885001)) (node (lf 16711884985) (lf 114361961480254) (lf 16711884985) (lf 16711884985))) (node (node (lf 34086941048846) (lf 7822320294045380313118) (lf 34086941048846) (lf 34086941048846)) (node (lf 12953575583) (lf 950367282910494732) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 1062963870799069198) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 1053936882281627786) (lf 1080976068271767592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 40136872591368) (lf 1044951123167608870) (lf 40136872591368) (lf 40136872591368)) (node (lf 16846250155) (lf 129754721419372) (lf 16846250155) (lf 16846250155)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 11544059944) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 918834391085056054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 950367285326413872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 1062977066146562152) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 900827140340645946) (lf 11476770955) (lf 11476770955)) (node (lf 16443138213) (lf 1135043453861691438) (lf 16443138213) (lf 16443138213)) (node (lf 1080978823360118984) (lf 1044923083607834632) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 68727597867109) (lf 8707718980185845383210) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691241495) (lf 1080950779504033822) (lf 3691241495) (lf 3691241495)) (node (lf 7010609527555859234970) (lf 7822338327135587500096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126020867216195738) (lf 936842190377009164) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 563017030879117372) (lf 1044949475510779966) (lf 563017030879117372) (lf 563017030879117372))) (node (node (lf 1466531) (lf 109962706092072) (lf 1466531) (lf 1466531)) (node (lf 12953559225) (lf 950349691261059092) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 114360216453156) (lf 7449927719) (lf 7449927719)) (lf 3178813))) (node (node (node (lf 4630814725) (lf 131952334995496) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 1135017068803883080) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 116011631575108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666995246) (lf 7010555471708161441828) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891447050372) (lf 927847081589604387) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 7527172402059630149686) (lf 1499191) (lf 1499191)) (node (lf 414377900465750036) (lf 6936723444023752441864) (lf 414377900465750036) (lf 414377900465750036)) (node (lf 16443547861) (lf 8707709976285125509168) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959644179) (lf 918821190502826014) (lf 3959644179) (lf 3959644179)) (node (lf 1548475) (lf 9298086864632337252424) (lf 1548475) (lf 1548475)) (node (lf 942181) (lf 801728704132038670) (lf 942181) (lf 942181)) (lf 2072825)) (node (node (lf 127005875298439) (lf 837769590141796392) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 116010289201200) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 792727003643379754) (lf 66527500509225) (lf 66527500509225)) (lf 3342667))) (node (node (node (lf 2617434119) (lf 107215269134382) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446953) (lf 1116992771199516718) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323589) (lf 1098994320306765886) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129789796400) (lf 7010555472807673069606) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 113260302033034) (lf 927851487487967304) (lf 113260302033034) (lf 113260302033034)) (node (lf 135802505322675) (lf 7527136375461634375738) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777863) (lf 828760197098258440) (lf 1777863) (lf 1777863)) (node (lf 66528440393833) (lf 114361558777906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832378005) (lf 7822257243650597011486) (lf 14832378005) (lf 14832378005)) (node (lf 35738356211743) (lf 950362884595482632) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 7231916388498450808846) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 3837138962656239321096) (lf 1135009369000722472) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 5302198343) (lf 1044951123033391140) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 1071953479075741744) (lf 1925227) (lf 1925227)) (lf 3342701))) (node (node (node (lf 73733) (lf 878307492667850806) (lf 73733) (lf 73733)) (node (lf 11289920815357025861650) (lf 1135012667535654958) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 60478441734158) (lf 828740405888663560) (lf 60478441734158) (lf 60478441734158)) (node (lf 16175145137) (lf 8560145025396877279270) (lf 16175145137) (lf 16175145137))) (node (node (lf 7748434236364146507923) (lf 1117009268907638868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 9298077849736501100602) (lf 34638710399027) (lf 34638710399027)) (node (lf 680011) (lf 936853185225015304) (lf 680011) (lf 680011)) (node (lf 8389615675) (lf 1071984267011932264) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014166282383) (lf 7822338308443889827870) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292319) (lf 1071972719187050508) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 792721505279934484) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 97318390292621) (lf 1135020364117164072) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 950356289807319082) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 114361827065916) (lf 68727060930667) (lf 68727060930667)) (lf 107213927727134))))) (node (node (node (node (node (lf 90117) (lf 878307491057238046) (lf 90117) (lf 90117)) (node (lf 130304812884139) (lf 100067101294638) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013061) (lf 950367284923760682) (lf 119311039013061) (lf 119311039013061)) (node (lf 13429788193594314408036) (lf 882809991307231294) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9195012228) (lf 927848737836482614) (lf 9195012228) (lf 9195012228)) (node (lf 16308986035) (lf 1117002666804314158) (lf 16308986035) (lf 16308986035)) (node (lf 131405666967695) (lf 936830095480487944) (lf 131405666967695) (lf 131405666967695)) (node (lf 4501537042520552914994) (lf 8707655929791062081578) (lf 4501537042520552914994) (lf 4501537042520552914994))) (node (node (lf 1220755) (lf 1135039060579942512) (lf 1220755) (lf 1220755)) (node (lf 33539064487963) (lf 8855392020763685584954) (lf 33539064487963) (lf 33539064487963)) (node (lf 549489737577611290) (lf 1098992667415445512) (lf 549489737577611290) (lf 549489737577611290)) (node (lf 2056435) (lf 936856487249608764) (lf 2056435) (lf 2056435))) (node (node (lf 855771900802154638) (lf 9298086841542593069086) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738289143856) (lf 950352989393338382) (lf 35738289143856) (lf 35738289143856)) (node (lf 16443613413) (lf 6936723450620822208532) (lf 16443613413) (lf 16443613413)) (lf 3195179))) (node (node (node (lf 1597587) (lf 100060054863912) (lf 1597587) (lf 1597587)) (node (lf 34637904994347) (lf 900822191598796858) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 1098994319367241776) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 1099009161700474990) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 954865381221548067) (lf 13624500363) (lf 13624500363)) (node (lf 12416491669) (lf 7822257256844736544822) (lf 12416491669) (lf 12416491669)) (node (lf 131955422757064) (lf 6272631650169745866760) (lf 131955422757064) (lf 131955422757064)) (node (lf 13724936101522781798484) (lf 936846590839504944) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 837764099294576670) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 9150512907644345892928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 828760197366693900) (lf 6241820749) (lf 6241820749)) (node (lf 16980549821) (lf 1071986467645800556) (lf 16980549821) (lf 16980549821))) (node (node (lf 1315106069256880132) (lf 138550008840232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953526433) (lf 116010825973780) (lf 12953526433) (lf 12953526433)) (node (lf 15638257831) (lf 792724804620124198) (lf 15638257831) (lf 15638257831)) (lf 3211583))) (node (node (node (lf 10000375941) (lf 138551552344104) (lf 10000375941) (lf 10000375941)) (node (lf 61027123585063) (lf 1135023665873649748) (lf 61027123585063) (lf 61027123585063)) (node (lf 414373501882368012) (lf 134154580066420) (lf 414373501882368012) (lf 414373501882368012)) (node (lf 132507192058063) (lf 1044936279626416164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3154370575) (lf 1080969471201927232) (lf 3154370575) (lf 3154370575)) (node (lf 531454995955236886) (lf 9298059833138968330294) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 9003002018649834406084) (lf 6936741458422261956616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 8560145030894435418160) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 7084369466302363254814) (lf 1532059) (lf 1532059)) (node (lf 1581245) (lf 9150539935839179931724) (lf 1581245) (lf 1581245)) (node (lf 942147) (lf 1044923084010487822) (lf 942147) (lf 942147)) (lf 1974465)) (node (node (lf 1035927981061849222) (lf 954863182198259752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 129756533358700) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205353373736) (lf 114360619106346) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 131954482479150) (lf 13355786375) (lf 13355786375)) (node (lf 12886352044) (lf 927843783054671918) (lf 12886352044) (lf 12886352044)) (node (lf 130305886822541) (lf 129756533751916) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194345) (lf 8560090982201348735014) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288440841) (lf 927853686511222860) (lf 3288440841) (lf 3288440841)) (node (lf 7010591510958326464662) (lf 9298023806540972556346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 882806691161735176) (lf 1728663) (lf 1728663)) (node (lf 16712130793) (lf 882808893406216252) (lf 16712130793) (lf 16712130793))) (node (node (lf 990895282853200020) (lf 7527136360068471586846) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638307647519) (lf 1071972718918615048) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 882806691564388366) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 10994736881380117200906) (lf 1080969471201902632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503794375) (lf 950356289538883622) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 114361155977266) (lf 16040960235) (lf 16040960235)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333990141982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 113261241024558) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 1071972721200316458) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 1071961175657136190) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13422895236) (lf 1116999922186387510) (lf 13422895236) (lf 13422895236)) (node (lf 12685090995) (lf 1117004865827602478) (lf 12685090995) (lf 12685090995)) (node (lf 1071971074416656526) (lf 792721504474628104) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880243) (lf 855785095679164458) (lf 16577880243) (lf 16577880243))) (node (node (lf 1745045) (lf 819741997224230942) (lf 1745045) (lf 1745045)) (node (lf 34638576115755) (lf 9298239979323086733370) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 747685508469276684) (lf 1810587) (lf 1810587)) (node (lf 16846250171) (lf 1062963873886076988) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 9150666011339979096094) (lf 303139) (lf 303139)) (node (lf 106115691421857) (lf 950363984509779982) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 936852086518677524) (lf 16443547813) (lf 16443547813)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 105557411561507) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 1135009372222488634) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295691) (lf 116012436832306) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999))) (node (node (lf 5167489029) (lf 1116994970222878778) (lf 5167489029) (lf 5167489029)) (node (lf 16443023509) (lf 7379562420672666271798) (lf 16443023509) (lf 16443023509)) (node (lf 1745107) (lf 6936714436824497684488) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 1044936280431722544) (lf 16443662549) (lf 16443662549))) (node (node (lf 1476558856) (lf 1080958479173025822) (lf 1476558856) (lf 1476558856)) (node (lf 1423205656265465914) (lf 9298113881832055013440) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16980353237) (lf 8707709956493916209164) (lf 16980353237) (lf 16980353237)) (lf 2056383)) (node (node (lf 1368103) (lf 109955994992680) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1044951121959649300) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 855775199403425830) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 131952938975267) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 837769590141796398) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082885) (lf 1044951124644003900) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796814) (lf 8781496945983028166692) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43432789794823) (lf 1116998268757762112) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015777091751) (lf 9298086854736732602422) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 6936768480020026228744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1044949474571255856) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 8855256897381701435422) (lf 12550627475) (lf 12550627475)) (node (lf 2072765) (lf 950340894362599432) (lf 2072765) (lf 2072765)) (node (lf 1990885) (lf 6936714440123032567822) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 26940786663433) (lf 864793387331960872) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 950352990869733412) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 101166882226224) (lf 136904835899593) (lf 136904835899593)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 138546787147822) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685164) (lf 1135009369000722478) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707800064226900869260) (lf 1099005866588143720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 7010609516003201613862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3221323784) (lf 1117004870861127756) (lf 3221323784) (lf 3221323784)) (node (lf 9076653869361651826838) (lf 8855337977568157040698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004269683425430) (lf 1071957875511640072) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712114361) (lf 1071960077756121148) (lf 16712114361) (lf 16712114361))) (node (node (lf 1302559) (lf 9150449838557864919070) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 950357387305697292) (lf 12953575611) (lf 12953575611)) (node (lf 7047258181) (lf 8707709957593427836942) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 129204227498123) (lf 1117002666804314152) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646665) (lf 950363986120392742) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 107764488863812) (lf 16846282987) (lf 16846282987)) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 1116999920575774750) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 138550008840238) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 116010826203184) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 129756332032108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 12685041829) (lf 1135023662652096558) (lf 12685041829) (lf 12685041829)) (node (lf 132505178595533) (lf 855771899257929736) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727597867123) (lf 936852087995072554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 188423) (lf 918821190502776862) (lf 188423) (lf 188423)) (node (lf 105015911276715) (lf 8855337980866691924032) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 114359947853836) (lf 2056395) (lf 2056395)) (node (lf 563017031416119388) (lf 8781695117560772362300) (lf 563017031416119388) (lf 563017031416119388))) (node (node (lf 1351843) (lf 100067101294632) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 1062965520066510862) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 101166076919844) (lf 7047274567) (lf 7047274567)) (lf 3227955))) (node (node (node (lf 4630618117) (lf 112163272884264) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 1116998272247857216) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 1098994319501459506) (lf 13758980235) (lf 13758980235)) (node (lf 62129856897071) (lf 8560054952304818077732) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11610988677) (lf 918839888039215168) (lf 11610988677) (lf 11610988677)) (node (lf 1098979476094877844) (lf 8855301946572114755638) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 7231970450385677025328) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080595987) (lf 837756396002197534) (lf 2080595987) (lf 2080595987)) (node (lf 106115557187757) (lf 7822347338732888768584) (lf 106115557187757) (lf 106115557187757)) (node (lf 2072797) (lf 747685508603494414) (lf 2072797) (lf 2072797)) (lf 16846282943)) (node (node (lf 88859811084653856798556166) (lf 131948911902760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 116009483894820) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1062940782262845478) (lf 66528037642313) (lf 66528037642313)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 102265520603182) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446959) (lf 927841584031383598) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 116012436930622) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 8560054953404329705510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86871016292486) (lf 1135014321366990912) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669479) (lf 9298239977124063477814) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 8560081958509419560968) (lf 974871) (lf 974871)) (node (lf 2023607) (lf 9003074054247129382960) (lf 2023607) (lf 2023607))) (node (node (lf 10403094669) (lf 7379535385880762466334) (lf 10403094669) (lf 10403094669)) (node (lf 35738356244527) (lf 950356287525617672) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 936842190511226894) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 57727649128485) (lf 954865381221548072) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 114361021759536) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244397))) (node (node (node (lf 73735) (lf 864791188308672547) (lf 73735) (lf 73735)) (node (lf 11289668611578869858322) (lf 954868679756480558) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1695823) (lf 6936606350433440595976) (lf 1695823) (lf 1695823)) (node (lf 16175177937) (lf 8707709970787567370278) (lf 16175177937) (lf 16175177937))) (node (node (lf 3025491222364862709779) (lf 1117005970372755534) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 16711688377) (lf 7822338323837052616762) (lf 16711688377) (lf 16711688377)) (node (lf 136354006204616) (lf 8560136001704948105224) (lf 136354006204616) (lf 136354006204616)) (node (lf 136904835801273) (lf 1098982775032021054) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34086941016078) (lf 8855337962174994251806) (lf 34086941016078) (lf 34086941016078)) (node (lf 105015911309471) (lf 116012436520972) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693605) (lf 1071971070053826574) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 8633913990596238000266) (lf 1117004865827602472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57179504164872) (lf 1062965521677123622) (lf 57179504164872) (lf 57179504164872)) (node (lf 15772246187) (lf 134152767930484) (lf 15772246187) (lf 15772246187)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 10939121704) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 954863188104085558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 116012436815920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 1071984265401319528) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 918841538850160698) (lf 13624254603) (lf 13624254603)) (node (lf 16443138197) (lf 7084387493895012302902) (lf 16443138197) (lf 16443138197)) (node (lf 114912791199944) (lf 1062937482117349384) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727597867093) (lf 936856486041649194) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546515) (lf 1116979577059868702) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029098) (lf 8855355995265201438784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 828759097855049740) (lf 1810525) (lf 1810525)) (node (lf 563013732344234044) (lf 1071971073275052094) (lf 563013732344234044) (lf 563013732344234044))) (node (node (lf 1351717) (lf 112161729380392) (lf 1351717) (lf 1351717)) (node (lf 12953559217) (lf 950350790772703252) (lf 12953559217) (lf 12953559217)) (node (lf 6912794663) (lf 1044925284241702948) (lf 6912794663) (lf 6912794663)) (lf 3195197))) (node (node (node (lf 9463472261) (lf 131954482479144) (lf 9463472261) (lf 9463472261)) (node (lf 34637770743823) (lf 954875282731991116) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 14161674424) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 936845490522554404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 927847087293972544) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 7600959378354602573878) (lf 34638307680295) (lf 34638307680295)) (node (lf 522468140014780436) (lf 936839991085285384) (lf 522468140014780436) (lf 522468140014780436)) (node (lf 9298276040563618513108) (lf 8781496952580097933360) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959644171) (lf 1080950779504082974) (lf 3959644171) (lf 3959644171)) (node (lf 16980091067) (lf 8855392028460266979400) (lf 16980091067) (lf 16980091067)) (node (lf 827459) (lf 101165808336910) (lf 827459) (lf 827459)) (lf 2072817)) (node (node (lf 100066766635142) (lf 864791188308672552) (lf 100066766635142) (lf 100066766635142)) (node (lf 55531042086981) (lf 14161477792) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751488355205487820840) (lf 801734202898137130) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 109964249595950) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 1135007169977434158) (lf 7583703081) (lf 7583703081)) (node (lf 114912724033677) (lf 116012436979780) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129655578672) (lf 7231916401692590342182) (lf 62129655578672) (lf 62129655578672))) (node (node (lf 113260302033030) (lf 954873085252239432) (lf 113260302033030) (lf 113260302033030)) (node (lf 100617327796375) (lf 7600923351756606799930) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 936846588155150344) (lf 2023641) (lf 2023641)) (node (lf 66528373276776) (lf 1062950679075455026) (lf 66528373276776) (lf 66528373276776))) (node (node (lf 12684894349) (lf 8855274911780210950174) (lf 12684894349) (lf 12684894349)) (node (lf 35738356146207) (lf 950367282642059272) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 936845489046159374) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 1400875) (lf 900825483422728232) (lf 1400875) (lf 1400875)) (node (lf 6912860231) (lf 1062965521542905892) (lf 6912860231) (lf 6912860231)) (node (lf 7449976939) (lf 1098975076840013872) (lf 7449976939) (lf 7449976939)) (lf 3162479))) (node (node (node (lf 335881) (lf 900819991971561526) (lf 335881) (lf 335881)) (node (lf 12550856883) (lf 918844280247222318) (lf 12550856883) (lf 12550856883)) (node (lf 60478441701390) (lf 6936615357632695353352) (lf 60478441701390) (lf 60478441701390)) (node (lf 132506789224625) (lf 1071971071664439334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 1135023667417153620) (lf 1220629) (lf 1220629)) (node (lf 34638710399019) (lf 7822347331036307374138) (lf 34638710399019) (lf 34638710399019)) (node (lf 679963) (lf 936856483759947784) (lf 679963) (lf 679963)) (node (lf 2072827) (lf 1071986466035187820) (lf 2072827) (lf 2072827))) (node (node (lf 105014031999119) (lf 8855355976573503766558) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144299327646) (lf 1098994316951322636) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15906709733) (lf 846764700808478740) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 130304007577771) (lf 1080980466318344232) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 950357389318963242) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 1044938478381236284) (lf 62129722712141) (lf 62129722712141)) (lf 107212987285534))))) (node (node (node (node (node (lf 90119) (lf 900827138461597726) (lf 90119) (lf 90119)) (node (lf 130303739125901) (lf 102266124582958) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 116012436766762) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429734148749317144652) (lf 114361961283646) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 109960357789828) (lf 954870335600754742) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619585683) (lf 1135017065582231598) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 738678308946083848) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 8560090984400371990570) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 1135043458626453624) (lf 14295408787) (lf 14295408787)) (node (lf 67624059232307) (lf 9150539925943575281722) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810643) (lf 720654015100207116) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 8707746011679214305340) (lf 2056427) (lf 2056427))) (node (node (lf 855771350710796430) (lf 8855392005370522796062) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362584112) (lf 950357387439915022) (lf 4362584112) (lf 4362584112)) (node (lf 15906676933) (lf 6936768486617095995412) (lf 15906676933) (lf 15906676933)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 107214597963816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 954865387127341114) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 116010826219570) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167084) (lf 6272640672762163413028) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 954870335869190202) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443187365) (lf 8855274924974350483510) (lf 16443187365) (lf 16443187365)) (node (lf 696403) (lf 6493992579054663139336) (lf 696403) (lf 696403)) (node (lf 13724936103172250566740) (lf 8707664940288851722288) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 819742003734659206) (lf 900814494077878302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 9298086860234290741312) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 846777894411141132) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 1099008065410072684) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11611185285) (lf 100059182383144) (lf 11611185285) (lf 11611185285)) (node (lf 12953460897) (lf 950362885400789012) (lf 12953460897) (lf 12953460897)) (node (lf 16040911015) (lf 801732003874881574) (lf 16040911015) (lf 16040911015)) (lf 3244351))) (node (node (node (lf 11074117765) (lf 11543101475) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1117024660526923888) (lf 61026049777679) (lf 61026049777679)) (node (lf 486431095920295948) (lf 950363987596787772) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 16175194319) (lf 936852087592419364) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301854223) (lf 1080971125838446656) (lf 5301854223) (lf 5301854223)) (node (lf 531458844581478422) (lf 7822338321638029361206) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 8117540287063797563540) (lf 936842190108573704) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 8707718983484380266544) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579283) (lf 7379517371482252951582) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 9298113888429124780108) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1062937482520002574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 138555110064320)) (node (node (lf 26940786663461) (lf 1080963973643681832) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 130856044986478) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 1044928582776586282) (lf 132506789404873) (lf 132506789404873)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 136350381572142) (lf 10134610055) (lf 10134610055)) (node (lf 16107577516) (lf 954865381221548078) (lf 16107577516) (lf 16107577516)) (node (lf 130306960629901) (lf 134154580263028) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192074449) (lf 846777896155971622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 939622408) (lf 954875282128011340) (lf 939622408) (lf 939622408)) (node (lf 9076653869361651925158) (lf 7527172404258653405242) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 114361558433800) (lf 2023623) (lf 2023623)) (node (lf 16712130745) (lf 114361827262524) (lf 16712130745) (lf 16712130745))) (node (node (lf 990895282853200012) (lf 7600923336363444011038) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11732417495893935570990) (lf 1098994316682887176) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1876069) (lf 1098979473678565390) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 90068884532267569981440010) (lf 1116998268757737512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512007) (lf 950357389050527782) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 1044932980823097394) (lf 16846266603) (lf 16846266603)) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 1080971123556745246) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 116559775957038) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 1098994318964588586) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 1098982773421408318) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 1135014320695902262) (lf 1138699) (lf 1138699)) (node (lf 12416606373) (lf 1135019264605519918) (lf 12416606373) (lf 12416606373)) (node (lf 1071971074416623758) (lf 801728703729385480) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846315699) (lf 114361558712362) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 837756396002148382) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559987) (lf 9298276008120105762874) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728715) (lf 792721504743063564) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1071971073140834364) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 9298239963929923944478) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 950367283044712462) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 8707709960891962720276) (lf 15369543845) (lf 15369543845)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 105564055535656) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 900825490133680192) (lf 61026184060967) (lf 61026184060967)) (node (lf 99740291179273090748661770) (lf 1044951123972915250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 6936723459416915230756) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1207006482449645572) (lf 1116999922454822970) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 846777896962130068) (lf 7527136373262611120182) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728707) (lf 936838891573641224) (lf 1728707) (lf 1728707)) (node (lf 139104933028053) (lf 1062950678941237296) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 180232) (lf 1116987276192055326) (lf 180232) (lf 180232)) (node (lf 173731159187514) (lf 9150666030031676768320) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810645) (lf 8781496932788888633356) (lf 1810645) (lf 1810645)) (lf 2023615)) (node (node (lf 30239724216359) (lf 112155286683688) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 1062965520469164052) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 882796797167697958) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 13221798021) (lf 131952938975299) (lf 13221798021) (lf 13221798021)) (node (lf 3288719401) (lf 864791188308672558) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 1062965523153518652) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 8560145024297365651492) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 1116999922857476160) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091735) (lf 8855392018564662329398) (lf 105015777091735) (lf 105015777091735)) (node (lf 680007) (lf 7010555456314998652936) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 1062963873080770608) (lf 2023667) (lf 2023667))) (node (node (lf 12550627467) (lf 9150404802561591132190) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 950349690455752712) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 6936723447322287325198) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 57727649128487) (lf 900822184887795752) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172896167502018) (lf 950356289404665892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803273) (lf 846773497706807344) (lf 136905372803273) (lf 136905372803273)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 138551552344110) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 900825483422728238) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1099008065611399276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177961) (lf 7231970444888118886438) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 1135019269370642508) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9150485882748046737466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1098979473275912200) (lf 14564368585) (lf 14564368585)) (node (lf 16712016089) (lf 1098981675520393276) (lf 16712016089) (lf 16712016089))) (node (node (lf 17044175241230) (lf 9298023791147809767454) (lf 17044175241230) (lf 17044175241230)) (node (lf 106115691372703) (lf 116010825908236) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 8781496933888400261134) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 837764100167843978) (lf 1135017065582231592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 950367284655325222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 13960151200) (lf 16040943819) (lf 16040943819)) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 1135014319085289502) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 837769597792239670) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 950362887279837232) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091597) (lf 130855843659886) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 900822184887795747) (lf 9597722763) (lf 9597722763)) (node (lf 16443220147) (lf 1117024657037197358) (lf 16443220147) (lf 16443220147)) (node (lf 132505178595529) (lf 882793497022201864) (lf 132505178595529) (lf 132505178595529)) (node (lf 66528306159701) (lf 8707709972986590625834) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 450583) (lf 927828389891735582) (lf 450583) (lf 450583)) (node (lf 102816351084699) (lf 9150485886046581620800) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 1044923083876270092) (lf 1663131) (lf 1663131)) (node (lf 563017031416119356) (lf 8781713131959281877052) (lf 563017031416119356) (lf 563017031416119356))) (node (node (lf 1368227) (lf 102266124582952) (lf 1368227) (lf 1368227)) (node (lf 12953575585) (lf 1071972719321268238) (lf 12953575585) (lf 12953575585)) (node (lf 7047274535) (lf 846766900637040676) (lf 7047274535) (lf 7047274535)) (lf 3277107))) (node (node (node (lf 2483200005) (lf 113262784528424) (lf 2483200005) (lf 2483200005)) (node (lf 34637770743847) (lf 1135012670757371968) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772278987) (lf 116011094704188) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 828759099465662500) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13758472325) (lf 918839882200670272) (lf 13758472325) (lf 13758472325)) (node (lf 1098981675118133396) (lf 9150449851752004452406) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 64327135043605) (lf 6567788562548890320904) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 936852088397725744) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595979) (lf 864777994169073694) (lf 2080595979) (lf 2080595979)) (node (lf 12953559227) (lf 8855365006862502707272) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 765699907113009166) (lf 843877) (lf 843877)) (lf 16577847487)) (node (node (lf 88859811120682653817520134) (lf 136347495284776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 116009618112550) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1071947981517602854) (lf 66528037642281) (lf 66528037642281)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 102259078152238) (lf 4764803079) (lf 4764803079)) (node (lf 7583703087) (lf 954863182198259758) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871693) (lf 1062965523287736382) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695729) (lf 828759099599880230) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927828394254614662) (lf 918844288233209928) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841255) (lf 9298276005921082507318) (lf 105015642841255) (lf 105015642841255)) (node (lf 64876689539094) (lf 8707655911099364409352) (lf 64876689539094) (lf 64876689539094)) (node (lf 16577781943) (lf 846777896961278002) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747853) (lf 7527109338470707314718) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244511) (lf 101164197240840) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 6936768483318561112078) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 57727112224777) (lf 1080966172666970152) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172895966150788) (lf 950363985986175012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664621465800) (lf 1044931881311469616) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260781))) (node (node (node (lf 2751537159) (lf 864791194952532022) (lf 2751537159) (lf 2751537159)) (node (lf 11289920815357227327522) (lf 1080969471201902638) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 60478441734214) (lf 936825697433911304) (lf 60478441734214) (lf 60478441734214)) (node (lf 16175177905) (lf 8781496947082539794470) (lf 16175177905) (lf 16175177905))) (node (node (lf 10134659219) (lf 1135020368882270286) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 8855355991966666555450) (lf 136352328261814) (lf 136352328261814)) (node (lf 761931) (lf 8707709954294892953608) (lf 761931) (lf 761931)) (node (lf 9187586568371679461560) (lf 134154378739828) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521357582479) (lf 9150485867354883948574) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325111) (lf 1044951121422778380) (lf 12819325111) (lf 12819325111)) (node (lf 7852564549) (lf 9003056021156922195982) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 1053944578863022218) (lf 1135019264605519912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57179504148488) (lf 1071972720931880998) (lf 57179504148488) (lf 57179504148488)) (node (lf 9224444023324234301610) (lf 855787294031331388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 136352529055779)))) (node (node (node (node (lf 1204363) (lf 13086605352) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1080963977670688822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 1044951123838697520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 1099005863165591656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 927843783054671907) (lf 11476787339) (lf 11476787339)) (node (lf 12685090981) (lf 7379535399074901999670) (lf 12685090981) (lf 12685090981)) (node (lf 1080978823360118984) (lf 1071944681372106760) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 66528306045013) (lf 1044949474168602666) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159251) (lf 1134993975837786142) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 9150503900445091135552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761941) (lf 6936768482219049484300) (lf 761941) (lf 761941)) (node (lf 16980599029) (lf 1044949475913433156) (lf 16980599029) (lf 16980599029))) (node (node (lf 1315073083908046852) (lf 116559775957032) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12953559201) (lf 950352989795991572) (lf 12953559201) (lf 12953559201)) (node (lf 16040927463) (lf 1062939682751217700) (lf 16040927463) (lf 16040927463)) (lf 3244349))) (node (node (node (lf 10000343173) (lf 136350381572136) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585067) (lf 954876382243618894) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551710789) (lf 127557510299752) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 8560081973902582349860) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080497675) (lf 927848738507571264) (lf 2080497675) (lf 2080497675)) (node (lf 279253416822489110) (lf 7822320307239519846454) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 134704738771141) (lf 8560036922513145774088) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 9002857881465015205936) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 1116979577059917854) (lf 1302683) (lf 1302683)) (node (lf 12685107373) (lf 9150539933640156676168) (lf 12685107373) (lf 12685107373)) (node (lf 876647) (lf 846764700405825550) (lf 876647) (lf 876647)) (lf 2072769)) (node (node (lf 126456052375714) (lf 900819985864507432) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681079912863791333380) (lf 116011094507580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 101166479573034) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 112163272884270) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 864793387331960878) (lf 7583834161) (lf 7583834161)) (node (lf 130306960662733) (lf 1062957271447396420) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192107241) (lf 936845490656772134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1006739465) (lf 1080973874818842696) (lf 1006739465) (lf 1006739465)) (node (lf 135801968418983) (lf 7822284280641524072506) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 8560090965708674318344) (lf 1777815) (lf 1777815)) (node (lf 8121139316) (lf 8707709977384637136946) (lf 8121139316) (lf 8121139316))) (node (node (lf 14832377997) (lf 9150422816960100646942) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148527) (lf 116012436488200) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925283) (lf 8707655914397899292686) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 10994520702000933650442) (lf 918839882200645672) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302181895) (lf 1071972720797663268) (lf 5302181895) (lf 5302181895)) (node (lf 7315742795) (lf 101167016443954) (lf 7315742795) (lf 7315742795)) (lf 3211631))) (node (node (node (lf 598025) (lf 900827140072210486) (lf 598025) (lf 598025)) (node (lf 12282388627) (lf 927851479636181038) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967755) (lf 936826796945555464) (lf 131405666967755) (lf 131405666967755)) (node (lf 16174948529) (lf 6936768498711723900970) (lf 16174948529) (lf 16174948529))) (node (node (lf 5704425491) (lf 1117024662070427760) (lf 5704425491) (lf 5704425491)) (node (lf 34638710399003) (lf 8855364999165921312826) (lf 34638710399003) (lf 34638710399003)) (node (lf 1007691) (lf 1044949471886901256) (lf 1007691) (lf 1007691)) (node (lf 16980599027) (lf 936853188714676284) (lf 16980599027) (lf 16980599027))) (node (node (lf 720663361889681550) (lf 9150503881753393463326) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1581121) (lf 950340894765252622) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 855771900063236116) (lf 16443580645) (lf 16443580645)) (lf 3260711)) (node (node (lf 103915460059301) (lf 1117024657037197352) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035271) (lf 116010826154026) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930661) (lf 1062952876890751036) (lf 68727060930661) (lf 68727060930661)) (lf 819744752982736926))))) (node (node (node (node (node (lf 155655) (lf 918841536971112478) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 109962706092078) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 1044951123436044330) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845590604) (lf 1044939577892864062) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 109960357789828) (lf 1080963977066709046) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213631667) (lf 954875276826345518) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416656582) (lf 747685508200841224) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846332147) (lf 8707664936990316838954) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220741) (lf 94568603516958) (lf 1220741) (lf 1220741)) (node (lf 33539064422427) (lf 9298113878533520130106) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810635) (lf 6936615359831718608908) (lf 1810635) (lf 1810635)) (node (lf 2056379) (lf 8781532987974186729532) (lf 2056379) (lf 2056379))) (node (node (lf 12953329823) (lf 9150539910550412492830) (lf 12953329823) (lf 12953329823)) (node (lf 4362567728) (lf 116010825924622) (lf 4362567728) (lf 4362567728)) (node (lf 15906676901) (lf 936845489448812564) (lf 15906676901) (lf 15906676901)) (lf 3260715))) (node (node (node (lf 1089541) (lf 102265520603176) (lf 1089541) (lf 1089541)) (node (lf 61026184060971) (lf 1080966176693944378) (lf 61026184060971) (lf 61026184060971)) (node (lf 7181279307) (lf 950362887414054962) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368015970476) (lf 6494001601647080685604) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155085) (lf 1080971125435793466) (lf 1155085) (lf 1155085)) (node (lf 12684927125) (lf 9150422830154240180278) (lf 12684927125) (lf 12684927125)) (node (lf 942163) (lf 6567779555349635563528) (lf 942163) (lf 942163)) (node (lf 16712114419) (lf 846777896827060272) (lf 16712114419) (lf 16712114419))) (node (node (lf 1476558856) (lf 918828892587393054) (lf 1476558856) (lf 1476558856)) (node (lf 68723839311931) (lf 8855392024062220468288) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369933) (lf 114361558466572) (lf 8389369933) (lf 8389369933)) (lf 2056439)) (node (node (lf 15369347237) (lf 102258474074152) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 950363984912433172) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16577781927) (lf 101166211137574) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 13087637550) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585039) (lf 1135039059036438640) (lf 61027123585039) (lf 61027123585039)) (node (lf 486439342458880012) (lf 950367286131720252) (lf 486439342458880012) (lf 486439342458880012)) (node (lf 16040943823) (lf 8560136017098110894116) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 1116998268757737507) (lf 5301985295) (lf 5301985295)) (node (lf 105015777091763) (lf 9298077847537477845046) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 8560054936911655288840) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2040055) (lf 936856486444302384) (lf 2040055) (lf 2040055))) (node (node (lf 10671579275) (lf 7527091324072197799966) (lf 10671579275) (lf 10671579275)) (node (lf 16980123837) (lf 9298113889528636407886) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1071944681774759950) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 134154579869812) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 1098971778305130538) (lf 136904835915977) (lf 136904835915977)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 136352529055790) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685164) (lf 1080966172666970158) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898132676) (lf 1062977069569114216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194321) (lf 114361558679590) (lf 16175194321) (lf 16175194321))) (node (node (lf 3221340172) (lf 954875284275494988) (lf 3221340172) (lf 3221340172)) (node (lf 9076653869361651925142) (lf 7600959380553625829434) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 1044936277747367944) (lf 1630359) (lf 1630359)) (node (lf 16712114409) (lf 1044938479991849020) (lf 16712114409) (lf 16712114409))) (node (node (lf 990895282450497676) (lf 7822284265248361283614) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691405495) (lf 950352989259120652) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315726437) (lf 936852086116024334) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 102815948431499) (lf 1135012667535654952) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 116010826121254) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 103366442352700) (lf 15906726091) (lf 15906726091)) (lf 3228021)))) (node (node (node (node (lf 1138821) (lf 1116979577059827742) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 131952938975278) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668971721) (lf 950357389721616432) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127639725) (lf 114362363936836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 864793387331960867) (lf 1006739467) (lf 1006739467)) (node (lf 12416606357) (lf 1117005965339246638) (lf 12416606357) (lf 12416606357)) (node (lf 1071970524325265550) (lf 101165808287752) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056519836713138) (lf 1062950678538584106) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 864777994169024542) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 7527172407557188288576) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056403) (lf 101165808320524) (lf 2056403) (lf 2056403)) (node (lf 68727732019261) (lf 1098992670905106492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 352291) (lf 9298275992726942973982) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 116012436537358) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 747687708834709540) (lf 1892455) (lf 1892455)) (lf 3162419))) (node (node (node (lf 1409392645) (lf 107215269134376) (lf 1409392645) (lf 1409392645)) (node (lf 34637904994319) (lf 954868685662224448) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214411) (lf 1062965522482430002) (lf 13893214411) (lf 13893214411)) (node (lf 62129856929839) (lf 7010510435711887654948) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11610988683) (lf 1135014320964337722) (lf 11610988683) (lf 11610988683)) (node (lf 1098981675520901284) (lf 7600923349557583544374) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 16980582645) (lf 1071957878195994672) (lf 16980582645) (lf 16980582645))) (node (node (lf 163848) (lf 1135001674701570078) (lf 163848) (lf 163848)) (node (lf 173731159212093) (lf 9298239982621621616704) (lf 173731159212093) (lf 173731159212093)) (node (lf 16980353229) (lf 936853185493450764) (lf 16980353229) (lf 16980353229)) (lf 1958079)) (node (node (lf 88858040197222780681601030) (lf 113254932529192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 1071972719723921428) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 114360350670886) (lf 66528037642343) (lf 66528037642343)) (lf 3293509))) (node (node (node (lf 1105927) (lf 136352529481848) (lf 1105927) (lf 1105927)) (node (lf 62125695688745) (lf 900819985864507438) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912724082829) (lf 1071972722408276028) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946281) (lf 6494019617145101828134) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124955787) (lf 1135012667535654947) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505339063) (lf 9298113876334496874550) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 7231916385199915925512) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 1071971072335527984) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805797013) (lf 9297978755151535980574) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 950350789967396872) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 6494019603950962294798) (lf 1876131) (lf 1876131)) (lf 3260675)) (node (node (lf 57727112241161) (lf 918836583665713192) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 950357388916310052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579048063176) (lf 855780696961564720) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 837769597188259894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284424723) (lf 918839882200645678) (lf 32439284424723) (lf 32439284424723)) (node (lf 8707854107422429315212) (lf 720652915320127496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856721) (lf 936852087726637094) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 954876383787122766) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 9298059835337991585850) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 7231970428395444469768) (lf 16711885013) (lf 16711885013)) (node (lf 16712016057) (lf 882809992917844030) (lf 16712016057) (lf 16712016057))) (node (node (lf 34086941048854) (lf 7600959365160463040542) (lf 34086941048854) (lf 34086941048854)) (node (lf 12953575607) (lf 950362884863918092) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 936853185627668494) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 1053944578930204834) (lf 954875276826345512) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57179504164932) (lf 116012436733990) (lf 57179504164932) (lf 57179504164932)) (node (lf 16040943787) (lf 127555698163816) (lf 16040943787) (lf 16040943787)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 11543052323) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 864791195556511798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 950363986791481392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091565) (lf 134154378543220) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 900822190994817082) (lf 10403029131) (lf 10403029131)) (node (lf 12013838485) (lf 1135039055815114798) (lf 12013838485) (lf 12013838485)) (node (lf 132505178579145) (lf 114359947821064) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727329415253) (lf 8781496949281563050026) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691175955) (lf 954849988058611742) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 9298059838636526469184) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 6936723446222775697420) (lf 2056347) (lf 2056347)) (node (lf 563017031415988284) (lf 936856487383826494) (lf 563017031415988284) (lf 563017031415988284))) (node (node (lf 1400995) (lf 105564659515432) (lf 1400995) (lf 1400995)) (node (lf 106115557171377) (lf 1098994317085540366) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927751) (lf 855774099891798052) (lf 7449927751) (lf 7449927751)) (lf 3309875))) (node (node (node (lf 4630683653) (lf 116561319460904) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 954873083708735560) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197963) (lf 116011228921918) (lf 13893197963) (lf 13893197963)) (node (lf 13503521126143666995278) (lf 6936768495413189017636) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13758734477) (lf 918841539252813888) (lf 13758734477) (lf 13758734477)) (node (lf 1098981675520786580) (lf 9298023804341949300790) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 522468140014780484) (lf 828753600028393480) (lf 522468140014780484) (lf 522468140014780484)) (node (lf 16980549845) (lf 8560136023695180660784) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959676955) (lf 900806791724908574) (lf 3959676955) (lf 3959676955)) (node (lf 12685107373) (lf 9150512912042392404040) (lf 12685107373) (lf 12685107373)) (node (lf 876645) (lf 792721504877281294) (lf 876645) (lf 876645)) (lf 137455464202430)) (node (node (lf 88859811120685952352403462) (lf 138546786975784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 116009886548010) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 1098969579281874982) (lf 62129453998121) (lf 62129453998121)) (lf 3293515))) (node (node (node (lf 2617368583) (lf 107214866432046) (lf 2617368583) (lf 2617368583)) (node (lf 4362477609) (lf 1080963973643681838) (lf 4362477609) (lf 4362477609)) (node (lf 121510062301381) (lf 1071972722542493758) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129789829168) (lf 6936768496512700645414) (lf 62129789829168) (lf 62129789829168))) (node (node (lf 113259295359110) (lf 927851485340483656) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841239) (lf 7379562422871689527354) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 9002803816279254106120) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 855785096216035378) (lf 2039929) (lf 2039929))) (node (node (lf 12684894357) (lf 7600896314765679738910) (lf 12684894357) (lf 12684894357)) (node (lf 35738356211759) (lf 116010825875464) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892515) (lf 7010555459613533536270) (lf 1892515) (lf 1892515)) (lf 3326211)) (node (node (lf 57727649128457) (lf 1116994970222805032) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 950367284521107492) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449416) (lf 1062946279820984368) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309933))) (node (node (node (lf 4899020807) (lf 864791188510081078) (lf 4899020807) (lf 4899020807)) (node (lf 11289920813158002606098) (lf 1116998268757737518) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 43435675926542) (lf 720654014831771656) (lf 43435675926542) (lf 43435675926542)) (node (lf 16175145169) (lf 9002857875967457067046) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013707411) (lf 1080980471888609364) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 9150503897146556252218) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 8781496930589865377800) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 1062977067757174888) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282391) (lf 9298059819944828796958) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 1062965519932293132) (lf 12819325087) (lf 12819325087)) (node (lf 7852564517) (lf 747685509006147604) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 97318390292645) (lf 1117005965339246632) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 1098994318696153126) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 882808891795603516) (lf 1941613) (lf 1941613)) (lf 107212987236382)))) (node (node (node (node (lf 1335435) (lf 100059182333987) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1116992774689718326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 1062965522348212272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307497500845) (lf 1071986464424575084) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 927843783054745658) (lf 13624270987) (lf 13624270987)) (node (lf 12685090965) (lf 7527109351664846848054) (lf 12685090965) (lf 12685090965)) (node (lf 131955422773452) (lf 1098966279136378888) (lf 131955422773452) (lf 131955422773452)) (node (lf 68727329300565) (lf 1071971071932874794) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671546503) (lf 94568603566110) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150619963546) (lf 9298077853035035983936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761933) (lf 7010555458514021908492) (lf 761933) (lf 761933)) (node (lf 16980599021) (lf 1062977069367787624) (lf 16980599021) (lf 16980599021))) (node (node (lf 1315106069458231330) (lf 131952938975272) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115288670369) (lf 950356288330924052) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577798375) (lf 1098968479770247204) (lf 16577798375) (lf 16577798375)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 136352529055784) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 1080980470345105492) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 129756533555308) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 8560090981101837107236) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3154239499) (lf 954870336271843392) (lf 3154239499) (lf 3154239499)) (node (lf 531458844581576742) (lf 8855337975369133785142) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 134705007206597) (lf 9002758780282980319240) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147507) (lf 7231979457584931782704) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269907) (lf 1134993975837835294) (lf 1269907) (lf 1269907)) (node (lf 16980091067) (lf 9298239987019668127816) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 855771899660582926) (lf 942187) (lf 942187)) (lf 2040049)) (node (node (lf 126455045701766) (lf 918834384642424872) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115941660810297348) (lf 116011228725310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 846770199171924010) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195235))) (node (node (node (lf 10134560903) (lf 113262784528430) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835161333678120) (lf 900822184887795758) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 130306155323533) (lf 1062965523690389572) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194349) (lf 8560081975002093977638) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288457229) (lf 1117002671837872200) (lf 3288457229) (lf 3288457229)) (node (lf 105015642742935) (lf 8855301948771138011194) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 846777894142705672) (lf 1728711) (lf 1728711)) (node (lf 8121139304) (lf 8707718984583891894322) (lf 8121139304) (lf 8121139304))) (node (node (lf 14832279693) (lf 9297996769550045495326) (lf 14832279693) (lf 14832279693)) (node (lf 34638576148511) (lf 1044951121154342920) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 828760197500911630) (lf 1990851) (lf 1990851)) (lf 3293453)) (node (node (lf 10994736881380318601250) (lf 927847081589604392) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 98531217785703672605851654) (lf 1098994318561935396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 846774597218435122) (lf 7315742763) (lf 7315742763)) (lf 3244399))) (node (node (node (lf 4899282953) (lf 918834390481076278) (lf 4899282953) (lf 4899282953)) (node (lf 16308953267) (lf 954873077803057198) (lf 16308953267) (lf 16308953267)) (node (lf 114912858300559) (lf 720657313366704136) (lf 114912858300559) (lf 114912858300559)) (node (lf 8892402629997261095088) (lf 7010555475006696325162) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704425477) (lf 1135039055815114787) (lf 5704425477) (lf 5704425477)) (node (lf 67624193466427) (lf 9150512904345811009594) (lf 67624193466427) (lf 67624193466427)) (node (lf 614427) (lf 1062963870396416008) (lf 614427) (lf 614427)) (node (lf 16980599019) (lf 8707718990081450033212) (lf 16980599019) (lf 16980599019))) (node (node (lf 855771900802187414) (lf 9298077834343338311710) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356260913) (lf 950349690858405902) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 1044923084413141012) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 95119232770189) (lf 1135039055815114792) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 950362886877184042) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722662989) (lf 1071960076145508412) (lf 62129722662989) (lf 62129722662989)) (lf 878301993499017246))))))
set_option maxRecDepth 524288 in
private def p30483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33fa3a3c74700153dde63e80df18e933f60a5831c9203161c312478f8fde1e723a4c5910ca616ea304c5f10a3111863f787d287ab0ec423183d488a30eac2ba84b5078106a623084510a31009e7dc8d0319ca18240d4804919063ee4681804d19f612d47e08cf1004e003c67281a5051a336c0c880ef02021d8c3a4878f04f20c047dd8cc48fcb1fc43c741a99f72340c67281a90c131a0430441a999ca06a4304c28d19b506a648086091f72340c7e08cf119fe1c442b78f8119063ddc668819104da03bc3f287490f1e09e417c8cf9035216042c68cfd19f619541d58fcf1f2506a67e08cf11f02320c077819104da1f943a4878f04f20c046628fb91a06240467f87110ade064c0d481ff18ea00bc3f584b3096a33ec1d883d50a5e1c945aec51308d91fae35181010eaa1faa3f2cfb91a063f04678890119fe1c442b78f8119061f3c3f286a3096612d467d83b10b1a0f5421d8b5c92033e046418ce51f8233c47dc8d030326161c0d48201051a33147db8cdb031e0c0434080ef04f23ea447fc7930fde1e12304cf81190633947e08cf11f72340c7bb8cd119fe15bc3888fc31fa233f432a8901148e23fc4ff8903051a069c0e68cdb19761a040778fcf1a023e343c787490f9e1f9430486a308763f2a7c6c5a503263e327e7c5db0b223f3a7e8cfc31f72340c7e08cf119fe1c442b78ce51eee160437785d1051a163c2ce8cdb1a023ca40c886810bb624047e7c6030a8a1f3c3f887bc9f873ee46818fc119e233fc388856f1f02320c672864d1f8633f437786631a020a342ed8cdb0c06064434080ef0f9e1d243c7827904ee0be415c8cf9071e0bd27e1cfb91a063f046788cff0e22320c6728f7719a216b433f828d19b6064434080ef0e5e33e417c837f04f20cac7e1878e9f9b1d243cc832c9f1b3e3413b4fcb896612d41ea8cfa9f930ec41ea47518faa1d443cf832e96bb0ec47dc8d031f8233c467f87110ade3ddc668819316ba181c30485d90c9a19547948cfd0b3a158c2e886c51f8f1c0c34747e98b3a17423d6c7ad0fc21fa27e2cf9906553f0e3f887989f830a7467246298bbe063c048843f0c513efe0dd81bd002a15440fa4fbd837a168c67e4fbb83260bdc0f64fb9854a3392314c62903c13ede6628f7719a23d5c1128fb700ce31f27dbccc51eee33440c98f57044e06fc2d28d009f6b15143bc87f30f7d1f663ac87d89f671fc43bb4fb18b3a1b9c2e8477b887602b23a6c74d0ef53ebe3c587c58a8a1d643e24fad8bbe077a7d5c6230f1b17942f3851884bf097c3bb87f10f1906e62b180250372158c01286d502460baa7d4cfa903be31d42ef821319fd3ea604881dc9f4f1de47d2c7f30f053e260c98fa50352151c2a48f889f4b003400781bf0aa207c27d1c78f0fe21f927d0c79906513e7e2f481f09f3b03bc13947958ea21e527cdc14306393e667c787989f2f064c0d44f95876201342c683d09f271cbc6804f91876201342c683d28ed30c4c79d47558eaa1da27c7c7f10f011e463bc87f30f213e3615c81bc800f0644003804f04ee0ae40e04f7b813207c27bbcf7b1eee33927c4c1bf08e300540f8446b88e2141c2354f838b86059a7bdcf7b19f616341058cff040e33c41048c7503ee33140d285df1f02320c7c18cdb0532340c2b78d030e22320c01780910bbe2d747c48f8b8c0e02b43eb875f8f761d7a7c4c3b108760f441ea8f8789da3e1629684c69f0700bc1d88091031e0c0407781e30f021d243ad8763015a040421d84b307a93e061518ce49ef7082463a81f7198a02441058cff0bbe063c1038cf10ae210fc0198f8119b60c040f18f7b0f013e0601983ab052e0a646418d03096a02b41e08f7f8eba3df63f787aa9ef71d247b44f7783263dd467d8f77001e009c0248c83051a0a9414e8cdb1a0633c40c880ef0d0212d408087630e921e3c13c82f7060207b46624f79812202b27bbcf7519f6064c0d482a3051a0a9414e85490aca161c6418cdb1a0633c467f80ef096a064434087110d461f943a4878f04f20bdc18081ef19893dd60c9804d0b1a06a27b9c7d31ee31fbc3b74f6f80ce06fa7b6c4730c6d3dae2b9803503453da63ad80ac8f831d343e085449ecf17bc0f846298c0a1e043f887ce8c4f189c2a486289ecb063c02b82370365036e1dc8cfa81b3036400a80da9ec7014c2ca81b29ec327fc4fe869b13f53d7e05185189ebb1a242be86ba9eb7027c28c4f59813a17a40fa4f559eaa24444ba85b512e504ae268812a9eaf32ec668822119893d567aa891b0b6624627aac5b70b72262a2ebc6770bab175c2a385d49ea719f41344caf839a07146574f51827a05f2204c40907f213aa7a7c5ef0c951c2638587090ac5108630d8185028f051c012441b8842136420d4f4d876213042c483d49e9717b42f585189e9310d428c85eb091d170e09f8141004917062e185350b813d1e0a380a49e8b10942214f43886e123a393c4eb0e4e1462398c4eb0e6214627a0c3e1085e12442444f3f87c2123279ec7010e493cee2f781f4863707b40f881430be217cc28c43198636145c18c4f398bbe180a79bc5910bc218ea30dc11b028a0612306c60d0c36158a79ac60f0c3a158a799c14902fd3cc61ac8f2c9e5f04f40bf4f2d823205ba795c51f08853ca66808cff0ca2334204bc09701361462793c18b0341) (ReplayFast.packedGroup 6 0x406a7bdc5b320861b6a385c51b00b620641b38143066a09ec18c9061063a05943858f7aa037044480d506385ce0b942d28123037d4186284850b06394056252869b09753fce35b84c6982304841bc8f2e8a37146c4cb8ff3120e04448008129132a03ec0a18163064a30427f9c05b02423fcc7974ffda00e0e027f9c37900b5146e4cb805b13362684284850b0a3614b4299899d13461a6c80c89951ffa4052608cff30701205e327871280b7016c1a188169327148438b4817902e268c4cd89a113261b0c60889070232417c36e812d0d221a6c03e899d13323e1e2558f86a0bf03ec0944c11827a016c0c3899b1342264c361905f02c6304436e505f9336268440b89a313261b0c296899d20bb1a6c36e5025894a0ee425b4fcd807602e2608c8171346266c4d0869b0216267240bc73d00b51dde0a190528b371b34368856280b7264c4cd89a1132e1b0c17a811500b6268c36e81290d221a6c07d899d095614b42658f75056e0c9419c90250701016e4c9899700b6241c1ac905c80b71c344c9811513360bd44d089970d86205c09e905f069e0d441ab89950e020cfc39d831d133e09ac136825d0586304475384d50b36016c0d98fcd0eed417e4cb905d8e76267c82dc25d0709416619f831c9f0b12ac7c25057864e0e0282ac2510709414e299834b02c5414603e812ca09f10bc243504d86ee3cca825c5b30dbd41261b39047866a0e9a1b6c13d06d9411603e8c96a087133c1f9504180fa049a81fc4e90d930da479946c58d921b142b14105820a009280bc6a10f3a1f9e3f787e69337266c80b503d885e40ee32284869fff04541af8ffea073061c81c416f826e04441b0816ea0730dc479750378906192a81ac7050e06158a7e3c4af1f8d40ce11f8ebaa0631c1c1bb8736a05f12ac29484c6a05b0ce40b350238956131a261c3c3098540363888dd6a00b12ac2614ff9822240024cdd00d120e0df43638ff90e721cfc4d1899f04d6097481190050e6e18ac32c86570b5a18044cd902d0dea0e1c19283270e2226546118ed1029214c418e8519051e113c0b3502d89ba13c44cc902b80fa03a4814c0bb204f04f40c250058e72268c3838995064e401c8025023869e0ddc811502586a22652045c3e509d50226044800d0115401639f9005070540360888ff32019408e4ca901d864e0e0a807c0bb01d1401e1a989909ff33fe428e8521201d3fe639f8ff90d221d044cb901d133e40644ca9023200e40940a1831d04f6264c1ab89908d4f1a9c3588562a04b267c3a09021132d408e1a790219322407e1298384a03b1bdc3838717064e265280dc16f06c2264280cc6f9064e1c5a80bc741132d40561ba901384f60c72808c11102dd0db61b6812102fd403e4ce86ad134540360b980c31321402e365812104f60bc4173500986e604847995007a00e1acc4ce5005a00a267a803c6911ff940161298990a0070f8420f4ffd8a3a0c941a583391ff940061aa8fff826e05ba7fec9a3132a3fee37c87169ff31abc4d14ff7894a12ea7fac07101d13fce1ad8990834300e40d04ff189da14b42624fef8a520f0c2624fed81323d9a7f5c5a90b4e13aa0e0c1950b5207027f4c55d0aa201840df4fe78fca1daa7f2c57b0ba13f8e2be85d09fc3010c012478f814214623b7c78f0edd3f7e27884ea88e316942f7847103853f7636386f49fb7178411f809303c13f662d18f6e9f87019c0cc82d503751e0e2d28fc28a6b015c11b818b0f0606cc29a853d033e340c7e7478383161ddc3bc87f10fe61dac3c1819f0a6e3f3a7ebc9a504f6269a7eac0d31fa701942754fd18ee20cac3cfc7e10f3d3f3e049823703c13f2e334839304d13f0e0cc82d503793ef616a8f569f7305e41bd47698ed233927c9c09d03e13e061d5843f0781340e7c7876a8f5f1eec3d744659f661daa0d1c18b0345115622a84650a31114e22985189a0316542df4cad8bbe181a641c38d04d131f63278fd28ed31da41478c83051633c41488d03004e32b40c58577006a068c3b787ef0fa6340432686690cea31f2680c769074209a267fc64f1f9d32ee1f2802498fb340467f87111fa51e061d584b5077d1da66688027195a1da40e28cbb059206640e98fbc8ed333443b48f93059206640dd82f7004e32b40338c7d051633c47c0876b0ede1fc43f787810f3a3f0c662822501263ee27c9c769059206647c9855303793e4e0cc82c90512005c0dd4f57833215442ac81c3002e0a2263ac199002a00740e1855305111da66688199197631d41158f57045a08a463e8d0119f202743b44c7598ea1fc43b58f81804e32b479482911a053ca60c58577033d31d665d8199004e32b40c5828f05160a446418cf11a063f4463a8cc51f960bec67c872f1a0216642f08f9298eb009c656818b19e200d40ce876f0fde1f4c2bb8c750bde17a47c08f2898eb33447ea8c7501be31f404e81f49fab02640fa4f2999fe34047948fd38bb6180a7e8c027195a062c6688c83006a06743b787ef0f3a32ec17b8fcb1f8633127e5c7810eee077c0ee853d000a06ca7e1c2f7062633e47e0c37f06513eee3b787ef0f3a0ca27dcc18b03b93ede32686229f5313b42754f4d831615b40d141c180da07023f6c04b1e991d663ac87ec829705340a580249f27063c3bb8781036600140f04f8d8f0a1d347b24f818e22)) (q (ReplayFast.packedGroup 6 0x16347e451079c2236bc0e48d989ebb0ab47ae82b6a20b134423b510388f611e4268910189fe05b287fc3e1093d431603e90c488870edc22150fd8b3a192a83fc07d20fd43ee07d90eea1f3011c1e850f781a23d4285ec0950171426624a90bc87eb048484c412b87ea0fcc25a812aa1eb111c879c4fd0e2543c6194874f8f3e1d3a855c533021642aa877c69109960edc863d0c707e143b6289846ea1d71b4c1bc8736a1d302ec0c250e780ba0212872c111146b031451a408b80ca022a871c691097543862418736a1bf13b40858994a1bb134c36e468f8d9e09fc34750db812e02e286cc4350c7e121a86bc7b30f91435618b8518a1a700f404250d18e0e1462867c16d0a021c4a866c5530d7509f608e827ca16702c485950cb813a3d9a864c5fd0e25431e268812ca0ff16cc1fa83f3076e134426781270db603ec83f50c58b660fd41f984d1099e049c25a86daa18717dc32b506f8d2241ba860cf4b090a10e285fc12106f21b4c17550bd87c2122285dc4ed1fe542e631587369ae718d40638d72a16f0d2c39250b587724292859c43308d142c61bc8184a15f0f6423b47b58f6a1f22856c041079d3dee34d8f7a995f048c65750ab8696059a854cfc90b0a162439250a7867e1c92852c51d0d3612da851c10b0d75427684e8736a143046c012509f8c02195a84ec62b08f5426e2d686f484fb09f407c509986f205fa84bc42508ed42562b68f26a127147480a5091823603e2847c5a5038542367a5864aa117132c7ca82b6a1130c1428150878ea61eda842c769004e0aba841cfe704ed42062bf83d087df0fbc83b83b720ff1a4426547638e8e1d8a83ec69b1fd941de2d986e0a0b31c0482c43ef8b660fbc26786de88eb109423a4fcf84f60b8a7dfc04b07a13eb622685189f3b0f8420b4f818d221c4a7b5c03d008213127b1c123199b018c2754caf823a0092003c195000d0c6e0cb831a98fb14747fb47f3892a33320d0c57903411fc60cb8fbe8fdf159c63e47e3831a3f3a3f0c5711f0111c60cb84708fb7072c65747d183223e723e6c1cf1ec51f0e0c78fac8f7f062c7b541af831a06ba13bc19104ed09d60c8827484f3064413c4273832209ca0d9c18d036506de0c681b6836306340d841e1831e07820eec18f03b9078e0c781e283bf063c0ef41e5831e07921dec3ab07790efe1d583be87830eac1e0419f8316067a25bc4a5096d06760c5819c8e971fbc3a547b58fe61ed23cdc7f30f351d963f987648edb1fcc3b647b38fe61f423d3c7a70f651d5e3d387568f7b1e9c3f147bb8f4e1f323d8c7a70f6110b63dd842c87bf1eec1ef47678fc21d9a2a2c7f10a891d1e3f887468f731fc43ed47a18fe21e822a2c7bd0a891ede3e185448f6b1efc2a2442d8f6e10b23d9c7b908590f7e3d983de8eaf1ed41ef400b8eae002a3a7c74f00151d2e3a5800a9fe316540dac18d0369130e276852909853fb636186dc9fb712ac7f84451806e11427ecc18f1fb53e4e0cb8f929edf06547b74fc7832e3fb27acc1971eb13cee0cb8f3a879b0ec41e643d387620f4a347c4af0d1d03e625880f8838706540e141ed832e07b20dfc195037d06f60ca81bc837706540dd44cb8956132a262c4ab0989132625584c888730ed421c43cf87620f3a1e8c3b107a107d60cb81f483df065c0f741f3832e07ca0f8c19703e1336e3b48cda85130664144499d86e626721b6c18706d93e263668fc6946306547ec4a2d83ee3e2250bc00f01a909ae83b826b1459268609e837902420612135c73f00b601ec518826b04b626847548cc9182613c41ff812d021e045427586cb142d131e277852d0956042c263507b87720fc283bca2d05e2285c83ac11520e704b403d805a946b05b4359c4ff08ed131e35984c6946704540964a2f8076020a516c05b146641d451684ed145e28cc02d907720e628d283ac05b146641dc51a9073145e12ac83a9079a0e2016a83bc73b1466016c51890218b6a408436f50758a5a1a4408584c6a0e71a6c838c6dd2043134c7cf4ff38a5a12ac0858ff28f570f84275446188c21eaa516ca2d010302042dc9020a0df03ec81146ff8dfe1bf42b1506d8a2e1c92810d02102591e4e3f78792a0d718ac24750698da60dea833c6c30dbd418e0d68da2a087029c22344b9894a12e2810c4d30dbd406e12c83848ea7002c3dd8752a0270c640a68f67832e3d9a803c57b0ac53ff608881289fdf07146e54f9f80f604b225dc4a501f612ea796c3631e5933361f0903a934700f4041433b8e020cec80949a180b6022403d8cc8933f065c7cf44c38956130a4cac4ab1fdd20666668e59038e38e228dc35507010b96128838280b70b9428d805b132a061c80d410d81f6049a02dc2e500b60dbc369851b10321c1c1d1873704f6418a082c10d02092676090899b829206124cbc52b0e490b964cb82e5064a266c7fe899493370ce41724999885e1462483c51508dd0b964cd89a1132e0b948218995133e268c19386f913261a4434d899d095614b408584c709ba13b44cc838106aa241c09e818502ce01f405d80a701c9267e4cb873b133e401c8105065856e0b2415a504380b60b944c8c7070286404a385c70120250b964cb805b069e0dd44ca899105ca415c4d142e5870a094c39d899e85c70b8c27482e48a37016c28d870b132a0db480dc907026e) (ReplayFast.packedGroup 6 0x8ee11d809303c106d602981b4a43717840f052198ca6485e2c885bca42b015c1229210a4271d340d952118b3206ca907c6110ac5483604e8f3aa4170a8c0b35209818a26ba903c7bb0efd48162d28f6ea40700c40ce42bf9a06078215ec2bf09a60af2900c1d303aa33228ffc2af09820ab28fec02d1e4d47ee0368067091147e62f481fb1f2547de2b991f323eb3dcc30250378bc616943309036a3e700c479351f1880e3e528f7c091044207828f6c0c502e147ae19f91baa3d3178c31146ad89de14ac35690048c87190c1f38486a3cf033c7a3506b87ae41aa8f2c40d0afe01041e94cff8ace33fa731c067238d389e19b91529c3f14c405b81669c3707bc0fa8099043d3376020857f081a0f42659ce1f1bb2195470d4ca59c86339c0e38e68994332940e981cd03ae3282652cca503aa07246594ca59c4e329265accdd03aa072465a4cdd9cc6071c66e51e38392067a8f0c1c9039a38da8efc65d1fc9477600c801b0b35476e71c805aa3b300fc8ebc5871f2d38e60e481cd1c7147562f781ee9c4f073c71351d38b6a1b7a8e8c36314d1444e2d2911282d3061c0b451cf81a2033c01251cd875a164c1ef87cb8f9616f23dac7b50b79472e02484caa39315542ad864aa38f070c36885a50e6d471629690048ec700ac808817309f604d4099805109aa04041d68762a38703ec68251c1831a064416151bf8e223fb28bec4ed22f946f62969198a377050c0b2506f9fda41bc09451b98a12142c18f51b79fd6070a4cac4ed132946d62f38438a36713b420f51b181f200926dac22b1b6946be0218047098905a609e8164828f46840c18181023e051a0b0c1610a1605a28d6c09501ad13e627c8425084e13543db805507bd291e2238449084e291c1df51ab8f761dd28d4cdc91b9a0c046dc51a7829206028d2c4dd09ce10728d1c187068d42463d883bc828b051484843478a660d1a8d0c11b1e5d0d1e1a3813d02c5467e241849e88f3109423c519d8e020c72850c11f2141466e30086f90e3146660a1833502c5465e0708d48a32b1c1439b475d9ee21d728c9c2151eb2087a8c8c0f50249463e30b8216a31b012c7e4518b8a463fda8c4c40f07fa13aa8c3c5a10b3e13aa8c2c49108d11dbe0cf832f8ede0cba8c1c6df09a604a28c0c093044a07724cfc205133d45fe0f485629a0b04540944c779a0a31dc0718d36a2fb0f8424a841ea2f70d641c05179828645428bbc7d90c0945d603d812ea2e701ec0745171813a00928b7c575210d45b612a80e8a2d71f14039800aa2cf1804223514b89061282523c5450f5124062f489008e9f09ac39e874e948b02640f8492b80c228ba426c3b50a311e9e03d810c8e9f451c135874f229609ac8b381870f4e212e3a1892a8f4f1e9c3a18a468f4f1d0c088851d094a0dbc425884d148a1a6c8528ff701fe03f41a18991144e04dc37c816d0a061c4c05e80c50182177421e87a6a2d31eec005514ba296459e3a18a3ea2971d0c5238a1d20fa2912839c07f01d11d3e839874ea27b095406180e8a18b030c5024a3986521c6251bc4e903091d3e8a5874f147228dc040805a947309ac3a78187218a28e449290c50d36044489e816d0186281a8a7c07d1465452e135916706de1d048a583431322453a8b3c26b0e82452c50f8111142245961b19163818605ca8b0c519063e457e2f980a303e11d3e3a790738e7a09aa19dc14906751c2e0a1870a94931d5c0054a438b0628f62f185628e9f09ac839874f030e24a40888a430a42292489c8a3d144a0d0c1ca8990947b1be409b871302da180405d80c514763d0451e5139a272016a8adc363141929263488343030e24a41ca8a491436457c0a7915322b5457e158827b22b728948abc16f141929268ab874114811d3e135874f1492456c510515d85c60abc5168318a2b7061c4978395068645644c88a2aa2b305bc5094a498e8229248abd0670b6a016a8aac7b70f5e0ef28a2c00f2289454e13d91518e0e0c728a2c53101623e0a3a7c26b0e9e451c8a5869b00b621162da86e08e9f09ac1ce91450a4a41cc1f58111228e454425b8ff7075600dc07e913d02da02ec06280c30e9e454c8aa474f908a1d3a8aac0c31411454e7a08a0a9ed31d1c7b45101818a440423c51518d361a44088812901f60ac413d914f945205bc508513d8a0204dc89e514d81ca05b4053813102cd45268a481728e9f180438d87130a0213f437c816d088e0ca404780c10e9d4516135914500b5452e0c3892ca2930d7c0b685012279451603d812d146604448a251478e8209aa8a2c1871241450e06280e4a28303140b6513f8a62146289ec525096e3fdc38b8713006e0ca430085fd0f3a3df41de5073a27a061c8398928a27b44f4177805b0b6a1b84833869b144144f61798187125a41ce0889072a277068c3d8c7b10ee944e650d913780f628ca89ac6490c8e158a899c58507a144c606290aea25f0edc2375105a20a05b2896c43308dd44ae0628d40a2531c1c39b5127a1f2059a81ec49320794496272841ea2470f84243512189fa111a879c60121e6110288fc4250a05447602383cea2371454236511987b211d288bc51d077212e288ac3d30b0a11b2889c06703854446829834b20d9443e29885c302c528d61ec8a34a21b43b439250a78e02429a3d3c7a70015442e217848ea213))) (q (q (ReplayFast.packedGroup 6 0x458a1a3c4c5068e230458988c3229e2aca461cb1300fa230c593810b162601f44618b270a5a09ac090813d0692059c05380e5017642c2461c3b9218d2306262834716762acc8e181150d860fac46088c3027a341409690671fda15a43488f87164e129483e8695096a135459785930a660d2c27c8167014e3caa59dc4c5068e147c09e8b3b01f6042c593901523162cbc34885330696068456f812108760de40c286d30df61cdc392919f25263d646028c5305f6312259dc4c502420d1c09e8b3b165e14cc1a58167014e0de40c280bb01ca01ec4f14b3b8dae131496d83479ec2468c924834702162cea8d1d249068e468a924c343068e49240c3813d02c614b459dd14f167549260c3836d027a2b342968b3f8686058a1a3c36d068e03ec88b8d05157d0d1e1b68187068e49248a7836d030e0d1c924907d167d4926259851f25aa1a6c5694f61a4923d848e191a386da042c5664f61a492468c348836d1f0e2b343488f87030e0d1c36b91371ec149268d1869b249203ec682836d0e7a2b4a96fc13d25c23cba924d1a30d360db40c3834715a644dc4ff51a386da468c92492dea5c3060404a91eaa5bf0db40c3813d0686058c07d810b1a0a2b32924c52d1fda2b328d1c51f249212ec8d1524986da49247f68ad2a5bb221c4448024a493147c1b68187202a03ec81c811f02360d0c0b08fed110e222450e92ab249143fe20e90ff08354b660b680bb091d1316262896925ba4b6455952dd898a4b7459789691ffe3ff456f80fb03121dda96ec4c50dae4b6e3868744a5b30cec56f925506c229d296bc58523194a961f092a4a5ab2b348128abea583018404352b98a4e1a6c25b92c10a45131626292d512964ae41778343087624647cf807b09a604bc36e80fb0d221a6c4c2852d21154b5695c81150dae41f44c2852d20ce41bc969c4ed1ea94b4639b8513259f122c24783e109454b362c192cba3d2465431152c98e0e3d7c18f52c580fa43ba262c4c5258a4b1e92a836102223e7c4d952c586764b0e08892c2a117422c81152c39f3e2752960c43d0e25131695c84c5107303ec7fe44c5a57e1b0c7ff86dd0d3644dc4fd89d5107220ec26252bf938a4af60888f9ea11713b484544c58a5a12ac1a1843b02861c1c1b5917902ce0c7c28c8283014e026421185f308723cac1db84cb098a1ae426d92bba26a44a295cc73d131a4ae4569833b161649541b08a96a57304443618fff16160cd41b5917904da0b041b18a96a56f3e5426552b583260ab2959c0c302e14aa688e92a9079d479e19391e68a370c9c28d52b18c6a11e2957c0c306b605ca956c3550709448612b805a89ef13dc8904edb887e3b1a6decde91bce0bec6de4e8f9dd23a3c1808edaa55702cc1a492a9820e058274cc141015e0592743ce871d323b7c1808efe9d0f4aa474a82f91d0d4aa618582fb1db94a9e1d984ad09d53af60cc819505d136167598ebd096a3612952c41f08324a8e2bf8fc8a543017401d8086a53f04fc0cc82890abe170a829cb8709d5148e25285230a051ffe15b82ad0d120a223fec7fd0ffe00927f0c34b20a6040c7f08164a53b14b40a183392537042c0b151eb823e03d4012519b8a4e466a860c5072181479e1ad82e49f6315f47d851e38ada478a713c3751c4d459608c9164a2a70dd48a9470b86961c2a079c4a901e51a0e2538682885b0ebc2164757875a1d5a1efc3ad07bd13062c484c0a3bf16748ef4437886e479a859c53323d507b604e81ec932314c4859433b86ea26420d0c3730675062e0c581a08fc300cc3f052998d1615642a9864b0d1a1cda94bc51d09713ea62558fa893230ce44c85295895614b4949c5192183027c8605291856e0ab434486baa51f01f48b6528d87624a2e296810b09894a2621290aea50f1b1c2755285864e466a43cd28310b20d7443c528386a60d4442851119bd20dfc6e54d259dd2349421f8ee29e3f14cc0b24e3d89de4712718c33502860dac8a84cbd8a66042c35b911099433c7c76586511e411f6e6508e3d0fb638c40e88cbca503386c10b527f8a660ed4256927d82861c0428c527b8df60ed42568533027a146293cc51f084a111a72fc3b5076640ea71ecca119a638f40e38e5ea4ef14b4262527589de13127cec8b7077222fa38dc4951f39130626083d28bd716742f585628e2b1c5427b871a941703140618a0aa4e703140b952718a0240421eac0470b0a0f5250bc00d142d21a6434886d0ac549be14b831ca4db031c4c1526b8332065c190499f8132267a934c5f50ac51f360c687cc8fd71a043f54fe79fce09e2933d1ab0b75475e02291d6a4cb15247cb52638b0249860228f969a07340c901520b853a482a92fc5e103bd49762d181bca4b71a0413c525983a6016a3acc7590ee9495e2d182cb0379495609b9010a4a7160401f8f96a4a31ee43e3523b8aee48ea927c5a30cda3f92926c413010d492e2d181c2a49302bc01252479a06068a314c5710c5149162d180610385490e2ef81e0a4831a040779083034548fe0308082a47b0444096523b8062068a91cc7750fb2180a91bc5a503791d463a887eea46b019c0dd5233818a29c2918c5db0c0948be03081bea45b01840dd522b80c248a62d181bea44f031c0618914a44b1b9c35d508986064222911c0a702c948860299210a43f018490ec5a5037d) (ReplayFast.packedGroup 6 0x13fc3008a3908821e747be83be94932a7c4518af2875b453c3619067146613542d791c100e601e41d68a488f470df41b287a30f36273c51cc5010c0228e236dc8950db605bc09b81111f3e48240b648a385de4bd236dc37d0db6227e4618af48db7044436d873d113d1b6e290837d0222228c83b8a63018a2c0436d8a5e94c72bc453186010186433a451c52106fa1a4434d88a315f6031458086da914704447cf869b226214b49d946db822205b428088a30e26180457890e52202133c36d48a3822205b4099813502e61a4434d86930d322bec8729101075a0f741ed862d27624bdc4514afba5ee2bea44ac73d258622540b7813702223e7c0b680bb018a26bc7a089b71f3e4e9c83b89aaa74f3e7c298869b1356205c4d850c3885e12449d6846d0c56430a580c0c30c6a440a44ac37d112a4e9c9da8a6b16022bba9dac1111f3e4ed483b89cca76b3e7c298869b27654e9e217811109223d049d380bb02da04c41be874f068a20e641c8e1e912b044444a889e9603030c947489f960229ac44ec63522012256088843b0a42225444f889d14c6095406180e701d205b40148073026a04cc7b448958222440431a8894a767273440b89d2912b044406290e5146a44040b68173075a133c1ee83db0c5a140409a81330db61a6c34986992762228c86f8894a7631f0484387a500f228cc1b252c58a6202dc30f821f0b1a11ba40bc10b25891b6e40b86daa58f0bec74052c3a58e4b0a9d7c07f07e54eb6217849122454eae0618a4aa75301f407453a78a620f0c4ca815508d14e96085902c850b0a1407c53a38b66196a9d0c5b520cd4e7e2c28fc8a73b050c935539b805a4e662b98f26a72f15cc0cf44c180961302809c6d320251f56196879f0fa94e563de877e8c1b1a3c3068724a72706640ca82eca7234224160537f86b24dfa9c7c1cb24414e363978e04a71716d412c8658a71342e423a53878332065c18c538586762b129c1c34d1d31265e35b8996a7030d6c80f52f982161adc1a592f9197940162c285832009404e1ba915304f6404c8944443884a110a9bec5211186180487a53778a2a05927e9c0691fa54d5e355868ea64319e43a252e985de4ba2879c05d00492c1e29390f295f32bbc5838af8a22b4454234511d88b64472529d37714a54996022809903fe49940f84a539ff24d5c82a8a532642296a9abca5326ad2a460628a90a6ef0cec7fc8a5326ab4d5482a8a6aa16b149452ac69b2031294e9c0937d26ee294c3b1c111025a3ff4361835920fa1d8a529cffd01f64d9c2988507253a04449578a5514a21a6c85a86dd149e133c3f990e514a54e069be81110a364abc9908a4aa6ff0d6c525532182221b0c1ac9320a6fb0cec088851b26f74abc7cf89a6a6f30d6c50243cb8d720f2c265537786fa1b5c3a24763a3821d8a9bac0b7069205829b9c0fb230544c65798afb22622ba29b8cfeb037d4dbe3008a1ca6db09e429c81a2a6d715e40d153698c564d129b3c3390286058a9b2c09708714d8e03380d2a6c3095c1c3535b867a4d6a9afc4df0a314d76298935b816e05929acc619016e11b29a3d3470e894d5e1ad835914b54d561ad8a6aa6a7108c2235351822205b28f6c13706aa47b29a7c257070949ce1ac9272a69b19149a2534b84ae4c9299cd3390a3149ce08c9272817307fc05c5349869209aa9a3c667268b1b4c1ba9128a55b096495653438b0a0f3299fc533267d4d067e3831ea67f050c19f8166a67b149c80c502d828640b299dc6b50d52158a821c217042a17dc82153398e0e4b2499bc31f266b17cc21c533384ba0e1a998c25101cd4cbe08c92aea65b18ac894532b81f6059a7fac0bb1fe944c62129130a6533a9c0fc8e8899770ecc65d5327a2ca29b2583c3b9160d4c9612e89fea64702bc6574f5f82224abc533431b9ebe0c6a990d0671fda04a409682c1058a1a0407782790f221f3298cc10b26314c2e284930aa63f04449575291856e160c948531d8d361c5a98dc6d10e6d4c6635c8f84a62f1ebc1df5315876e3f6a989c0cd25614c4679d92ed261f050428c530d8d223e1a266c4250a06133423a530b8a2e059a984c50d091d4c1e2a685550ba145762a3915ca60b15342aa85ce8aaf153c2ab85d0a4c708249315303891e199c2445301812a4bfe02e80d2a213013488452fd8a9215442e852fb88261752893c52d09963e1c2ac9126a5f314b42658f8702c2156487c52f782163e1a97ac52d0686042c84552f3837606f40358feaa5e3042c0b052ef82a61462976c0a303e913d60c98197042911260cc82850371111622284f508914bae1b583a6a5d30dbc1d35081880a4202973c1430e0e0c7a972c0c304aa039a971c70722c14b8601c8579077e1ebc3b98f26a5ab17a4311515d8aa2188a824c5e903e90d9e1b3904904f6457295bc4db09ba0b9a23bc0c508ed498602e8082a493064c15a51a38b1608249304efb85aa0a2277bcead1dee194c77d51418b12011c7e442d98222450216bc2d905ae13aa8c5c52d054a1f2a858c4390b364aea2acc5830b0a132a2a5c54b0ab2188a05cc09901713d860f3831e9eb314b43e5cf87256d164e3618fed05821a4413682b087bf14b428c40558b2601541ef87ca967714b42654b2f9f3e2762461c743068d182e305856284fb04fc13e48c182223e7c4e144c58222)) (q (ReplayFast.packedGroup 6 0x2740fa529f801e035a948c25d14ad4a161bb814924df1c1c99c521382921c1c81890cb063d471e153926e9cc7471c731811f030946460c38b3f827a14b40858b3ea2c3284408c891ea29b04f4426514980ae08ac0d9511f9c6a390c0e68e2aa20304f40c050c19b96074c6f750738be207ba7d8cf41017609749484f698a3e447a7abc357203d282e369873694130b2c0dd47a386a2415a261c33f09851d8e2f48f9289871c048b04119898609ac3d18a050676280c3b181188987227c2618a05253a283439e833b142641f450147a39ff209aa261c4c30e7a284a261c89f026e1c34529826b20221d0c7ab8a0f14160444348869b141a466c50484c30a521e8c5034f57941e0d7c501870d14a609ac19292e90492282c348869b0e2228349d1810b114626545034a0b8df214843868f57123e294c09b811104d61d0c0b68713141e02ec3008a09141641dc7a08a069eaf0d3c79781211fda280a63ac12305cd05c609b835502e12a3e08784e725b122ae2988621069a1c92454c25720e50d960b581890e820d9244ec06523210d961b2816b0e7a0622432c143253d1e9628a90c087bb198c7d843db8be64bb21cec2d5062631d47ab81f4872b149c942436582220d9409b8395073a3d0405d816c873b0d9409b8111113e4ad40b6439586ca04dc088816b031227dc44f816f1ffe05b40628a8f085e0e741d2839514b21b4c541886710ca2a6403e85210df2049c07d8a11016e4b1470f930b02821cdc79d9135043617dc38986910d1d0d964fb889f229a22ac454811102d606241be843b0e862c241b28aff1e8202ec0b6923d14d204d4099807304aa3da21b2c3eb161a22ac4548111018a1acc8729101113a05b491e83dd07b618b409a813300f21d2c3a987a506ca437c582921322914536088816b031227dc298889f25864b4407d92f5229a0d1451452f5818629a266bc71119ad4b4696192c98222049a961c07d15d94ad606280c3151d4a4607380a7218549ae04e9362a2070314359834f0e6e18ac88152498c3211ba7e3c619092e11b219ec143067a387a6adc5b70cb511261da83b108dd0a1e14384489a1334240718d5a93ef27dc0b5837d031127de0b58189066a0dac8bc828302861c1c93587410a62213444f8111074a3f1c0b393a501f60a5c09380710e9e087c308861f0b36158c89486490b3a18ac2d287db220227da7e3c36b066a14c405b8fc6a4271a5c34f87b6a413006c01083b301a61222359c0c502e605c426886b2a2a704440b94afb81864cc208cc11906b245ec9578afaa153011c85451058b92441205cc045017144c61b08a9a9f8f1c1c0a1831f06363f1c270912895f74d3c57d4d5786b609440618d56a2170ce48a94f6981ce03a40148f688d0709b434151058b8a158a3b2c6910ec9029621980a4a1f7188410e460d8c1a1aa42b186b50c192136256884ca19f09749d150b188de11ac21784a08c2b185424b8466a0db1b6c0b3415b8286056c05b9340a02b19143a24fa183324ad2597c1992491122e217848a960318843924afb8d8604647ff8173058a1b7c19680570b2a484c3ce475786921adc3ab4af18a421c62531c51d096d29261aa937e948f12c42578288947310bc9af848e937b12d456748c384ba287244fc16b075a062244ac32502cd13f6062850109fa44121d6c743075920e631583d722151e8e03e907721f6049a3b2c3b7160d1b6e29886da8eaf14c4310906d1c3d1c5631586568db714540a8846e877f03ec94b43ad875a1c1c1b583a3077e050c19a831f22f249ac14186db095614b497a851925921ae41da85f321611b6e1d6833b0db60e8c7f681111f3e0e944e187150a42405407d86db1fda0efc0888f9f075a0dac3ab91290d7a1b723abc33506d645e4141833b02861c1c935873d06fa1b5c31591010e9e1d5c3b29291043d1d960d389c1104a44d23abc37d014e4df44df46db877e04447cf837d0db6230c4f846db875a0cd41b5917904da1c543ab869102223e7c19d86db0a5a042c7c383ef13791d5e34d8111229e1b0c8b2906714660b0c7fe87cd0b5e01cc03c87790efe1d9408084a9026613540b680c50ead1b6e34d88c0877f0eb41df86db0f4614c40a183350e0e0dac18f883909564e949648519016e10c40f848399fda23023d1c3ad0e0e1a4427d833502860df441c874e8db71c5429083ad02860cd41be84b30db640523d0c0c522051c561df81111f3e1cf44e49165136d1b6e07d8e1f0e9d1a4e29693a489f714c40a184ab274a042c22984ca877f0cec1d6c3ad077e05bc0888f9f0e7a26da1dfc3ad026e22541be901106c20efc4618a88877f0eb409b811102da3e7c290901106be0d841a786f90db622541df87130c0226b21dfc0bb1f3e1a4434d83bf2336180419284fb0c564b44272848f0a0e108c28a8447014e0374086816689f7427c070812c84fb040c13e43bf937e228c54343ad912a1b6c1df83ad0e7a044459743bf86fa227a1d6c52108e60df41d680c3077e3fb453086010e261c5493883650f423e821dfc1111f3e148434d86930d320efc8a786c320ce28cc2d791c100f203744e78601088a0eac52343bf8d361a4406189b905de4bd453243ad82223e7c290817302da13ec280813502660eb41df87130c02273a1dfc37d0d221a6c34c87a304aa4a3c07480791492) (ReplayFast.packedGroup 6 0x13c427f88d9204a0ee43888440a81f32fc450940d8d8e40c439f91c8997f20d445e80210036503c4048cbf11ea1e8c441812106f23c9606b9026997f503c93d8808967f052442648f1a4fe23d241ac8350e7a23d241ac74111e6503441a929d0e8620d40a1874111e6503419a8b3f01f6058c29888e311de1a6c386855f0a9a1aec2ad88f10c46180424f8f24967f1d04479909311dd20d665f8809030e2cfc41a4cbfa826220c7ff88a0906b1cf447a874111e623bc34d855f0a9a1aeca0988830026155400d88350386020c03d9411197d504e450836d281e2022a08c1ad10bd503e0b7885ea54f1b2c09092a6a81b0eb40c38808a8171c8431154078a1e13aa305c6130c1550162ef91eea53f14c40b2515981be31ba7b5cc89191a0c046484f63801a4a7a515c07b00fa26aa510c18d0b321f12509ccab039638b237ecf631ed6020a354c6a90df90cc61988a1320ea28848ac940714554566509833104d624be1a99054866341d4510836d125e0cc4515492fa0ea28841b69159125d404e03890fe8663502c1358331125e404ca028a20a81724bc08892af142550262778f84a80f09ac1288323125e0d6c1c24323a68a0dd43838149133a432c13d8322a80b45945095403a52644a23dac69d0d2a1ed21b3c2ef06620d9aa00c6cb09d54ffe20984a2824b006c0118125254d4ff61b782eaa77701f49dd53fb9cd2074c72a53f99cae355411b8e7c9b1f363c0e98db0a7ef07446c74e2f83a638ba9fac2cb246d4fce0de9235037615540068146a7e3125489153ed80f64f3e12693bb818e03a296ec57b0cba189295fc45b210146de27582d3236d3d962ca8f64a1b716442de87c71f6608e43e64f658b7a481c7b24453808e114c86d52b385ee0a22948c67d0e89496e3dc86368f0300dc3c051cb80be020a8b5c0ef24b543be02383d11f0e3f222ddc5950b7543a61f58084a1ab12d401b87eb81de1faa855c70d277542a61f6812ca0df045483747b18f62062a807c4ed01112b4e03380d695a301e48b54acd809a472a564cdcf073637d21fac3f50a2e43aa55fd0a109d51bf637e868e822701440898126862b0c5486a4ab3a1ba04a250ec7110889252e12b80e8911343bc443c0fb025d12e68c385d288f70d6c9594097812e1b1c56886cd0da2271456986fb0d7a14cc443888906961b7434887251e6a287204bd3ed15664a449f68ab3201e2b4495f894b027a2714569853306960e141a790ab159a14748748abf0df61cdc31580970176039c07480a700e2059c07d8129230612e426885ad076e11ec20d84831591025e4e28ad30df60d2c95f894b027a14cc0c2861b09ba043c27184e7023e04a409680fb00e2059c8548097016a4b72854c6fb0e6e146404b90a9279e1062874d0512752043c87450aba57e252c09e89c515a642ac85d80a7157e4fbe03e80eaa01f271439c8ad294af042c7c249c594ae2712552c5830c4517b62f6843894af4fb4559825700f6295c55293ed15664afc4a5812d021e0e141a7900f1335295e9f68ab314ae4fb482b8ab294af0d4c52b53eda7d64afc4a553eb9112221c1b881871e5e4fac85092ab14394fae1b88343030e3cbc0879101012a4fac0b047ab89e21eaa9f5c0fb024e01ec4e241698a6205a2886c52f0c4244329adc53126b54fa6298937708dd4f9e14c8318a7cb46e48dd4e9f833206541714e9b82921c1c1bb831e800b16642f0823900091f8e7d98f8f1eca14f43f14e7b9d3e08dc73d45bb8366481c2dd4cc59d360fb4662531b837a48dc98d53e38af6188a9f0c25d0cb528e62988a38a7bf0c9c9de53dd803e035a9edc5950bbe3e329adc14326b54a461289290a7b3213c52987f89493343406e8c8a926329249eb894106a624c29ebc35106ae24ca9eac35506b226e29e9c729012e4f3c28c4f7f9efe02b271cce391cb10d7e52e893506be29329e8c30b046a0aec52553cf9e9611f421c500b8cfa099a1b9c373201510262cf918708120f4c27785d49fbf174c2e886cb1fbd44ee01c913b07793d86012814b1ec118fe31f9122a79b05e406c53cb805a06d42328f26a79300f493052d98ae647ca8f5c22d0c7505fe0a4817f2202041c96c91eb02ca02748dc53c7820e4b629e2c32727870d4c1c053c184360a9c10c53bf80da06fa9dec25306a60e0a9ddc89f14a528de51b8736a2ab1d4c3c4511194161b4c90282eca0470eac8aa4fe7a222379a7c6cf8d0fc514de29b853f1fce068a2acc5590996408c23184ed21f149a625684af0a1a143c93447ad8aea1eb211dc5df04754ee67c787c29ee715cc01a8f730f7d1eb625a87810f5a1a929dbc2c903794ed69d98df505f20c2c6df536d8f0a3dc43c9936ca7670be41808dc0a62f02447f2c5df03c53dce3b984b5262d36d63388fe49a6f3dcc0d14d339a6637646da8d469a6734cc11982451b4534ce69b822d1a654ec600a800f010548c632892308de71bcc20785d4a75b1a0413b53a78efe1e2c002c1b3000a07829d2c1211416145c0c24169868a02dc0b453a380ba46b2954c43b09660ee49548c94a6ff041c0598166a6fb4d649afd0ff09454d6627884a2a68310d4247533984ae096c53a5331802e007406b52f7923a24643008912a5db16d44e952df884a459a860d0c11b25124e298842f09264d6296cc15525bd4b463b68f26a587)))) (q (q (q (ReplayFast.packedGroup 6 0x194c70c40cd9bae193c6ea40cb844e178418081de8193413427490308047032c064847702e2008c1d6801b02d6008406a812522561d0c24f40cb819a05c436b80cb0e8903360b880cb0192008c0b581250ab6157c01085550a9a006c44f80d5018a3504333867d268a070c699886921562162065d27f019303240b880cb0e7a1d0c45388af019a229434d88451051033606481250046044494684ed146a2262065c0c91126008c09286b306b6215a011c02301960332264c6c3022a135223ac39b1d3503360118171019204941d883b3019a11d427f80710c2a1a4438b88a509da107426485ad26e51c5e06680c902e2185434d87168c2b05c40648fed101221c227fc3b1025e03ec7ed812d114a134c82e871688eb22641ec807d20a20fc409790dd096a22942968888885710ac46d40cd8e0e2cfc296847724f605c436b8809024a0ec41d98475019a137427490310e8a18ac33386632232105c46d887d20fa238223ac8ed110241f4473402382e20324400927f102a004c01180210036050c23a880b20fa442c3fe447582860ed4256852d21a10c16267847482e313fc0b886150e7e1ce424f801b0042035409280c90ab6153431187b50d8e1c1c1828d710fd6440c40647eb8fd61acc3d0834f26591fae403860110291ed62a6855b0c46226c4578801114e03143008d708c2b05c427f86148e2f49ec457461581920ec400983b300361cfc24f940d0c2a226427888d88c6b13c420e463184a214ae1ab8384860b031418244ff82e211dc06481250a56229c30a88990c62200427f87a08c6313c49538871226e20a230ac3eb0942032445381250042006c42b80d7239235ca295c0c91106212227fc63510ad11de38383b5095a050c89f4171824a23c4010801b01ae05c21d4c07b129505c60b88813024a032445682fd0c5611e447585310e0e2cfa17ec1490e0e0ddc51b4171824a032445687a10d664da4445836310cd03360a4802100360ddc31840c981921cf406640c9819a1d0c0b884ff120a1fd409283b10752156c2a688fd08ee23ac31182fd0c02148437c811101921c4a17ec17109fe23f448286f9024a11dc47584250c0215342ad86230abe033417b802310260db41b890390512137494688f90a46466c17e83031dbd11de0b884ff019a11dc4098169109d11de0b7886682e30494253817088571a6c470417182e21d0c0664305818e1fea0b8c171101a40843fb4171819603362158171019a217c09284771ff20fac30a852b06a24d3c1c2825d060914ae00980230042006c2954615864e1e8c99989c48a571ff493d888c88ef217c7fc8477085614ac406927b120514ae42f849910121fea24cc353203d11de0b8885f0856033419386f90762264c348869b09324ccc47b442b88ee2024215447790be3fe40c4885f02e213fc066852b100e147c39d84768a570ec41da8531110618549ec4477902a295445e880a885705c442f80130046008400d84771ff21ff493d888d0df20c9c2908a550e2e1a44479430586a21b0c1d48fed0dbe1e8c1c08569022a28cc68291c1058a0b040158595060a0c0c3f587b5094a14742158502893313b48e2447786a20e143d182570e76210a0b8c4ff10be3fe4409927b120a1e8c404888a819b20d4066810b0a560ec435b84ca819b11dc0b8849910be20d406684ff260a0ec447a88dd11ee23a41dc8f1d0b7220ea47ac47702e2126442f8835019a13fc982812511ea18d442d83b10b663c7442e83b910c123d627f8499260a23d42d991c91e4123d624c88d5024a11e417b855b0042155400d81f510b6192c1a993131cf63c6c4028379038505c641a885f024a05c493d91ed100905c641a927b10be11dc41a80cd024a14bc1d883b50942119c2fb91ed219e2032066c4ff024a49ec4098171019a219a477c4a1222920d627f874508ef217c092847723da201427f88df24f6238419386f90762264c348869b11c6236a23bc8ef024a217c27f91190c564a2428f842507b21cec41a86f9064e1c5c4788691106a1a6c05d84770f460ec447988a111c6202a479c3b111c62212478c0c710cd23be42f84ff11e223bc39d88ec91df1be4193852111de1c5a478c85f110624bc42348ef8d220ec4475869b11ce238e0858b3a91b3020c20c48bd89da4a32450c3792749220e29883b1076a02dc92444ff89fe1d0442fc125105e01ec9e78858906301f403d883081970dc400d8021019518c606b81848c5b0db49f544cd80fa2382254cdf527663782253c13705b1032e0c380d72201032630085210df204dc0b680c901963da426692df094e12a462e862d0c6200cc8b74835818e21b227fcff909fe20d442f83530ff5217e193838304a21fea41ac73909fe3fe440a44ff89fe20d493d8809111920d61938381250620261bc80210036048479244ff8f460d4408a812509fe129493d813d025a14741c0832520ea34141c280fb1c3e23b42129089057a072c42144ff89fe1ce439f88fb11ee0c9c9de886089ff13bc946412589fe49ec27f8835117a049447988f510be2024450485f8e0e2cfc29688ef20fa0cec4414809a78a217a27fc12511e620d445e880909fe42ac47a44ff906a22f493f8ff91141049665f88a1281e23c44048cbf11421c1c3638835117a14840a1884d0a5a14c447788e30676220c0928f3122f6) (ReplayFast.packedGroup 6 0x23cc603856d072e2ff4120839f01120fac14f8be1039216540ce87750f7623642de429f872e2ff41cf851109c648b40c482cb030909065fe83970e362e0c1208c0d006a23cc603829f03362fe448081d3007606743b58fb3129648fc5f0494b8b2a452238dc241181a0e5c14f8bfd033601744a58bb70e3628bc480471b97fa0e5c02e88f309ae0e7c9d8808901ae1c6c13449018542085247ec041273d090601a88f3180e15b40d1876b1f6623f4601890117c223cc60385950392252c5c18057242a45240d98c0b17f209047e58c0092970e5c020926092030e5c020923e91fb00d44798c070ada068c3b987af072e21b43c048f3872e3014457c413011121b61f580888cf70fac7b94397980a23f45fc8bfd11e60e5c47e8bf90cf609a21cbc8fd17f22d44603839707d622bc6028b6701ba21b45c1850f09c219f487084a0872f301c5a8802d03aa06743ba87bb0ada23f45fc829f0a1e13846028397181616442de864f181208345b3886d0e6d0e5e47e8bf917fa1444271866b072e2edc1cf8189190606121cbc8fd17f219ac6038b5103aa0a7c5fe819b09be135c241919f0942252c20e8459043a0e5c13448fd980a2d4447e80e1170523f65a88249138a23f460389010cca28d61f5914a92032d4412489c511fa03844808b82938b2d444e280e316cd27165a881d101c22e0c4e28c0712962404332919e9203301c5a8802d03a206743b58fb31816240c48049c583a200b40ce80e117061dd43dd876b1f6615b490c8c0b11122f842ca87cd04aa16f247ec29f033622bc47e8218929710ec22d84d51805174e2bd866f0ba5240e116938e920328c45f048fd89560fac1f68c0308b24d0a478c59d11e122be25588ae91f312d421f8a3a917b0b2c916429f980a22f4805829e91eb1bbc99048bd917a0a7a479c39f176d0d2e288850502cd0a7e5fe8bf911e60a7c1508c0c853f2fe414f88f306960cc214fc57711e62ff447a828b053e074c0e281d117f62e746038be116a21a0401a80ef248a068c15c908291eb15dc5fe819f0ed61f9447a828b17f523d65fe829f173a0e6413580ef22d61e8c9d648f391e6496460348f391e62f840e2805a91e72ffc5fe805b03a22d4492282cb18020dfc177826a91e312bc256857b147923b601d8061249923ae45e8f53180923663268268917b0e945db48af87d60fb4601911d180922365fc8b6701c62d4243cc34924b121b606e80e317062edc1c88bf890d305545db4867807612b4258809521e5218e26b851890c34e5431d485d8cfa128a42dc43f18b5216604a936290af069c10e43df89560f7a428c01b0042034a423cb15113e258240ec09d01a50e460bc839103112026298846c803f005400f8021012a3e0a3fdc59927951d5e0028e928e3300b40ce41e18bc208e49108fa703c1173e0a491508aab030c548454d8a9a15543a188588aab0ecc01183b50a9a191424780bb0aaa125442d88a91039157e010801b01a64c0a2aac8090a9b218c01183b507661c643fd854d10ba128c42884868a9b1c6442385550a9a218c38c87fb10b6008c1da83b30042006c0698757091e18ac39e886d10ae1d0443385cf0b66196445e88670b6621b42af854d10c21aec34d8f7b01c235d242bc3b300460ed400d802101a622bc24748518e7a21b430088ae8ff7218c44687fa908f05a442347fb8e32008400d87fb10a2034a3fdc71910c61cf43fd886c90a30db4428913710391fee01183b50766123c7a0862b213e217238cc71910ae1fec93f87448ff71fec42d871910ae222c43480bb275121a601183b50766122423b84a28ff71c6442b88591116218c278802324fe21b43fd885d0a623ec23fdc02307620ed41d98601213e4f8431585ad091e3fd420e47198e32219c3fd84f110b2218c010801b10d2034c953887920362072434c8630046156c2af85550a9a3d0442e839510d11fee38c8867111615542a6855b0abe216c3fd88698e7221a23fdc859064e0e0c1a7887906aa1fec090902a8e33222c431802307620ed41d988d910c21c642448487017618ac074865900e216b42d9841b10b523662aa854d0ab6218c2af88590a3a2954434927b0ff64ab440e47198abe15342ad855510c6216438c8869108e1c5c85d84a28e33148452a86f9064e218438c88bd8046180442e84910a5241fc42d48af8c56195c446c25b1039222e44588c504aa2162445c25d04a2218a197c32f0345222604a848315a5220e2b385910fde435c2de47ad806e1eb21afc93106bd21c61bb921289ab00e426a485f8aea4352427c35927ad212628f90248f6b00843da43c18af20f0241dc201120120d62f192dc8c7f10d431f47818aea1e023abc3b50ead20563868a528f4b14343d248138426475a051c0a32669202672f8022900f094413544f99ede15447c943af875e13e2306c52f0c19164e08a859283733a7c0dc47fd8bde4c423fac5331fc11fae06392b08f6b007c8a24757a412008a38bc10b0ead1856085918a878300e41e044ff8a6214b47e444d58af242440c543ad808e0f5423191b32265077e11280932485070e72181cf1c5505c60b88cb71caa075c734417182e2072c0e68ce682e333240e78eaa828f05c40a3911e82e34fec7154147838a07247554125832e003c010809d028d0356709843f1c1d033665980cd0ca2)) (q (ReplayFast.packedGroup 6 0x2f9c1868c3687174e7c9a18041083d001e1038007014e14442828ba102ce00bc048838b0ee61d7c06f80ad170a10ec61582958cce467a13bc66123d1081e00382070e360a4c14e8c24840f081c00380a70a22141414a827702cd0a560488c3117ca2f3c15381c51a0509de1458bd1006209dc3b5819d038a2f9a13bc0911f1e0a9c620420784ee0e240038091005e14d4103828d05220a2c6278bd318a20a9c2bb9246840f001c1c4802f0a6a081c61a82951885081e0038389005e14d40ca81db095e12b425585370a720a4c62585a30b02081c9348563188e44243088f748a73001c1c48691005e14d428784e1056e1cdc186c4af09620c3477d4537805e14d40488c35052631042b482a70f0a3dc40d18bd08a6b02446188c27054e1e147b8838b984a0a741508bcf036230ca1c4c0a70a22141444a4277800e02445d08baf17460a9c14682910f0a2e645d88f71247506c62bb81a2800f029c2888505112a024429b830b000e00c40d88ba5174e09dc1508bb10aee068c3b58f8f054e1cbc5d74277974606c600380310122063c07781b1054e1e143c48f710f2606740d181d3038a14e429d857704ee1d4c15c804f07160e245f3924b18790e26150838887172fa49258c4a871331ac9258bf68363001c29b830b071606c46208c4f18ae2fd41c481c50a6a2e545e2853d82f206220d8c30b05ee09b427084e301be06c461a8c3717762e1c174877c83631f0447f92030ed63e3c7d982a10ef62fdc62c8bc7172e08848f7838902f214f41bd82b903611dee01892030ee61d7c3b587e51f1e03bc9d682b910d250143978b8b18aa024432f8c530ef6467a3e0c0ef006207145f38be917d62e041508bf70aee068c3b587e5275a0ae43e0438b81de001c018853706160e2c61b8c45054231642bb81a30ed61f949d682b901be27ba1c5c195000e066c29b826d1486169452992030ed63e3c9fa8091186a0acc5dd8a37187e0e2c9214a538b4a07449fa922f16ad290e17b8c41189e0b2c5e2877d147b037c5ca4a37895e12b4521438b87160d2440349ef9716444c62b486997d62e043e0cbb50efb0e2c7dc4211844e21a2003c091031e1df44f78a370bc20a9c3c287890f161f643e08ba3186a00bc07782a9188612ac0038c3922123dd421d8211187e15bc32886048f8302440ed818f0492029c255829d054a2e94628802f01de001c62391091eea086c22c8c48800f1a043c983ab0aea1d4c3e0858f000d28de29b830b146e0a7462293f5189d28de62092050a8127be3be8537061602445e88bd5059627bc113822517ba444c5bf49efa4ae2f64434872f17b921a62f082a70ca616443c587bd0c711df629b830b05ee21a45e48bd117a62e645ea82a101de0e245ef877d17660dec0bc89c581be2dfa3bec22101220ae417893ad0f2a1df43c39243054e47bc5ed8bdd0a7a477c0d88901839a2f62434c537061621a414e8be9012223fc15387850e9a240c479803f24c2037c5c448ff989e1cbc622486981222f9c61b8869054e1cbc6204869844230d43c2878b0e9a1ef43978c410bc21664481863911e6194c3288c3d187e0844929454181be2e1a29bc0910a8214dc43488ff174630d45f382a9044223ac62148ff853a0a945d28be918a20884475d16b11fe0772434cbc917a22f4c5cc8221054207745ef85438f0a1e4c8b545378122066c018853701de150c5d14541812215044348ba317a200bc077853690d315040488543005e03bc29b886917a61e14150879322d62f7a434d18116fe48141538bdc8a6f14dc9b681e28a8702445d28b99054200c45d8857703461dac7c78869054e2eba2a0c54117460a745d245418122063c01780ef0a861e5c3ca878703c607742a082230ea6013c0dd88eb053a0b2c62248eb8f2a1e1c15388eb1881150e077802f0122063c13c87d10a8614fc0f187850e960ae402781ba91e72d5c14e8b5891d7063c3cb87950f0e078c0ee85410442088c3a9804f243a1cbc5f5488d81be2df2434cf8f0fca078c0ee91810a7e088413a8279057203bc5be911317351c8e5f48bf705522f22314c4af095615f439192248ba7029c28283b70a1a11bc25584b5111a28ea12cc0a70a0a0edc286846f09562d8447c8b4a840f081c0718b56840f029c2888505040e4cac0c9825911e2494c10582070aea0eac1208091031e18a46108c15173e306c2f082970826303c2e983010d02163c7d781e28c5318a44348297174521a6120809124560a9c3c2878b0bc2063c4348681184921a63e08a210b1e2fbc20985d28c53064c4788c40854f089c90d4259840e090461f8c350bbe10fc2ba803301221c447c54207a4a6081c15382110682096425a8ba284b3029c28283b70a1a11bc1208091095622344f78b1910d22e7c5d6824b04b218a2446c43f187d21a625589ef08a22c643d48f8f182630fc1259242848321a41208bcb053a2ff2434c8eb10d22232475cb9d17fa22341208bcb0a1e141414682a517f63034409872517fe22341208bcb1026302438883310956217c60180b7221122361208bcb111a00fc5b388eb17f2498406f8b82911b23ac446471b814e0d2a1cbc29d02cd09065fe839711e6301c1208b9d007a0a3c5fd93c9247e2e0c5f081c900ae478c3b58fb3242a3fc460582bb0e5e300214fc6730c4509065db871b006a) (ReplayFast.packedGroup 6 0x3824300816913e5060e369812103060baa1fac9191eaa19620c1c3f5240a060a342c3a10682082c34282b703f608343a0873d072636f407d87e127ca2764849810b13a51f869f289d68d0b07ec10685f707260d0413082490d0a18ac3f0829b02c11f8618c830f0cae2752342c3930e7a1d042c18685041a0d0485181608d0b1c0c34287368fa73fac91747c1874237a23dbc34713e11e4615687ff02c6005c432477d819e3d0a3bdc1430e023c7c0fc831e8ee714bc58044a9837a06fc3698c74861f12a49da830f05f636ea2c9c28f02c11506310852f2161118675581d11c8507c68e1859283df15c42a084610c0d05360f8915f03de053428c435f92620d7c3b9835d06c625423b9d13112851d4e94981848e471af4267909c8e3714cc8534629827a428487b87f48b9f0ddc2e745d780ba174e241853a8a8315c401983bc8a77027406b45399ba6325c0718d128a6f19a439b453584163dd227cc56d03aa3c9a228c091038e07821c4c4ef07a50b3616684ea866f16042e840d581aa344a188c5951f190c3e9da8dde85170a2c65c430da4a218e2145c28b1ce10a864ae835312790a7612b89b68527073c75b428b83aa38b212cc85b18c5080e2b98d370c09063625784ab031907f625784ab2449068e20390ac833b15447b74007800e1c6c1a4805a831b1c8435d4147975a31b425a8c5e811f2e4c06e8b60800f001c12080a70a22141404781cb028e06341008895034506360a3808f03960714003824109562e641878bd1169a47945eb838917a60a841018bdf096a096c3368a3e828f023c0e581c5028e029c28884ab0a0a06345cc830f17a22f745a68bdb23ca2f5c2b8843f033a1f4c7be845104b22f7a0c6c0a70a22141444a818c83e7104c2eb418d811e07340e5818d028e001c12080a711e607cc5d28c35189a313c625828d054a176c2cc8397184e314462386810ade12d41d587b70f5e1f820f9c1fd053a494c61e41a3a3b223ca047c1a3011e029c28684ab0a0a07cc14591091f220e5c2368bf1080e075c5a7428b811e07cc5f981a303362e6c0a38bf5014e14442828bed0ae210fc0ce87d31efa114444a872283e7068c0038241014e14142f482010b0e3e5c007902d03e5068e0478b9b005e051c5fa84ab1792074c0e88be717e22d3c8f28bed0af2068c3ba87d9033a2fcc5f7866f0dde4bea12cc2a102cd067632885db087e1812047c147000e09042558293005e023c38d82591462168c0ce830d03a20c4492291e505720a2c19b8a3c851730fc62f828b054215e4617924118d90cde25591e50ae61efc32885db0eea1f64302843f115e316a188c0df16910c3651889c4833b065c25784ad03390966047871b0526001c120834904b213e44e24259805e074c61e828b054230b41868c6b01de1dac3f293ad01be0ae491a8b90832306440e981d116bd06465a681d717b1023e188922f0712001c1208311066e0aa40478b5916ca07f47ba825916b5023e1c482a9000e090418883370526075c04781fd053a3dd462185d31871023e01780a7189a314461a8c4b051a28c41cb8c271712311c0c880ef011e01441d584b50e8e1ea43f042a985520a9461a44718e2231aa1cbc50d095614148848f91080a11b219bc197095e12b42f485870ac50c4605385110a0a168c18881d7072e30f2188c0a70a221414188889511e50c462a380070482029c2888505007e3e5c0fe81668527051c0038241032e143c25684b10a0a2ebc149819b0622151c2d18bab03ae2e8c29b8b4b054a0a745d0803f00c22ec45d281910d023e5c0128201013a2eb43928b7d0e2208cc4358cfe8623001c12082930336051c5d781970a1e12bc2568505245e2d2c0eb8ba30a6e2eac152829d174228c42c08bb1174a2df42b182330bd22eb43928711066207a492b8a6b05f22e9a149cb9903a62eac518888c833b17a48034147828e223414981471732001c12090cb241a0cdc5d282f70a6a48145cd81c5033a1dc43cf8fc1028e1cbc5d34147800e09040538505028e40b4906430f838a24020a3c389028d0ace0e6894a828f0a4c29a81470a8227140e2819d0ed61f9406f8b8905160a845c28b9701de4eb415d872f1715051e0a38293000e090412480a705660cdc18780df17010c3e2d283111e750ace0cb8c3517d2087c2d28a37276e0ad20a3c2930a6a001c1208147056611c45f442b385660a2c150847117ee2f945e48577061e068a238c5a51ece0c4600a81be85672f9c1888470828f0a4c0038241049206ac29c8c350622051c31482b28a73065c053850d0956141402d81c5039607345e98bd9169a0a8447891e517be2f6c23788f917ad0c3e3b587e522d60bdc8ea429385260a7438d4293800e09040cb85ef0a722e8c61e830f186e0e2461a81fd05260aa48658471184a310c5c38be701de0aec0e6894b0f224eb2187c0070482029c288850502ce07f41874539895e12b42ce85810ac511c627084e308e20b9c187c30f23a90c4618891d4828f051c02d42078bc6160c3908624800f001c05385110a0a081c0b3829305162f4229bcb99051a2e8a186cf4d034615dc6354207800e0664103830d0e360a2c61f88f110f230f2186c031000e024405385110a0a15cc0d1876b1f1e5014921822302ce0a2c1864535806200bc5cc438b8956137c26b838a861b))) (q (q (ReplayFast.packedGroup 6 0x17a41ed878f03e92c66124865b0b6a028258ac9630c0225b2304c3db0c1116ee32a85670b752c0e11a8e7c9603108c8974af380fa01ec4ed4ad3999603746aa4ac98bc2014c2cc8239036706cc9ca8638958b44cc10f42478bee091a548c25d04a2283a547c25113651dfe510877e950f092c99c48838c9e220a52ac59923d5294e1a4937e803f003c00f48f5874223d2524c6d327f913e601684f8831b160c0c641fd8afa07f2504c06714111ed600a87b49487011c95f463f892a18fa51ec6410c7a191401185628813151c204417fa70e05fa51dc3eb2551130e0a184c2946f073c86d49fd98ee29240709158906b097441a49f39976107a4f8d2b5127a031c4c049ef85020512240c48109d527ae3eb86048c970ecc1da864a938b2664846423f9dd63a2411f8d60933701ec647497986b2416a14ec25105391bf625586fc92971b2c17886f4928712ac8028faa9263122401148f391e60aba480c8e705d523fe288818491f3239c17448f3a1c60ab2473c4eb1fd64efa472d09b0cb5225630f920e8c4f0de4313488d8da61c1c1ba85368c4f0484313899c90f30d4c1a88a5890d735ec6fb84b51c0121a636983791051219638292c2905320a439b485b9aaa40cc73e48519b4637540e78c8a9077499c0cf483584a224ea15dced51cca0aec77048298df61d12367c4350be90b9e36782e68fef44dc48b47e1a5da2c0a3e0c5130a2a0c72123c22f048e195a3d8c5090a2611a23acc0e31b951a9615586f48d0b0d5c9a7464b891e008a313c27b0e0e4442312c6c70e6d12a622d821e88eb12a44bc847516321d045a1889f095225e423a8b190c4a2bcc0a684a912f21894579833b150e0d8c5624625895225e409b901106c22a1a254c62716321894579864b168212a4193873b1689192e3128af30c4e2c6424c8a868c4f061c31392ab1475189e473862515e60db456288e50e860dc409e8187030240e408d811f004a033c543849f06ba3812312c37711ce23943129039030e0cd427491a71d3621c404e92ab214118969c28b190c622a1a2fec3770e0e052427384e509be500c4cd45d384ba0e0a254ca8704a20e1a23ad31f150d0fd60e48cb687831ec41e042379d1208dc6b0439b8a160c821ccc4d909b616aa1c9ce97046635421b3c70106410d061d983b5090e008a195c28119f909961158e5084c31d6435242138492038468442078a8e43320c1c0a1074d05361b5814d1c121cf43a081831b2e09846e7821300b60ccc6fa8743040e381c32a89ff13fa1c4436e86c325d2025a103c36b0306365c1308dcf0426016c3a183331bea0534704837d05ee081c2bf857d1c0638340c587111fa1084e0e281d303a2084a130c36b0f81084e7038dab2456324a0c1c36b029a38241be82f7030609241cd8ac9042607dc1048dc127ce34440488e0d1fca1c447e2421383061d0c132418386d6411c1cc836b1bea0534704837d05ee060c1528e0c83071c44195879d0f260a8c1468d7d22d637820a6c36b029a0ccc0c18d970402084c9f241838e860dac0c18e070af6081e3a0836b0ba21fa4368912883070dac0a683331bea37a41d08dcf03a615b41be82f7030505361b58bbf0e7a1c1c3a18627040e17a40a6845d1c09081e1b583411b2e1cf43a18dc104c2178c41a82070c4a381c2a385850c96380c1b38dab0392062c3b58e050fc6120c69f436786d61c1c1b3931a84c30dac3a0870704c10d061b587430e7a1d043838587107618946e085e304c34d140648e0b22c208e498d8daa836b050c18f41839f76067a050c26107420d0439e86850fc20e4c050818307ea11d441089c9103e025c41193f3095243746f88da70dba04b42fc85fd0d821afc7da81b488eb1cf41c98de91bce37c41ae91bf13b2469c23a80c90d9237b408f85d281431f84342873d06820e8413080a107ea20a43fb809722ca2462414c9c922ca24723fbc52109523fb448580c302de04440b689b90a024d6c3898601137d12a66f887111bcd0fd64db89a50d86379c36e87111be102863f086850e821cf41c983410742098412486d30fea0284505851307ea24244d38111026e129c0b689af01762a3c24782eb07ce0fa40df43f58726092413083a106821cf43a086850fc2028450585170a121fd43fb83f50a2e4d7497b8df087eb0d0491192e481431fd43698e9f0c561ca4254827f10d20bac087812310ca0fd405087f793aa05bc48c43f581b2214490680d3226a025442b40a18c5620a43fb83f50bde07d432b80a126ba4bda414c0c31a7e34f46a283611052276442d87110c0217bc0fa8d49139e003c14d910e90cb1b4c15c89b3136e3f5c4848657220604dc30089af135a05b432c80bb10c921a631592050b4a06fc00a801b1e760fd44d989b71212195c8818601135e26b432c88659e8216cc4d543f587ea275448c80c310c90fd6315885b10ca030c913865725ee3d041fa48659a7e34f417d8d3490b72434061910301ce27440538857226912a625482e28feb3f3c9a2827b0953169425447e18e8226d43f0891b02de0444061916513ae05b44e381311c4d1f863a0826113fa20fc41e89b50e7a2804342839306820e8412491a10306271c3f089d7207e44a48d384750d92173c31580bb00ca14ec0f382830cb24a3c0748025090644d42d689eb00e20f2420d47e186ba) (ReplayFast.packedGroup 6 0x4084485436386c604dc37c88c10a421a6c82e9093214a4ae471f8525108a1c4c83b86bf0d8203fc2ee881f20451b264dc92bd128112a636184a90d923ffc1a446c99ffe164e83e87f6895312a482e87e10dbd12a64ec91d316150e8e6888edf190a075c6cd402b8e7a00aa1cfcd77039a35fa1c6c459095104ce03d80e48193209441b907d107d00ae01581870d92139c08784dd06d2469c199938702d21c1c718874301920084955859321422cfc1d8919f083220c4096402b85de00ac099894f06c74af44e44133805604cc1a4d137123904ce3a08ad5113e05341b1834880570bcc015839f071a050c19987071c620c7c2c981e9148900ae70382f706fa0e8c48589a51046207c4e380c3113e3ff491e929d26a200ac03989c30a0204d409990f11aa50e8e1d1929d1da63bee95e894c9da701ec7cf923d09a641744a44e0787463bec769836b0e0e4c6c3a192bd1c0d3bee94e913720fa26c48b289169c0f262c4a68e07127900860108015001e007473d4ed38e82246c4da8ed3138d3b7e68881d303a23262769c363029927de4fb935a95ab2b548b28a989d9f45948b04ec9874e0d3c8084e919922327c3888c9a9cf74e1c7b04e7794662692734c467133e11a2704c5490aa23822372c95b12ba408448643f38c8a260a03fc25b00fe16dc372906b07e5397e0b78a5886570c941954e5587761a745314e3f8d3e432265ac25b196938a603f93ce996b09544d44ca78332064c15746e58b6e19620e0c6e50dde13ac0e08cb51c7e38a40e78ca69c87193c7674e2b87b61462562c07b04b603a21c9c2f505610b9e7ca8ac4844b0e4c112427f84fe0b9a713c3250a92069c30992809c172a9c89b89d690b71fc442d4e09a06a282c2f785e3042d381e12790629c071a4407d82b69ae703246b98e9a84bf072c12f47ff864a1ffa700c325211504e6192908481e704e40794d078962341a5a6c567169937d6192906490af0c9442b4df1864a47fa4cbc325132d0ad619282b485630c9415842b7864a0ada157c325055d0ab619282ac968b118c5a248f3864a3e822c9c3250b251e469b3879083e30c940f8460d864a183219cc32511e505fe19c817e898714cc2614d7d864a3d720f7c43f03dd1fee0e387fa920f095432d450b89da41ba1d7c44713590d2689b89b684df0ebc22040f384de03ca1a1c50b120d0c961a18349064a35f26f0c353141936266c48ec9096a3b4a6e0c0d91a8136ee25a8dd09b57065c8b884209b2f14847fd47f586ea1fd24e2c5311389360e1a883808a4b129429285028a5302ec4d043cb8a520f2a6bed121070d35d612a93ba9ae314946b8434386864d22688cc8b1baa07546c84d0f9b9e34440718c928eb3323c3ac8d0e9ae7432c8d342cf95da265458242cd859e0b326b8c52708e9354e292931c87ff15b41ff84f89a33346406e8d529aa308047ba4d378bc6120c87e476384021d8a699c0af0b8605548d84d1da04e0622169c2d105a532ce22f84a2840b08146594d078a6604fc28c4d039e1233c41f68f0299ff08841148e90997f34a465f8eb492630ecc1da893099fb11fc0514ccd8a6649f265fc0df1acd32ce04c8fcc990714cc63acc7502c131de11087cc97c32f8475a4bfb830e0582509cbfb1426395a63ac167027a062261bc581186e497242dd235072748dc1c9885a976b2ed471b8ccb03aa3ada62ccba11d692e1e2098b86986f168c914806d186d2f2e3328c5895a72f2c5694c5d848a176c0d94bb7976e373262dc3eb094531662ce8b4098af017c6664225844a4fe25fdca1317f638da5aec50916b9315628490ec988b142c88d4c3780d63f7a615c4f10111309e298935b1d323cea610c3e52359303655f8fd4981330247734c0b80ce46b211bc2371cc9302673281c91c81300e151839f02c10a2e1458c030392073c6554c078aaa24fa602c08b2359300e7238cf3038e39c2600d2a1092a4e8a5ffc1511e9609925fec43f07792fee0e38cca95a72b4c68e4bf981de1d2a5f0cbe1004d2a3e547824d26712a3e54789e297eb131c8844befa1423d425f5d0a1030909960ae9365173908961128d5104423532112c22504c92f860718d2897432e846784bb7976e34f25ebc3170d1a0a225eac40507a52f4690387cc836716640d94bcf9cee39b425a8d8297972f2c63980df18f52f2e07080e31a0d2f260718d2a978b073465c4bbf98a2311c25a8ba4800b3e3c002425f920608b412f4bb781c232421c9c393044e08946b6408780c200ec0434bb5976a32ac0eb8e46976b074c0e88cf29427284c0e881c51971127623983eb09392ebe1169210975b16442cc8e70974f15cc8fa939a87a30fac1e84ba3a35648625d0c0e11acd21862cc886124412e760ae81510a312e6601d91ca97272e2c3ae91f2933314c44cc4b8b80623de2522c1f914892e1e01f92c0970b1f3c3dc8638970700fc91f4b818bbe08848bb93a696ff019c29d4b6788e62d0a5b0c66f27fd0b4e16984ea87ff1dd43dd8b4c810f472c04383ff082246da5acc03b24992d4611085950b7a1eec9d34b4f92064e5452a4b4d8c9e485a3f1c7e30ed6062a1dec0331efe0ef25a4d25b0ed52d162c290f8950f2a1c128825d13652a1e1be8a8696870fac24d483b8ada20ea5a0c4831e9d2cfe01d926096772cec06192329677259406389348f1f)) (q (ReplayFast.packedGroup 6 0xda419383531456332a1b4ca23066b01f4863414d829a24a42c983350646286a19ac33504d618c450643358b260534494818706d20cd46b94593944a0534494859304d60db489c45939bc2164a304c05b224245ca2c9ca0d06fa201c1c2414d829a29048a38593143645945064593829a29042c987390661164e19d8a2523ce28320a6d157144a053419d915b143505362c9889f029a4954512459384d642ac198873b20b628fa217c249085e32822adc11914210fee1fd840b09d5151605b90fa87e70fcc54b8645180d0fce061898d018e0fca265c06d05a512e60cb917e896f3b2c7218ecc885f194c79143a592c6227c58e43659f02252a1a2cdcb03ae323a179d1d520e6282a143c50726ed032637684b881431c0c9ab407f8ae22ff2015c73d01420db4064807f00561d044c7407f8e861d0401580a106da032449e802b01420db4064898b0676257437c852100fe25f430087130d22228c4c386971c7e0dbc408880f04aa0a1c483909f130218ac319862f1416151428987c7259e02ec562928f0b7d01fe01580a106da03244c5893d016e14c4050802b06da032412a8287130210bc8618975251e02ec03f891a850f4fb448d41838a9a05bc453410981664c8a064c74100560324050836d02121822064c741019105a62ad8e0881930284015836f03060cec1a287430da605a4064811100f6096c093913d01d603ec54580a7213e4c2c85c418382220d1405b836502c21e9c0c14169961205bc54a40c9936a05bc4eb402b81420db4064802b113e1d0c4c69021123900ae0508743005603241b6837d0a42227c0848169074a042c4518691108a0a1c37c82f30e250a1e44f852d050e4c543db43a586fa02841b6802b0e86032444f81690212164c37c852120420bcc389869b122d0bce3a192f682130cec050402b8192227c290853101420db43a186c9096e042414386f9021604241a2874300560dbc74f86d3016e14c43da81672616145409f8737074a3cec9628215043617dc30887130d2240bc56684cb09ba4adc1d8845914923e0c0dc91fb25310a1e4a9907f12b5042625583450e860dbc01581431c621c1c17992e7067a4d1423b81e9021227142a382868d93437c25bc0a106761d0c1a280a106da032405b889f0b261be425b89852042245a25bc5210a621a6c25b90928b27032444f86d701420db437244b7896e1c4c07d83b70bee41b2064c0c90b2602841a2836d06fa0dbc3a18183068e4af44bd40c9868a4d7428b935b0b260284015836d0da60dbc3a181830e6e309c6de80c88b2702841b783452042060a254c0ff01fa1d2a1a4c8491c06445a0c1c02b030502863a080a123220d22199c0b70666387a1a4c349014212a43fb84a90b261f04364895c8f833ffc97a91528b2712a42c9893d06ba25722c9cfff23a112a6085802b11e614b42558345028638c4383836b25ce0cf45298283050221340f48e0124de39ec35c91dd25750d26050919101420d24254894f02161f04296907f128a3f6c4ca8f87076e20944a344a9814214b41a2802b113e042c955816102c61e4409882091d910d2605083490e8614b483792d320cd0d26050852d0056227c08593751c021a447f643338c323112050c02b068a0ccc0c3813d06e240e40c092ab074e0194050808313350cce1998349095225321a4c33306921d0c04b8a5901862b144e34349866644dc8b289b486670ccc44f85930692253a36fc07b1239164e199889f0b261b7c3e0c743012d1b7e2c986de866700ac3a187c1066626344a7893f226e09540508dca866704441998a5b02de3e7c3f08aa886673ffc199916514d50cce19992bd01411f063a183450f82207c36f8096903f00ac83e81f11fda379c4c2834f0e222c641d347c1868a00ac08887c11f3e02841d38333069e454c92a93aa8fc3028419947c1805607c495e834f030518b630087128c13263c586816f1531157e30481f488431f04734831887df0ecc1da855f00450fa61f784e707d210821f7cf43091e14545f543a1a17e0e3e9a2920513390cce015833325d50d8e383814b063d0bce199836b0e0e0082167c51f0a3a11d20b4c34712f500ae39e874305e600aa064d2bd12b500ae06482cf02d2061c1b6802b25560e3c4eb883d107e271c4da835d06e238148d0836322010e3e16783ef059e061c1c7910101762b12064c0c9059e061c1b6802b0742028495589c913b2210442189b706ba0dc481c91cb214202bc68740c9859e061c955919107420dc40c38f2f023e043c8d0802b06da18b41a280c9025203ec5fd80af004a06640cb830e8c5b26e483e89d287430b3c1d083efa26e18b21d0c2cf02d2061c95585b504b601ec0c3838f07424684880926119a63344983855706c7473c24f42cf85de0fbc3f083ef095200ac1f782cf1ffe2c32167c02b07de04541b18fff09662c2440f80fb20a20b3c5768af71fb61d947c348258d222c1a1f7c3ef012e1b7c01583ef0222209409b811120220d847cf89a4904b3e7c4dc47b792b62c1c4aa43ef86c61edc1f78823a26e24621f7c10b0a5a0fbc7f693a1261a24423dbc02b06fa227c296810b26ea44dc3db907f20de3ffc27689cc8fef2a9c72f894c86c700ac1b187f6903f3ff44ae47f79c161b243f0cefb138d1b267ff84a9a26e246a1b1c02b0952025c36483630dbf) (q (ReplayFast.packedGroup 6 0xed405d80e90fe61332135c21b05de099c13584750d36008c7f68881216a4d3444d426b84360bbc00d8023076a09ac32593f101760bcc215833184a24ea2179d33d1fda0bcc42488a5268a2212179c899268a21f2135c26b04350bbe009801b00561d140098023076a09ac32593f10176237c454883e84d71914011426780460ecc81e821a843b124c00f421b8026006c0c1c02b0e8905361928c8281b704f4042c3251e3d006e39d86fb095a0ed42998519026249ec93f873d003615340b7847b1125006e401880d100212642a640138e7e00ac445801300562314042854d0a56025c953833b03062032009c01f003617dc0a680130cae036c315864b017620c4074401b803e00ac10d888b00270ec4009801b04d618ac32c85ad043a03a405d893101064df210ec21d04d618ac32c85ad04ce021400f802b076201c403e90ff26fa23544988601017623840738533069a029c21f83bf18e909ae133821d003e00ac32580bb158a039c05388330c0210fc4219297069a03ec64142678762196c32b85ad0c560d043258ff526f9086e05b821a843b007c015821d01b6131c45f825d04cd0876015826b043a131c23a426b87621ab493f88bf114a3fe493d880a843b087426388fa843b021401583b10c02131c45f825d0cb6195c2d6862b0c9602ec074901304cd036e01183b1076a14c405b9184810b13c400f802b01b622c403e826b09e200ac45880130036021427783b126b23e7467d40db8026006c278808509de0ec410e88f711ba01f4177935901b623a2177c4f1043a237403e801f005609ae29880b7064a221c63a421d89e2007c01583b104ba08740c4826b05de14c405b821b0a8245342fb88e10dee2bc4193847711310bbe278935911aa0d04315909f24f62382135c4f10026006c042801f00fa09ac9ac86e90de204e2135c0b7043617dc03e825d00460ed41d980e901761c54247426780460ed41d988db00fa03a405d848f12624fbc31584a3014e195c2fb821a843b0974009801b09e20214277801f0762087446d807d1916325464b86f10946266c21d80b704360f041058c84843b1ba400f821d064a03ec12e8013003613c404284dd0de2266c4188c8b04ce28ec09c84a3016e086c637820b03f6321464492030eba2e2a133c0e9259202ec7a88804843b004c00d84f1010a0ec4378821d106231fa10ecdf3096a37aa10dc5310891083e19281ec83ff0d3400f41ed8436007a0b9c1ff041e0c620a6c88b005700ac00f4119843a007e192801e80b7029c073401f803e0cec08c401f8232007c135873d06620db40a6817303da1d04496884b021614b483f805b132a3e1c7ed8765124d07b60a68119003e09ac1b7874f05de0bcc6de4173829a007c135816f0e82156a0a6c119003e09ac39e83310a420dbc1b68923140a0444061816d0262140409a8173029a1d3c1779147074e1d0c5148249144e1a6c85293a91c7e0f2c1de80e682e7046400f826b06da248c3a08a29113e18b202dc92502de281a00fc1731ff205cc02d837d06aa007c1c28807123d007e08c86d302e6016c1be813d02420de4813939303da007c19885330df61cec875826706d62a4473f8c1706023d2c9498ea10c1a16942ce90bf1cb23b0c14691da86d74484758401f86fa0c9c1c185d3100e007c507435586fa1fe493d854d0662201c80e417386aa016c0b9435582320dac1bc892282e70444862817280b7016c1aa937880b70d3c1b58353123e04641a9805b003f1cec198837d0e7e284485a801f0299016e08c8353141e0d3c090902701762b1402d436b9246046409090270176182218dc0e102e5046608c831b08a609ac403852a86370dac50a831b06620dc41bb84c309c61384438902686e30dac50a831b066204641358921031242cc0538afb14050c6e08c826b0636248408892af14050c6e1b58a150e0e050c08c826b06ee3a6c1b886c70e7e21c481880971186409c31584e3213e2864298831a86e30dac50a8e9b143e1c1c0a1915f07be053434d907886d70464135836b06620c9c9e18a0286d70464135873b1186280c131c3530709061e8849141056d04661b58187142a0dc427b925506c204620c3c37109ee061c131814d0c5a04c4796811886e313dc0c3836b06e2142c0a68263a0fa098a285c4f706d6061c1b8850b0c5e13b48a789248c5f14b427b836b030e41bc1b8450ba0721cf426e833120fa0534296906e86e3248450a903906e21cf408d9101066207b437c830f05124644344814d0d36354c6e382fb1c1913de83a862e830f0dac0c384f7142a05bc50144f79ffe45945024187830e0df427b436b86fa1b241b5818709ef1d3c490852d0e8224b48a7850b12490dae1b5873d09ee0cc21b5c6c90e820dac6b9892c8d930df4364874f0a5a12ac0a1836b25c51b2639e833109ee18bc0b587411d9d18be3a08a1e89ef13dc07d9093253a053227bd1bd233205840a68531014e41f434d8a190e86025c9b784f7079518b629683252535164e19292f088a7016c89b8a02879714743164369864a0582191cbd10b79098e39e833081431a4438888e4803f0484135813d0a5a12ac192810b04fa059c83c869111c63e1c7c28b2f07620edc229804709b60c8c37d80a106f21c141989027003e439c85e80250796019c0dc82ed051a016c13182571032) (ReplayFast.packedGroup 6 0x204c0d3872518be15bc38888851e721f3c7c781df171a219c3d48418910b0974438c25b13cd1ea625884df09ae219c08b841d16b62fb43db887089330d2c19283eb09322e945df87810f523e3c1928c490bea090419281930956137c26b802b1026069c626885703be1edc5c48867083912662ba834b0bea090402283250326143c282802b1026069c24c8725028e12d438885df110a219c5be81df0f161f6430186551752104c5d548858962137c26b841d08322d2c3db80e116fa045c5cd887183964c944f345f588ce02e224cc34b008a064c25584b10056204c93281a710e2215c24c84130bea2206030887d815e00922fac4df09c2199c2d592688933143c28684af09be135c20b84990cc617d2438c02b0956137c26b841d08321edc42bc85704ae096c593485793c209744fd434b864a0d2a426cb6f0e222dea3dbc6650b8a49a203fc09100fd11c6192816688d33184636857118da19545cb85df0a2214140ef878b0fb2180c3db8471039a3d92233c467092e064c288850d095e138428284d7005602dc2378617064a13dc31082a3055611a4425c6f50e8911a62e3874488cf14342828467102611a20dbc599036d21162578a3c90870c9474d41b98d5206e2092cf33024a12b241fcc57010520f6024804502c1203627184df0962203241bc14321a120ce5818eb09063028c8da8216905f03646ab477f8c56427a0dbc77f036d16ee0e685ba8c970c9432544ef994e13ba2a2ce1b042d07fe0ff85448f8300e49b54117832a1f02084c197021103ce08b80f2904b066434483a6903f05745ff4819839a2d423c8c3250f21156e059855a901f203c10a439b8a120e6a40bca5d018e2b6a408c2fb06023a82407c67502311556603855524d920360378024901702dc133846a900f27344f6832713b51ede5f98bf70e222fa2238c50f0a1a1edc2388c4a900b2f7c5ed871117a5200e1dc8a1d109120066e98d4101c2325a3fcc213004d1fde083810300491fce13e82f48fc309ec17a453f8206041c00d4273990e322c0e28c8480133e3c3f2827304ea002429f81e28f83025403380248f6f319c28c47b5983a1462084c59d021117b623e85ec8f4f3dc49cc477b9d56193c7574773839a38ba380c65f21d51186230870103aa38d23b2cf8909ed117622e8fac85db1b4c176470183ae11821f8cdd31a26037c6a0437186e244a21ecc07d215e0f6458083f0867f1c0419f81b48ebb0ddc3958e2a8427084c68480dd1a4112de2b88cac82fb12b40be442f896e10bc32a8ca08e9f16ac1d3474b85560a640a24165864a05923a0c325189102d609e80b5253d192e08586b70c96449c4cb46af864a37f2304c3250a661abc79e434796360d1c596401f8c12007a0b9c173003d1cf63bd801e8027004c00f44b98972007a38dcfc7003d0cce199801e8e2f464c00f416982d2007a1c6c38d003d0086010801e8b37166c00f42e785ce007a38ace27003d156e2ad801e89ef13dc00f470994a6007a37fd35d003d1bde42b801e899b133400f46e5a086007a364d10d003d1b169e0801e8d5b4d6c00f46a79156007a19ec33d003d192e38b801e8c5f4b1400f4629a652007a310ce1f003d0ec61d8801e8c23184400f460f8c1e007a105c20b003d06960d2801e8413082400f420d841a007a059c0b3003d0806100801e83ef07dc00f41fb83f6007a0fcc1f9003d07a60f4801e83d707ac00f40af815e007a10fc21f003d086610c801e8c3f187c00f461d8c3a007a309c613003d069e0d3801e842b085400f41e783ce007a30cc773003d185e310801e8647165419145458a8a007a306c32502c5182e19d80968c1314cc9c1431f82861ddc19f870121660c7c8ce899f05361c6a277c4ef0de917ae26c84e709ca23e2002cfb30009174e0af92ee821317bc1d340138026042225cc01309710fa600983e88b87004c8e7459b802639ea2b1c0131b55156e0098d328a9b004c606454180262afa285c01317dd14060098bea89ef004c44a44f5802618a2277c0130d891336009860a8987004c99d44ad802642820bfc01302fd126600991048927004c9e3447b802632ba23bc0130bd5114e00991348893004c37f442b80261a9a082c01302090fbe009859a8783004c81a41b9802606e21dfc0131f050ed600985c28767004c38443b180263cd21d3c0130ac50096009802486c7004c1b14383812e2adc3008aac8297004c271806502963d6c012437d802613ac55f81751e8d0dc63638744816b02c405a836f80264284797436d864a39021b5c2091ee90d9e30b801e84d7065c0cc826a86ab463c00f434d93ee007a1a0c86f05e71b4c0ca819906f2048417642ef8e0e4e72135c14906cd055e0ab8155043713d400f4217842e007a011ce99003d006e009819722e1004e00d80130436008c946852d09da238482884d3102e1b72011c2f305de09ac2a6821b027a4a3427684dd278a1534011863104a20e141a7818501764ea444c934d10f90bce10d928d09da00ac00988b1010220ba135c3ef05dd02de05b801e8027004c00d890504360ec41da852111c61a4401588cd203222b40a1870707bd099e30c801e8437006c0098023076a00ac133826b11a6233445f88b70d36212445887f304350bbe01580130e8909ae2a68023076a0ecc10d9303003609ac10d82510046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x392447692c11e220fac203856d03a6486478287c900724b42425c3250fce35ac7248c4d109633d40fc8e951fb21e143a68f0b109a217673980871dd121361929215039222bc788484b80e20c946b587e71c9233d478581f91d2a3f643c28f7109f23c4452187c11e091f9e3f387ae901b00ac13447e7864a1f3e10f87b780563d4a3d7c3251e151ea608591088f2b0c940e581d70f2739cc5188f108f1f0c9465f458b89c2162a323c3251bf515d61929178866f0c9419b44618c8e1b3a1fac4610ae9070e65281c307ea32a20e1c1d503851e066748ce3087e31c23a7c3eb1f7d17b60d4939e860b0c1436e4167807602540b3444f889e17b22aec54f0aba188c22a416389b64492082c023020a058a350c6a11c9911de2be84768e4b33e478b83ed1e311c6e75c8f110ca63c52362c3251bf11aa60fa8f3b23291a8673c81c51d8518664e589a902de243a078c56f01e117d62ef88188b17137c257874e8aeb339c9008ca88a6b0d649a742ed86f20bb225bc3ef0e6d0ba636982e8806700cc2b8843f1f150bb609082ec83bf14c40ef44999416398a10cc09d012a086223dc47b05d911be1a78a0b06bd11a610a878f043d119e036806b28024bca22ac193032e085a1d8d3370a310e5e29885f7016e42c20a5c14b01ea41320a5c70706ee41340a5910086d71aa41d8416382c2058c8d783b4866f14cc39242c582ba1e3422a82648567073c71242a98552394c0e38cc6855307540e48cb0853f19f47224275913e243a12cc3251d11092e2a285ef0bc6085a0efc0b708dd05fe1928e9b06ee05fc09280b302c10696192810b0c41059e02e802480ff144462b83b4806f09645b940098416002414b87808013002410484ab000e3e44286850508de21746314009864a1e0428685050956001c7c8820908de144428781f704820c84155872500122dc45b78b6b109a0c0457c400983ee090400484ab000e3e4461c8033087e30d40488f790eb61d847c787d91fca12dc18087111865002610485110a0a482a003c009064a059c003400980121c34003804d095644240c98325006e092c1ea8d51048201fc20681a505560a5c0ef8511096201840129261014901fe003824b1aa209042559109032612bc27b845907aa00dc26f84d7083e23c42d1807e8497001c2559109016e001c01580090e1a12ac884850d09c2141426b83970e360694155884a834b001c19281a4806f001c01584ab22121434282836b006d088e28881e18a0a0592004c325001107762b380f18b2a2e02004c009000e12ac15580f0834b12ac0784009800e00240b3c4ab22121444151862081e344242888620801312ac00391090012099c2878619005603c49a58871151d03c600380f1182614d461f40f18bee002201bc71b04d10026015850f0a0a1c9425580072212143427084d7016e0e5c38d884a800f119c192800705460aac14b80370012059c0158c35182630e46218c250e2203c4120926516da10fc58f825713e903c601585110a1e076c180832115c62764196824b27721e62004c037000e0a5c15582a3064a143c282870d0e4a08044098241186a304c61c8c43184a2db42ba868106020244196879d0f321e4c3f38f8f001209e435081dd01e21b0c11182210589059e00382a302ce0784120416789c2138c00382a3052e069417482b9006e069c155832508ce064c14f8c35188630fc61286810602059c13a88f10f2a31043c380ca853f308c60a8c0f183e1a04180881304ea2da43ca80910f0e078c60d85d9053d069600382a3055209040d28813187d0aa600382a303c3080461f416789be135c0b3841c834b064c00382a305560a5c01b81a509be135c92e8b830839069619281a503bf138426b86f50a1e14440ed8321095630d46098c43187a30945f38301039a274c4ec869b13ad06960ed86c511e22db46098c39188630945f38c4101220eac2ba86810bc228843c582a680ff2db46098be716ae310404881cb03c100de003820b03ee090410482a307d601fc01b416780c2268a03fcc3900fe2db201bc007054630fa003c037054a001c1a591a31825001e01b82a505320c941f5800702ce09041a581a508260a9461d41a5902606940c9886703be0aa46148c2d185e2f942b585df0caa2062154c4df09c2138c26b9053060246043c2874d187a0acc5f341df832600fc2588880834b312c62686550ace177c40c8b8317d1059e19285110a0a17d40b34007800e00dc15281a50bea2db20d2c037055200dc152800716da09040d2850f0a2200dc14c832506420a9426b84df083210742c581930962204c3db81df022e2d5c0158be7184a072c18087a883bf00dc26b84df083a10640c9858b10261edc0d280af101a168c3738336806f1e0424c834b0bea308c192881318da069c63083ab176200dc022819309be135c234841d08322d943db81df051a310a0efc24118a200ac288850f09620c84619830101de077c5cb811717ee072c3d4c9cb04ba27520efc18f0126077c028915488d31e0424c834b0bea0904611832510260fac0c9886718ca104c6358b8308d11e06104834a89330d2c2fa824107d6126460c802b173e1e043d787d70aea0c9460a850f0a0a204c3928c1f0e22177c3d686030dae19343a24499869617d41208045064a064c28784df0a0a135c24c8c470056) (ReplayFast.packedGroup 6 0x18da02bc73b0e7e015c03082db243a08ba02bc3250456015c71687430aa6395c0e987931ce1154e19292911cdd08ae192805704561cec3a1873f252239bc16dd22d245e1b4c2a385530b52166429b85090a1e18f43e982d305b60abc37e86ba8c7b01844d1900f040e37d22ccc06105be0b2c16a82ad055e434c7d486ba84570c9410f802b0076015c092873b0e7e0fcc1178d4d0456395a117c325245a3fa49a2854484570c940388229046608bc73a8f01245a3fa41ba8544845326a44db89b5215624244508e7680af0c94092864d00ea08a43ab8455043e085c01d809900561cec39f83f30e9a000402b8c4f1d7608ac4d489b7136a42ac6ff890902a20574256875d204d00061928d6d1aaa176c2cc8093045a00021f9c3250e7e1cec10f802b042e026422a81250c9a18f4322824b0e52050c2eb80b707e62e241328d3c87e70fcc59d89f12156242406389148eaf0c94092864d00ea19a439d87430e7e4a44786832500ae359a3a6c3251a96015c725422984520c9433c873f0e7600ac948838f03920a7a1c7c3251e1108a619282190cee3ad419281c51c89086619291e11d6e07147234125864a08a43a681ab0eae0e3c10f8217043204943c2438f864a08a43a68757035600ac3ca805d0e7e3d4c33c838f181204640d7881d21d60bd23cac325035619e414547578356191433483250ead1d3619282290e9a191490286690eaf087c9d187848e9b0c94114874d043e085c10c81250f0a28c45da474d864a08a40158f530e9a0e3e1928679167e1e541454229864a01641c7802b04523d4c3ab8e6f0f2b025491a8f6f26c6302c321851321d51d5e192874d823206bc232923521d649aa232c3251cdd08a602c867d071e016432680750c7e08a402783250bb606cc1218efd072237e2114c325071e0164326807508ca46b40fc84730c7e08a43ef87dd0e9a3e943ab463f864a3c32232c32508ca0e3c02c864d00ea046429d84730c5218fc3b587b91e1a08a62ed82288d5f0c94678463f864a15cc96c91fd18e518a6192829e88cb0c9402c829f00b219f4192805d071e193403a8f0d0bb6166459f81191a5214ec96c847316910e3e33480588453166431b41af8e0e2192092c32508aa30049d192ff254219fc31f85c908c90166192821f042e01d459f8059024a06bc91a926b071e219487541af864a00ac3ca8e751cae08c4735853d1b510166192821f167e00ac10b81db00ea1e9c2b981250e7e016475d8ccb0ff60ae417a862880b30c9432681af19ee08b404986af00b2417a0d7c325005619340298093035e14f46ff41af864a3c0411481ae824b0c9410f802b042e1154322824b01b246b438385cf0e7e0ddc00687e1024a02dc61a881e8f4f0c943268e371956014c0498e4b0cce3912049c5db01251abe1928cf71902176c2cc80350d5e18e20d7c3250056014c9cd876b1f6648843e681af1e260ae433b82f51dc91e5619287850c9a39d47168cb90bb64e6c3b587b90c722eb43c9c6771cdd1e161928a128e37176c2cc8605970a1812000c63900021abe3d387de80af015c62e45d786ee14022adcd4b01c232aa1ffc3251c6e3adc1ff8cca88cb07d41f79030831f0c945db4093845a06ca03ac32500ea3c544338eb9012635ac06f8d2b0f5e37f4626818f03cb05440ae93d2831f0c944338eb9012635ac06f80b71a55024e19280751e2a1ebc33388670906467c250843b07d607947248217043e024c5e585d708b60a2c0c741e5864a1ebc4338eb900ea3c540f285d719ea49945e441e5864a01d478a87af0cce467c43380b703d9063e26a8f0481270c942d288891682046203ac3251e160c943db8eb9012633d40c78e73045a038c695802b00ea11944d4926504ba2b2474a418f864a11940498cf50f6e3ae40718d2b008a03846b5811704fa48d2049c32503ca39cc049805d0f6e3ae40c78e950bc207b4232803f0c56439c5ac83eb080e3c4438d8f050ad62062049c3250f6e063c74a8465007e3ae403a8d6b0126156c73992c1170e0fac2038f111e0a15ac90c87c71f1e0a9a2adc3251ad63a542f080750b323e320c7c3250f6e3ae423292651a56156c0c741e5970611920c7c0df1ad501d6433832500ea35ac75c884d064a119475c8b83011239cc0e68f1108263c2a03ac3250d5e33d403a87951d7101d619284650d5e33d43c980751dd2212c1928c0280eb0c943578cf508ca1e4c69580291e223ba40e78e73145a28241468e951dfe3b7418c8e87031e178404882a3047a079442a8d8d00ea2fe43c24793864a1e4c1048eb88f270c9402281d703963c44739806724961de613e81168d5f11942adc03f24c111961928e490ef21ebc232855b19ea01743e78325189a2d6478881c910b9156e19281d5038e1e4a232c3250fce39cc433821f0ef2156c980846519e9156e19287e71ce61abc3bc8867043e085c22a87af189a05d405b846519fa33d402e855a8fcf0c94357877910ce087c10b84550f5e3134033885916fe05d423f855b973a219418b855a88cb0c94433821f1d721ebc724890308ca1f9a433c7b70f5d212e33c82688ef30c946b5884b1d721de4426c0e119e91f9e19284f903163c445218f048ef30c94785832510963ae46b58e490fce39cc02b81c5175e1de43b6818b1e0a101c04447e7864a1f9c01d884b1d72)) (q (ReplayFast.packedGroup 6 0x27a21f4cb39106e2b9c410896f027a235c0d283e8906f00ac58893c514f92086410883715cd20860158b11116e2ce48558821166d22de0888821166e227c82f8776906f00ac7fc8b1090431cfc59a802b16220cec55d87959eae29f23a4c13d21d64a544d0473d8b6e4eba1d0c02b074117ae26f85ea8743173c3f083a0898b376c6dd8d78897722dc21f879488fb335c31e433f807600fc10f42a784321f3c0e988d4800715b43a487c70f923e3c3b682a700064252182c13d0a010bd601589a7136e0c9c4d4426984d20c1439c89c884d309a404b83050e762722134c02b05ea00ac4e389bb20b60c144e4833f121604f4134862101f62acc348835b8df61a9a19fc34f113e4f5439e88ec84d300ac4dd905b069e09743268305139214cc09e89a504d20d4c6098ea91372248441b833f19fa11f417e4305934a0c14485835b09890c1601589bb060a265c4dc8377098e270c290870d0e7e0dc404b862b04ba427c32b898d137e1c4425d833c860b265401589c7027a26ec19389b9060a0cf40d280fb2126270a182c02b06ee271c3868821137e0fa44e1869b20ba1af4894862b202a0c144e043e98056173c140884303ce0ddc383813d095614b41d88709202a170c1f449af80560bd24cac02b137626541c34997805626ec4cb89952039265e01589bb06a626924cac25113490d6e01589bb06b626924c6c02b070e26ea4c5c193032e07fa4c3c51508e10dee015837a930b142428b8164930302dc37f8903188a15fc5ea497d882a20fa4bdc70706390c961928d028abb0c942ae4105864a041222ac32508a911a6192846885170c94145424b864a092a1d8c325076125561928f9a900b0c944024831864a20c249fc32518b120f6192883c87370c941cd480f864a203a310c3250c4106d619281b4816b0c9405a4023864a008a0b4c32502d11b2619286c886ab0c941aa42ef864a0bba1b1c32506c524f619291a892630c9463a426b864a09aa10dc32504351cf6192873c850f0c94143492d864a4b9a210c32508410cce19283328e2f0c9438b438d864a0e32494c3251d21008619280208b370c942cd4225864a0892173c32505cd216e192885a924f0c945da4237864a08da492c32515a508fe192823e92470c946c24921864a49ba48fc3251759246e1928ba092330c945e7486b864a21aa48ac325177d0aee19282ba8dff0c9437f4911864a46ea2e7c3250b9d0c3e192830e920f0c947b54905864a4a7a372c3250dc9240e19293e891f70c9469248f7864a4a1210fc325043d23c6192930a8c5f0c9431748ed864a3f9a474c325270d2396192912691c30c947474545864a151246fc32523710856192821491bb0c9483043bf864a0efa46dc3251a2d23561928e2c91a70c945f448cd864a312a462c3251ce1230e1928f0e91830c9462848bf864a3b8a45bc32519dd22c61928eb2915b0c946fb48ab864a39b2454c3251e05229e1928c46914b0c9478348a3864a313a450c3251d75226e1928cf691330c947894895864a34b2449c3251dd5222e1928dfe91130c9473a4885864a2f4a08cc325023122061928d94842f0c9410b4871864a2e92433c3251af521761928dde90b30c9460a4855864a3ac2426c3251da9212e1928d8a90670c945de431d864a0c7240ec32519e51fee1928eb68fcf0c9477347df864a3bb23e7c3251cad1f361928e368f5f0c9475a47a7864a34a23cac32518e51e4e1928da88eaf0c94732474d864a32e23a1c3251b991bf61928c908db70c947724689864a379a31ec32519950c86192832086330c9418c4637864a3a5a2d4c3251d2516661928dbe8ab70c947284553864a39f21ffc32519850fce1928d6085d70c9469e42db864a3a9a14fc32519bd0a4e1928ee084eb13841758a468467331474e422f88664c3a0a0c325042a117c10b40a582820292115d0bf0ffd08a60cc82b483731a2414486b5052206e20f6c325069e0c641af4161864a04f437f41258ada072468040f1864a058436d862080af00ac322805701e2481409281ed064a08a40eb8bc484530c9411481cb0cc639c2114c3250cc633ca0f6c3251cae332c331829281e30c9402b80010cc6199c39780f11d6e07b472b81cf199600fc8e58d1d1b9907b61928641245e3162078c38f064a073465f8c59125639ba02bc3250c8a190431580010c9a01d439d86630cce1cbc02b80bb240a03640f680a724ca3a6c11489b7135e269c07384791b2e39bc78480f11d2508a6192822919fe39ba114c3251066395a0f6c32517c20496192805d274614ec0f64057864a32fc62c9265245e359c7378f0927b63a4a000c32500ea049402b873f0e761d0c115821f0002198c5da80b307e500061928075024a015c39f873b0e8608ac326822f0ae608a46b68d5518f6176c0e8800123fa35343b587b9046618e462c85910cee35a2119c32504662edc128827513c908ce19282fd1142216a114c325024a015c39f873b0e8601d4115822919ee038475d4229864a01d409280570e7e1cec3a1822b045e15cc32685db053e19fc5da822923fa2e9c3b5843b0f7203841ff8eb707d616447b6849a84530c94665823304510a7e192873b0e8608ac33b8c58845f0c942ad8e3684570c9432693210cd24a4414f8325071e33c41928d67064a3c3427c876b0f72176c2c88639018e) (ReplayFast.packedGroup 6 0xa5c18c402b805607b230cc02b0c3127360158cb488df00ac23748578056215a1d2c02b0749205e01588168fe700ac3f947e180561f824e5c02b25210dc60158370868f00ac1a3438380560e0a498c02b126127260159014872700ac1c9414d805605324e3c02b162927160158b3a938700ac547453d805614f2414c02b105121a6015886886bf00ac1af49c1805641a24dfc02b268d22e601588b8905700ac41548d180562342467c02b119d22ee01588ba919700ac46548c78056231a416c02b1059232601588c8937700ac55b4877805621da439c02b10e521d60158874937300ac4ee49638056258a4d5c02b163926a60158aac916b00ac45a48b3805622ca4d2c02b1645265e0158b20932b00ac538498d8056277a4bbc02b15b52596015896492eb00ac557497380562b724b8c02b156125be0158b2892db00ac592496b80562caa4b4c02b1661259e0158b1e92c300ac4f1490f8056243a4a9c02b13c1254601589e4928b00ac4f3493780562b8249ac02b1395223e015888e925f00ac54d492180562b62448c02b1121242e0158a7891b300ac52e48d7805629ba46ac02b135122de0158a72912f00ac53a487d8056293243dc02b12d5211e0158968904b00ac4b3482180562542403c02b12691e8e015896c8f2b00ac55a477f80562b8a3a2c02b15bd03e641280f8871313c41c446bb8956001c7c841058a5a04122b0c9290ce6325a215c42b129514ae20d8056872f153c0c985610d7608a21bad12300ad0dce3578cf905f2336a1a6c67306490bb62c083a685cb42fc14682ec818b00ac53b4057869a0dd4172852b05ca0dd452f837505ca0d3402b873f15d9015e1ba82e5069a0e5c0628897027a015c3228631153a2684875827d0f290b96172874506e60d323a2c745072e031417286f9064e264c34887a30efe04f402b8d5314fe293c296810b11c6268413e8471008e170a172c0c506a61d1419382e48eff1d141cb80c505e61e8c43d4745869a1cec062892f15090e5e1a683970e8a1cec4bb4745872e03141ba8953278a24da1a6c34d018a1d1482a8a808e8b0d34062837515d60d4c5404397872e3fe4062452b8e762bba1cbc11106ea3e7c4e64375818a14ac3a28375072e1cfc4ba4397818a4c7c1cb4745818a14ac1a68973263e2a02295c0c5072e1d1412880c5069a14ac3054745818a0e5c1ba873f074209442958ac0872f0d340628a8106ea0dce39f8a82869b00ac326834d100e0e5c3838373022a211c010874510fa04a407d833d14f6208499f83710efe2a12410c0a7104122361b780b306d121f60628f5706991d161a68745018a3d5c49b4847818a0dcc1a78384872f0e5c062834d1eae297a41bc471105f029c05788218166039c05d8304900f0e5c17788968f4f00ac46c439786e603141a6835107090d361a68a4f069a1e9c54e839715861ce4560902104d10e5e01580c5069a1d144a2837704ba04f4326870d06e218ac84f865715720e5c31081a5076e03ec94b8abc8f4f03141a9905b01891d16062834d12f24c7c527469d8c9a0e1e01592da86e70974062434d869a031419d838706e6254a1c3c0c51ff20cec52f931f01890dce1b9905a869b0d344d080bb158a27b4062825d134202ec0748ac5027a0e1c9ef8a2a870f442c4e6434d805603144d080bb04ba039c053813d0c9a1bec39c8533029a43ac07d862b0cae17dc19b8691098231f455990b1252a2cf20d0c0e30f4d062627b8c54818b00ac06281a1134206220d0c02b14da068412689da834300ac05d8af301d10626555913713b50316015818900560e1c1a68961018a4d349938aaa818b00ac34e89610342126c0628dc0869b00ac1c38961069a00ac3a28b1716260e1c4b08b0f14da09548b2909f26d22aaa3a2c02b16260e1c4b08a6d25ca029c8598739108d1a760158387069a25821c3c02b14da00ac56b816f12c10dd636b873b100e0dd41d08ac30c622a121bac8070dae1cec1ba83870e8a191417e90310176136c35e869d075209a234ecfed20ba1a4452b869c900f1b5c39d837512ee0e1c3a289450c6224da1bac16b21561cec4038ac306ea4d34446882f1509201e855932f15091d16015934d0e891e5628487238e12170a349c0b310f913ee0158188870f015c1c389710d363fb44a290b50676254a1c3c02b0a5a015c0858189126202dc9b3849b12a60c9c3624057834213ec3498057134202ec9e283a91355015e015870d0342015c19d8a5f27da201a02bc6d70e1a015c383838704a2297a02bc02b21d61d14380866900ad1a4e3ca8a9d0e0e0ddc52780c704a21c8c073905d014e1a4c55e47958a4204f419390b51ff62af4348852d0216238c23883b7014e3d143108ab889f704f40d085211fda1a4434d87a309f62ba4296810b11c611c41db80a7016e3d1457244fb89f61a763188a7e89f71c1c1bb813d095614b427d892086e70d4c49b41a18056068459983730a66042c35b814d0ab20fa637d8336834300ac58883e9166e0dcc25281a1029a029c4108abb1fda419c89b8a3309921a740398795239920860158b1106e620844b7873b13422cd405d825d01cd06860158b1106e620844b780fb1a0a2aec0d08ae7125e29f21f4c73906e700ac1f48b39106e2b9c410896f16220dcc55d873f0f2a2cd21f4cb3716720fa4599869b20e2))) (q (q (ReplayFast.packedGroup 6 0x8661b4801b007a086c9d8850a840b1bd435882ab1409018e00d836905460854102801500c6017c10f85e903ea2444282833b135e1b1c37884ea840b006c4d1836880371d644fe821b06d2040c1518107042a1c5c00d809d1222050c0348505221626bc36386f10a9901961cd89108057086c1b490b3010a036c28b8205107a0aac14b83b5066e0804151821913fa019c03282e906f600ac687421986d2081441e80850a2e0aac19b82a30402086c1da90b3052e036c030805f05d20dec0158de8840b021428b85110a6642cc2344153938223b417189c506be34fa064c80d01f201d40648859119a270a064c0c91066055443884ab01f201d405980b72546229c0a986e71182245442b885924c61d04442867b0945054e25592a3114e15c42ea83eb000e22147b988c107ba07f4451870d0bb61f043ba87d90c0619444f340c98192054c2ea8205081e1b12102c153019203e410c8557040908668c38fe303a5081600989e882a7032437786888193055405b81530dce1bbc47994090dc61bb405780b3040a498c2c0883f09f612b42a080c907fa32ec9529331127d081637786e7056d054e07c81530afa074a0a9d2fd0baa155c05780b7016603e42e887e902a6167c2d0818303a61c744148265043212341c882048433167c2d0840f0a8213ea102c53d127d074e1f4818282a7167c4be40f982a603e4336857b02ba05540a8820d1026074c22f8cb314862d841f58fdb05b6081442b80b3015e086448a872103f908663368cb308be15ec3c68fab075e1c848c48229095a13ea102c8590f9a22c47d592e10e42248a0e9c20d0f5e054c07c866d0af605740aa8151016e1d044258fab0e42156487788c310ae12d445440f981f2054c0ae815502a208640e98241016e08142d4424188be32cc2088205048211fa0e9c21901f2054c0ae815103a60d3422f836d09ae13c427d93d310d2267c4d78258869b267c2d44219843219cc10681d3143224fc0b18463075a0e2c26c83e1180908660a9822504320222112c019145d086610c803b0ce6054459f8a2f276213ec1f2805f0a02105c231838b0e5a0fea10cc03b0cbe19cc0a884d7167e28bc9d8808909f63cfc00c82250a0103e60a9815d02a2083440981db069a00ec07c84d7167e28bc9d8808909f6006427884110a02086432f8f3f044b1cac162421983061cbc0ff8f3f142103e61a68089069a01c4106881301f208640a9815d02aa054405382250ce6101c23f88d3114e22143f180e488ff00ec409878d107e0ebe1d786c703050ebe39082290c3a0fba112c34d0076089420b84e509be20fa112c34d0076083440980f90432076c0a9815d02a2118c1c585850f1a20fc1f786d3167e089440d434d82a6074c1d7834d06da246c20f900318410d361d7815303a6083440980f90432055427683d5064a117c339834d1436215c110872112310ebe0a981d3041a204c07c821903b605740aa815110b20ebc27684fb07aa0c9422f8673093e286c390871f27a6248c5ce90eb136211fc11243af83a60db449f8163200630121b6c15d02aa054422f867321fe0db41ea40f983b6054c0ae815502a2083407c88590f1a24ac0e9849d075e139c8d2841f08c60f542c286732816239224ec1d3041a0b6c42c84f109da13ec1ea832508be19cc0c193d310861c84434892310b626c21d7c15303a605740a8878d032a4dc41f2841d09d616141f740f99256054c0e9820d05b605740aa815101f219cc1a68255138503e60ca891b064a1d0404a8067016602dc1d683d50b0a1e3401284e707c603e4472434d82ba05540a8845f0ce60d341ea840306db250c39088e4869b117c33981550bee029c7ed8a1b26be0b3c38f84d7173a108c1d741d380ae2d141a68cb30649054e10688130e8622040a9818f05b61bf4362802d08be19cc4cf859903a6191c2b690950ed61dd47d987b90f7631dc3c990371116194c1139219093a3cda0e9c20d02a61b144cf85990166117c16d818f1026220484088ad03161dac0e983eb081e0ff4970836d23be493c44580050f250db641986ef0dce1b8c4358ca7011613ac07a869283a719cc659415382a622bc362415381120db445688131102191c2b6820d0e86074c1f580b725c2062c3ba87bb2432222c2f1865f02a621ac3908aa482a720cc0a9815f27a61b121b6cb45080e1b1216dc8130f0a249c92786ef053e0db40e882da919b233432a8858854f0fb4458421984320a9c4624a1ba6fa060a50cc34d0a55074e44081d30c8d0d36336834c942b194432787fa914b226c45283ed113122ae3a688ab07da2312509c5090a2e1832192c41b064a015a508c21710621c7c28c470987da015a27ac533027a1c2401184f4941f04f41bc89a121d6170c2588752941b090462982fb0e81281e85d8056940b087c96a821494070aac08c49fb841611aa4e4c10700760da2446c4b10a81008609e860d0a120ddc1778021111917ce255813d0e0e210c1ef85f302b6136c98c83ee82b71c1c894815b1392207a4fbc2f11d7927c61f0805683d71aa40f592c293db1adc65e859311c6118c97c49e9935e1a223d5c7ab00ad279e406885893cb3d0402b47d58ade1c443ea860293c74a5c4b949e1832a003400a80670a0123be29884ab0a1a001c47749df84da0e4a4eec2810569276e17b854483db) (ReplayFast.packedGroup 6 0x25e0a6813d097614cc1a384c10a1a12ec37d8533090a0b1485b87390d2205342308379012e09fc7f68631152913060a684bb0df614cc13f846106f2025c08a8179090a0d3c09e8519098202dc24f812d070a03845c744c1897614cc0a6813d068f0d1c23844a18a660d1c306448589761c3429986fb0e721214250834781f605342308379068d12860a6846106f2025c1a7813d04fe1884238860d014e05e408a842d0a32108c1c2812904a22a2454a8f2b0d863fb442f82c0890b1cbc230c14d027a118417989a1097614cc37d90eb094212146838722894312840a68461134212ec37d90eb241a04f427684c1093d13b60a684611342128425d86fb21d6483431580bb027a13042768af508f22bf2276c14d08c2268425d86fb0a6643ac09e84a1241a13045069292898307fc31082ab06b512ee25d827f029a11844d080bb075209fc4ff93c5136512ee13f814d08c2268405d83a909422752251c05725461062250c33b08c11276210906e88c3025c13f8a3300f618c44d9427f829a09fc04b889712c201ec1fdc24d0a5203a21a3cd05012d09fe89b8960829b053413f8182863727c4244427f86360fec44b816f22ca09fc3a2431b87f60c6c0a683471ff22c2a1a3c14d030609fc18d83fb029a4d2c230431b87f642ac98f831b093a2a5218dc3fb02220d1c19d809708c20c6c519449d87f60d1c1ac827f84fe025a0a5c52721e900860a58020858b0544162449b8e02060a13fc73904fd058e0b1890e88c30d641c241498292175a150c2a110f508be298822e82ff0bbc0bf436391d20d8a1b6c04706d902c63828460814b02c405244778d0e11da24bc6cb13ed08a60c9822887d70fac250449587d613ca1e6c3eb07990f4e1f583d2879f0fac1e7441f87d6175202bc41f00ad105e20b80568833106402b43c7878e015a248c49100ad11fe24a8056880b101402b4407880e015a1e1c3c300ad0f161e2805687f30fe402b43f787ee015a234c5cd00ad119e2e2805687930f2402b44658b92015a22fc5c700ad10062008056882b105402b444f8b96015a207c40f00ad103620680568827104c02b44038806015a208c41100ad102e2058056884313b402b43e587ca015a1f1c3e300ad0ffe2788056825701f409543fd91ba10821a3c3fb1ebe146c1fd414d87f60ffc39c84fb068e0ff405b861706b61bfc4818745029a311425384c10922265a1fec53307f90ffe29983fb09f60ffc1fec9110eee03ec1fe43ff82220ffa1fdc84707f60cec4118096850b19dc1d1411d823a0a12224c64d030510b626f9308883b10b44f5416982d2151220dc467037d0ffe957900114cd0ff639d83fd1a0a182a1fec0b70e761ce41a38ffd07f7256c49d8353106a0e121f6cd6f1a5e037467c43e185c6399c7468ed927a23bc21d7cef70ef6194432a8ef8871f1b44275438b852e0772064c41b00ae0324668436d88b63f221a6c4e311fd0c3620d870884ff060c17887f4849719041bc81210e2a28f41e0865f04fe1a3c152824a85d3112419b42e79b2232140708d3085b7327c8cb8dda854f069c10f40f1816e03c2121c16f10f508664168827064e2102102c0a706d1079635087731c71000e6e98e151c22370c0018d9883bb050c19041b38e4a14aa0d0c63500ad058e48e83271219054e3fb83be81933b1c1f68eca81731d0c37e81d70c8d026e04d844e812b131c0c14093883a015a045cf952176442203fc7070286117202cc49700ad014e00080f900ea014c02c807784ba273202cc0b7019207943a14053942a228432a889880571c1c5ce4001805619cc000808b005619f4029845b092e015c02c863d054e1fea02cc02b0cce022c029845b092e015c45288ab0ce6193402c807724ca0ffa03bc22d00ea176c03b81b280b3022c015845b092e015c4558667114a08b421d867300ea19f432681db02c601fa029c08b005619cc03a86670cfa193405c809507d6054c02987cf111223142ad85db123e2d34113830c80a7014c3fd85531142159c51b405380b2177c02940598c6e08b40b1405380a60164049889882a718f43a6881d07fe159c2fa409580ae3e5424d88ab114a11cc2ed891f012a18f41ff822d14aa1ef49d3409590c22d3c11c8552811700ac33980750cce19f4326821f124a022c04a815311421d0c0b182430a7a21520b1c5db00a606ca0a9c05301c6024c44a40958c9a18f440e889b045a159c2ca85db012a01340a982e707d60c3490c41538ace08b4326843b0e35025644d85670c7a08b425d871a81171d343e780e311b502260268f95221213fc0b184ed0216022c1df40598ace2062015c02b064a24fc0318047012a01640c980891f2a44248be84ed266227ca044c063102601d4326843b24ca1ebc232838f03ba16a203fc63d0e9a20740ee83fe80b300ac49f806301f20162031c6af03421eba015c6690cea00ac1f586af00ea1934232863f071e159c5a68a370f9216a43b681f7273618a2015c05700fa1aba00dc6fd1912241c64c8c9f1936177c32a87d4800f0da400d803d24c20da4031801b007a00ac10d828701120fc42098411040a001c339849f03062414363807e800f0da4143802b00c6006c044821907e2104c2088205007a020c030821f041e0a5c00381a7107e47740f48152840b3d0484c81830d8e0812120c453091d)) (q (ReplayFast.packedGroup 6 0xb2c01b819d0746018490e80870347267c0034087843e021c02d419da4ca001a0b6c1110e8600fc9169237246a0e8c4fe8dd9102649941528dd7019a24f46ed85db0fa9044601f82c9051a48b41d1403f807e372a087c813000d00fe8608def068a00fc0e6923f1b4d04364098b8313f9016e217867f012d00de18783190011004e009819d2585004e0098061145e001a009cd391b9203846464009806e01ec009805b04d20bc400481210d9601f41ff89a1217e0de49028a0b0a1e239a004c03700f62434004931f134d00de009824700b600dc134800904ba03a405d89a10012097407580a7006e13ec48683690222043201bc009006e00ee12b8385069e3e7c1d4810f205100de00984fb00760bc401b8c2b133500ee02d923d128100de36582f113362eec10e400980b6004c497893500f605b401d803712e6002443681a308260ffc4a5869118fa03ec12984fb10420da40538468806f131c0094009926a01ec00480a7006d002649a807b001200de075824d11b10026102816d124224d4009805b125e0bc401b803b00f61b2c19884fb0242236412693cf12ee13c400484eb07fe316c1dc867d199d00260048b5286633254003843f0416326a102c16d124224d4009805b125e0bc401b807b06920ffc12984fb10424b2423480fb0409094e49a807b00b624bc1fd88d8807705b4490851f126a01ec02d892f002600ec3b48027098e0bc419c89728077004c02d892f0d9621b41ff803b1782087662b89c9010500ee009886d07fe24d403d805b125e1b2c27d8121007625dc9e788d8807721b410e89f1007a00ec1a584ea843b21b44f89261010612242868c5682db24d403d801302da21b412988d91c5209344bb821d012e20341988cd084a702ec12943318c9a096c2db873d07d620e432c416d926a004c0b68253958a091e39f809682db02ec4f28816818f141c4c3405b872644dc49a40378026131c4b983b72212278c7018a628027004c1c980370026016c98f8a4a80b7004c02d803702da031c554886f128214cc39d86fb012e097482d834f04fe03ec5598691216e17dc30e860f0ab6195a0b6c01307260e1c02d8037128205b40098037048e09445254247806e04f4009805b0c422a7c4378385069e20bc47884710b8a141c551859520ba09bc35e84cf27122a820b6c0fb2126042c55140c78726004a02dce0b006f016c534803700b6257498f801280b7004c0b680970e76016c855935480b7004c01b816d012e1cec4af85a104a624cc123826f12ae13ec12880c700b60da2137c9f108fe40ea129c5070a2a1532123c037010224320b6c013006e091c0b686fb1266094c1c2846f0c564e2c4864247802604449bd416d80261a7401b895f270229aa098c26716b900de01b81310a62268405d813d0c4202dc133821d01f605b457f83d900b213044058b05076e4a5a0b6c13106b604f431080fb156645d48c186d9034a091a01bc037012d04c60098131134202ec1d489ce82630bcc0988037012e092c00989a1017600dc04b83a902421b4c287816d13a2425c94483d7099e13ac210824793b2275c82e89d282db1c143818513134202ec00983a905e60de436981eb02da13341d389a704a2039c05386f682db190c4d3833108fd00de009864d006d04c6009873b012e00de434825d0681004e448826f09361dfc299873b0df6025c01b80a7016e02cc0098921026220844d08869141e02ec315847912ed04c697288d8806f126c3bf8937006e208444f808506d204c407d816d13da25ca0b6c1110e76025c37d853318fa1a4485b88d92022091c0b6403789361dfc39d86fb0a6609bc448813d06f22684434835b024211c405d862b0ea64a5449080fb08f212bc4f18977076e114c241861d006d126e49b826f093a208409e8c11093603ec0aa90930b8a25ca24dc26f093a20844d083790d3a025c38686d30a2e029c478849b0a6e07ac107451784de127441089a1017604cc49a449d926e09bc34e8097113e167c24e862b0c8a1e844bb449d822205ac24e860d0a1223642379162893b04c428b9011069e282a137c937125e1b0c2e480972096171c3bf85330df61274361904b0b8e1dfc08a888f0a3a04b468290671fda16c42d786910d2a12d43538337124217dc13745c9926e453c39d877f0b8f41f42e3852d12e5171e83e849d893a25ca260c0b709811716296810b08e116a62108a568b4303ec849810b12b1167e07d9093021625ca1a0c2b906820de44d0920d0c56193441786570bee1666406820e8b2b417434d90a509a642a4370455b8c5612da2acc6791019155e40680068943087404b446981d6450c12d8977012e11a4250424b8da60de450585370495154e299854d89f61832294c4fb06d10d6e4d0813d0df60d6c31090eb241a0aac0ff451b8c420da4288c13d09f513ce133809689e30f5c83d89f089db1cec04b4393946601ec31889a686470ae436b86c31fda419c3488699072609b419182c289830f0c02c846a897702dc1e844a188fe27c420b448581f61a444ef446193e212321a3c09704ba0e14427809704ba0e141a88357069e0d1c429882e868f025c12e838506a2045409480fb027a18841ab834f11e211c4296853314d62984532909f20fa18ac3128a6884ff04f42998836829b27c424740978976025c0a6813d0941) (ReplayFast.packedGroup 6 0x1c34311401782da019400d81191c2200b404b8041178207fc1e2818307fe1b1c0ce81bb0e5606a4356801b0d8a002400b8199076906ee00d8dc30d8a38141b181a385f600220cec3e518ae015a0b6c02d041a384c04b8e110c9e38549c6801b1b861b14087c34f05f601764968008808301946cc856d0d8a16dc2d98041008e083470980b707a20f3c2c484b31c2e1c441308f288083006c0328d991b8604646898585008210ec5c9404187a20104822402d80360194407801b00ca19347088dc3008e083470985df005a043c874805d00c235046d791070621043e3268065041a384c0168e111782102c087816d220e06ec3e982d11bd905b60328d990cd238545a687c90eda4e5a087c0651b3238442b6801b1b8601740308d411b5e441c7b2402d8036370c2ef804700ca3664708856d0d8a325c01681d509f22e9c05c87750876385c3ec91410fda12fc2c48f39097a4d9c30683d10e1a08641da83e500ad019602f820900361b141b48297002e019400440cd9c22325c1868e0e8037006c0fd805e810f071c0ea8daf1462384200dc01b019a021c06ac7a7043d03360fb805e8037021c00d83f103ee021c00d83f103f600c670980971a26366401886c50cd238542ed80b91c2e080c21d80d50fda0da205cc5730e2248e40d8401b812e021c68986c50036374c8fc8e1303ee36643348e150bb619e470880b925b247dc1b48775087603543ec87ed0fde1c4470b40b99c22366404e910703aa019c91a8c9701a6402405c401b8492006a043c1f900bf006c6e9403f84aa235a00dc03f0036004c02f821700ee021c066800900261b146cc8e13064e15cc9cb87750fb2180c2ec8544819b094417b86c51b32384c1bf8e051bda0c4c6f19397253a1dac3b889b10fca1e7c19687111c2e31f437587d11fda26d2043c01b00be11540098007016602bc0538d991c2615cc04382f711aa033407280bb0186142c48740cd80261b147dd91fc810f004c00d800700ee017c10b8455016602bc0538009010e3504072920d00b63854518825f1b5d021e05d850b121e05bc46a405f8026001c05b801b014e17dc4cf805f012e097412a89b90a3e36646e186e5088a109c21482bf0315017e009800701f2267c059801b06aa184c02f83d509fe12ac210929d043204141f284c70216295c35584cd08ce0eb462b86d5135e1e4202fcd991c1e19b432f818b0af238445d18e14807f21b4822401b9bda0a3400d402f83ba0c04004401b8d8a001c93282a31426077400480179b860c046f140138026005c00d802f039636ba017c017010e00fc151802f00bd006e00b8087007e0a8c017801b00bf017c004828d07364d9a02fc02f007e005c043828d1279006e00b80870026072c00d810f1b65006e009801b002e021c01f82a31aee00bc6d087930bee083c152828d148636dc6d28dad0ade1c4425a83010d021a8c7d1916a807f005c0098dcb0396369a00bc03f002e21b400d84131ba500fe6458017807e033464b802f003619b43318455042e0cfc2c0886d010610542008467002e017c1e0926909d61cb436986cd006e06d414440e3a68a0022066c677003500be009801b005e033493289fd01c6322c1008c9b192e2f2c64e81118ca2043633b809681c700bc00980cd24ca04346d180e31a1504360e58dcb005e006c00980cd24ca27f429c8bcb1bb234341008dd70bb61bbc33b841f080a37441c381ee819b09cc043c087038e072c6c8408780264fdc6d1402f833a006c01780870dde07cc6e9801b033a00bc04386ef03e607146cc40879fde364a017c0131b4e006c37781f31b5d004e00d922b0036168c7b7801b1002004c33b803e8027006c009802f010e20045dc8677186d004e0098dcb00262ee400d85a31462497491781bf1002132c14286f28027006c2d18013010e48bc40040879462006a009c01b0026085c337803f84b6025a009c013003628c42d1922f05ce074464740138036168c9db802f0036495c51885a3032a004c0a1895520b20ecc2be857b05ce095c126890b03a224a2009c02f0036495c51882e7031e07440098c92805f48ac00dc03f005e006c1d180cd1b1e043419f8061032a085c10f8099004a12c490e8086821b068c00d83a3005e03346c7803f117a006c01780cd1b1e044401b40cd839a07146cd401380120be4009401b807e08140b6801b040200dc504810c803705b4102803f003603342d293f5240a00dc932922f13f9006e0b68205007e006c0039265117a00da05ccfe903e9006e0b68205005e00fc05c801b041e27f404e92351ede4d8c2a890092585006e93282a50036075c70c8e1d1bca094c6e2416d807e00bc102821d054a07240b682a3073e08840e68da51b661954129819d1b41094e18085df0fa9088670c8db11bca001c9328dc504420c042a187c2843b0a940e4816d10260a8c1cf8201043a073468a8dc51bca0244110830111d508766d28da10d0203bc18082790fca1e6412b8328840b0a3401f41c99b6e073470e416d8f260734323402f807e37540b688511b4607246c882a51bb606746dc820510263434151828d012235e46e4893d01de00bc8b587970ebe1d540568101087612cc47e84c4840b07246c8819d1b720a946ed85690e86375c2ef8711051a372449e86810faa0cb42da901682db2ee401f811102da)))) (q (q (q (ReplayFast.packedGroup 6 0x4f40c081590e521ff2083c131020e04240318437095a064c10d880f1019042607a813902ae203c09e81890302055c09c810901ea018c27484e709c613740c9804906fa144c2748536831304240ab813900c613a40ba89850a6d055e4068108827303d4098c1550926066401b410980c6047c09e810902aa124c9ee8180821303d40258063023e08540248131093e04240ba80068213042410a413181ea0854107804900c6047c00381750ce6042604187f881eb018c08f853b000902d65a1867701250016031811f134602d400280630096065c24984e709ba03d45a186730cee024c3d4821e81eb04f40c08159032e124c031811f0426041c0a981e706e6002205ac00500c6012c0cb8493023e127c10989a31eee3342002c80d00c6012c09e818109c6028c0ac851903ee03d40908bd70cf219f400282af014b1cfc4d7400580c6048407a8bd7032e124c3f6800510da0c94383886d07da002417c873f135e349c6af80dd19b1012e031811f024203d4271804b033202d40ba87f7045e2f5c052407f83ce0022025c06309d2139c27184dd027a04240c081550272055c03f804b0a8210cc1178189026218bc02c810b07a5062603184dd09d2042409e818102aa04e403f84e309ce055c0258541014a0edc08f80fb012e062422c82130f1e079c004837301ee43a4206825504ba06ec94b88b68313018c26e84e9021204f40c08155027201fc27184e702ae012c2a0822f014a17c410f81890b1a0fac20282ab054613bc0e9407f827a04240c0813902ae05542988063024213a427384e309ba01fc117912d13221c7c339818307d61ca438184f708be4bcc2d5407f827a04240c0813902ae0554298806309c612b40248215043e157c03f83fc8273042409e818102aa04e440641898a62018c27484e709c6137409e846b16ba012c117831d0a82157c0c98118827314c403184e909ce138c26e813d0cfa19d4098846b045e0c74025855f0a82064c407410980c605d405a8197006d03de75182f91d81018e81393c902163cbc0ac8155204e04f4083810900c619f433c81af0a7e01a40e380f705360a3c0c4805700fa04e20c4c3170311071e09e897b0212018c8138f2f02aa056408581af027a02742af886509c214da0d7c6790cea19f4083880f038e064c14b8009020644242c6813108da10cc1e9815300d2015c0c4c4db0a6d040e29581b3064a0bec17c8cc51d09018e79781090216055409e81890206203c10781c7052e0a8c339865f0cda018c24c800906ce0b8c0b8826905ea099c1ae91090365040e0c48107204e040c79781570b8604240ac8155027a027429f8067035e197c336861304ce17a4824858b076106be10f91c70abe3cec0e64189820e409c7978109021605540d7820f038e19cc336800900c604c49cf852b03660bec11941098206041c0858f2f02b20554813813d0212143c40681570b8606bc10a820f0e3e161c0c48faa8387329c37381c283a309a41a3882c8213203408441cd89c21cda084c0970206041c0858f2f02b20554813813d02ae170c08481cd03a2085404e9049063a0a0c03b8c1b076217b430b84f7019216740e541d180c6025c14b91c70402002403b88111d010736107821f013a0aac8e390b71e76072a084c103204e041c79781570b8605640aa813d093e0424107821f013a471c477855e82130fac24f813d08ba113422c861709ae137c25788ef0c5e024c0e581090429072e312818283931bbc37880c918b6024a0e3c1ed101d0626289850f0e06060c0e483eb0312071a0e4c50f0f622d74025858509ee0f4c1c484090071071e0c183ff0e4d06261fb83e303110716421800881ef027407b8563051e019c13a855e837f01dc06441bb8786105a0d8c88d0049062e02c880c82db199c51a40cd83f208240ff408784ba09544ca40658af244ea02fd1dd18ad010662d849f07fe27c42a0403987c6015a018c2f70e2d00b6330858708b2022c8f4401b8cd6000a00bc49f0005001626e84e7082d000e00d80651b86000c00280170ed63e3c0169107243e24ac70a83691fb24f246a0402d9bda000c0098249005a006c6e186c50dde060c08783850081005e0328d99002e1f0470740058006004c01680651b32005c70780390036370c64b80cd038e021c6d78d411bda168c3778db51fc6384c70b81b10ed63e3c11d92571c09000e0018dd3005a2032001c0651b32005c707801b03161dac7c7802d012e370c3628249042e0854018825500be1b5c05b8041021e38149c68e1500060014065925f27c636bc6f182f71f7901060328d99002e383c2bc803900821b1202fc03100ca00b46cc80171c1e15e401c86c503060106386832e80632a1c016c0651b32005c707801b1b86193401680131ba6085c0c5876b0f7200c4708865f1c2a089c2f085910c7100c6032801b005a010410b402d8cf2005c06680650c9a19d401886691c2a24ac70880651b32005c70780390036370c6d79107000a1dac84a401780ca006c00b802d0ab2085c2318214805b005c00d8065005a156410b402d802e00b4020c67100bd00b600b8cdd192e15fc00d80651b32370c362805f041a344c04880dd1a82021c51887191b5e1dac3b884511f1e1e7c70a802d05f64e3200bc05f00ca006c0b681190b0a005c2c9918d06d100b60f1832d0bb2) (ReplayFast.packedGroup 6 0x49941048009006e000c8f8808d13823f4a046c93d120e03840c78d35060234e2014c0b70136001c026858d00520e2404680090d76024204dc04d0b1a00a41c4808d00121aec04d809189f6131c09e83d30c420a8c155810902ee1b1c048409b809a16340148389016e082c263898106d20a8c1558fdc81231bd41fc84ea805302dc04680090122026c10581f7009a163427f89310b1a013427f82a305560a5c04e8c4502ca13ec0838391005a1b6c4708d1900520c04691409d8b1a013408583d30315026e05b8091009a163400384fb027a069431083d30556018c0bc87f908b201640e9409190da101c02680830d76102c62b858d032613fc048846d08620fba048c1930c220fba046c091011a1c1c026858d0d7602dc27f833d028624144cc91c70a32112c9e687f881231c1c0fb838b06790236383886d080e0234104820b03ee31141908297067902364368407009a020c35d840b081a067438386bb067a050c8e381a90e6a016a044c47d19a900ce0ed808c8053076c016802900660224046c31900120c0417d8ed6811303740ed85f7014e083c04e809b1bba0e446af4033805217dc0ed80a7041e00b401980c9017100ce42681db06320a4c1858008805317dc0ed80a70232083c048802d005200cc004931701ba1e243af80ad087602241f9868911f60e4488488df052e1f2a044c091005a00a401993170f121d7c05687870f3e076c2fb80a7041e0cb43008711012e19f477a40338bee076c053820f005a00cc04482fb0e22027a044c0330bee076c053820f012200b4044875b1f1e490c0468293019208fc3c1823681930e44344408d81ba0fcc11a823d0eae48144494089805202b436d860100c100ce2fb81db014e0464048802d0052177c01980890fbe22fc2b780c9011a02b2064c5f703b6029c10787610fb21e9c79c40b981ba0fca044c2fb0bee076c053820f005a022404fcef3013b03746b283911be5022604882fb0bbe00cc2fb81db014e0464016856f013a181c21d80890bee076c053820f005a3bbc6f5839101ba358a04ec2fb0bbe024401981db0bee029c10780dd013a358c77783911bd5027604880290fae1d7c056843b0bee076c05380890231026e3888301065a3e6498b408d8876022688482971eb1018633e8096808b3334004402d805a011433e8ce4808b2034016ccc9005a01846758ce5008a04446744045999200b4672866f00ee025a016cce519ce332404480450ce6025c10086531982204c6758c71005a037c0488ce318f215ac241816d093e10ec1de40458112339c0228cc904ae09346748655012e0a7c3338ceb011a11fc3a88ce9053e1c443878ced0bb616442b38655053e2d5414c8cd90c721f743cd87b3065248c41818f69132902366748cc90caa025c3338ceb0bb6164412b824d0ace16e40468b4308e618ec3ee87b30c060314674829f0e2233b43d992311f4a2fd43c0829924ca33640658cc0811b33a42ed843b0c0901166738089199233a432a80970cce33ac04680451982089c46a40459992195404b866719d6499463880df18f22354118822d19c2011465b408d99d2332414f825106fe323c670808d18e2083c06f8c79013a05e4022890901a632dc44f804f0b7502361288655012e199c6758567053e499405b8cc1011a1f243ee921916ce3cda046c7b31f4a3ce4193925e8113339c6648ca907ea02246748655012e199c67585db0b220a7c097812d006a134c05c86dd10750226664807700db19cc04b406b82164b5a030cc8f00c23394035809b16ae2e740aa88f308ee0ada035ccc919ca199404b8061102633a42c0819300d6167412d825d07ba26e430082e9128901ae05b8061999231c4030820f19ca16743328b4101be31e2030c06b00c231e2035ccc901be31c2030c65d1a6e3392022d23500c201143bc40618a7a001a01cc08900721364035800700c21fe4902806d020605e40468049142e031c243408d80d61fe4030808900da040c7b78a0900ce001c01c8195076a027c2e283bf056214cc374820680db01ac3fc80610112055c0358061041e161c3fc8007007206542f288f10d1a012404f83a680d70224409805b24ca01ac91b852b04660c9416a810f036501ae044881300b6499439781028073069c01c881300b60224932923700b60234036806b0192065403b809702622114275413185c20b74081408d832a1a4c13e908e8113065402686bb0b1a13fc0448813016e016c88483d10b4a042c3e586ab08420e9c02b8f4b00da0ed2044c58d0d7601340ca87f90072019c902808907120ed40d28495026100e6030820f0b0e1fe40338195011a013427f83bf02160f4c01c8f6e811b01843fc8007019214ac119808d069623c409c81579f8614ac1198325036606d40d14139820607745048179138248d416f88f8811b0c949028067032a0a8c14b87f7011a040c7b792350bd6169c16f88e7280e077400483011862084461641038632040c004409f8b4a06542a380670fee027c02d8159029e042c431813107a6264424a871f0e7e4572098c05b0a560ffc88482670c2e060a030c1310ff2018490e922b0402016a098d2050ec628c402d406382120024083819700c6047c0f387f68213041c031811f0a7e0bdc09e818102b2041c084806309ce138c0988f430abd04c603184e3020e)) (q (ReplayFast.packedGroup 6 0x18c0bb80df0822104c023809b03061cb415186a481bf1cac023809b00b2060c397872d052e037c26f845d0b31037e1ff8047012613ac083858108be49a200cc0230031026e15586c88047008c28d80f10a62011c06f84fb029e018c0988059012e185c30f8611040207ec0c1872f0eba026c5ec8bdd0ca62f3206fc531008e04e2011c531008e048c27d89031222008c82480de8247066c0788059024620340a0412382c2146c031853d027a066c0a9801101e214c40ab81fb0e5e048a0abc51b00c604f4298804703be44b428683770abd054e28d80f1092214c4023861703fe077c1a1850d011e1d7407a41399206244401190488263077c1bb83da8247066c02c821f0c3e18440c1875d05fa0de404d87f10b15037e0cd8019828203c40c5401180320044041898b043603c402c80470246065c0c981950332272c17783ff0012024c27384df092e07440e1828b01be0c040e041239316086c47a89cb0dce329a083c45f0dce1d92078c10701e2155a083c0f107d613ec09e862100c605e4395872f147103c633e804704ce03c448181df041e0f6c27d837700c5041632387430ca6222a081d255121d035e133809e819300a44fd40ad83d2002204fc09f08d502966ad86188147086c298822f02a5027e014821e813b002417a836102c5026e25781fd0dde117c65383a680d3122c82784df00d20f9c06983a70e0608ba04ac4fb00050246233809680d716142bf805a80cf161425583d50139014e877847080974024004404780d6011c1fb8403009612ac1e38a57098e013c0298291013e26bc16680670f6e1152033c0af08f5014e02580470806101c1fb83c70786013c085852d095601ac01488f31be2014c082879102460b5c369890080a723cc05784fb0a8212b4369815109f623cc05792f300a627bc349806f01a223da029c55f0f6e085a027c5930a221712025c06700d60fa402584fb009e0db405b806700d602b40238405080e100c01480951252014c70e8e211b3e13e43ba87bb169a388c333919f101a0b6a029c029008e100c2038405015a01ac0258067009e02dc1b684fb012a014c04b847f0cfa03640c787110122375a029c029008e100c2038405015a01ac0258067009e02dc1b684fb012a19340e9864d0a9e15242a3842b037a203403b900d00a5025627d85650a9e15242a3809b012e074c04a842b00ea326c6ce82690dbe25e43b7409b88fe199c06c809a812b153c2a485470c9a074c215826925ee25e44a2404f805201ac10f867d009d023e27d890480cf16241b680c9009f00a40358094809701ac0568047080a00a4025805908fe03242a4854f0aca0f24033804f0b9e19f42a2404f811e067c3b58fb3027a19f43338217043e151407080a301320c5c195836f0a02166c08b815d173a013c5f887b5175e31a2047cbd90cfa085c10f854501c2026418b826506dd019e025806b0052023c0148047080e1014056806b009603242c483c9014a15942a7854908fe0164057843901ae019c08182170a8a0ddc17b80af0c9a018c1b782b5056e1f840ae83150dae17043e480010eda1e6c0cf88050659040e014804700d6012c06485890792029405380bb0492039a052c54f027a023c057817d0a02055415a80a5056d038610b83130a89029616380a4819301ac014836d011f19f410f404b827a01ac023840507ee101c20180970192127c22d845708960584310804b02f205dc398872f01c2023c3278b75172203745af408f811e2dda070cb63172a03745bc40c9808e01ac1fb8403005203242a785890792074c07081030d8e1502081c0af012903862a784b10a1a170c1a6872f091d0326035802906da0256406821e80d7011c1fb80290b0a1164081847f00d604f404a83d525ae0384478836908e214cc0648a0503960e442474095827a11fc22c8585080612ac296810680d71614035836d0216040c2c2836d008e11fc22c90ef0e420252035c45909f601ac1b441118bc64d02083cff31f55040e22c8673093d038628a8507231a0db423840c98b0a09da056c047080a101c01480c90159037e1548ca3056638ca065c8f108e214cc0e540c98f6e00a40238403080e0fdc20280cb0052011c203840507ea0fdc201809704b6032404f40cb8cfa0fd404f8191019330745e681d516a502b63db87da813f0b4c979409d895646341a54047805202b40648b430196027429680df02860384023809f0a9e184c2c48217021618347c282b513ba13ec26e83130b86409a070c029043e40b42c2874e813b00a404e83cd0c26087a06fc0cb015a00a406f809f0a92184c2a240df819602b40148673043d032e33e80ac819302b4014867d071902e603184fa815b00a462d880d0719027e02384ba813b011c05b83ce813715546a18d4711063512048c5610e2203846a2408d88fe025a045c39b001101361bb80088067173c0044029805244242c6804d07a2108452b82990c2a1aec0c9808d027a1d2c2e292650d2602bc1f2854100661cb42ba89e107c100ce01491090b1a01341e88421011a1aec0c98a570e9604f42e2869307ca02bc2a0811f021613fc30682990c2a022c52191f100661cb48134033841249940bc811702e60b8c0b8800904d20aec17a803306ba3a2a046c0292212163402683d10842295c14c86bb032613ec2c98105253a) (ReplayFast.packedGroup 6 0x26bc15b4055857206ac16182bd0d860d3c0628e6306ba058a01ac001226e25144a8907d12a5008e03d8944803708bc04883a6800313b400d84fb0076000200dc0230002095c02a818f0c5a284c009813d0036080c1c240018002008c01a818f0c5a0c9c09e8ff9123900d60118001006a0c9c097403583ea00d2015c04d105d00060118055000223cc344802b006b13ec02784c7009a08aa015c0050046013c05780b301f201d4000805511e614b470086ab0d72075c44985db0d120544255820b04b200ac1f9823f1fb21e2c36d87bd021a18e42c887e68057015401184c7009e000434484fb006a23cc0bc8b3f052600ac43c403584fa42fc4d080b3022d00060028023098e013c07c80550c2a26bc3f98189006a13ec06b89a10e921c1405989db022e055c1458000806b001401184c7135e1b4c0c48615009e03e403a80550966284c4338881006a1efc3b88767020203bc42e8199058e070c0b440558216008a019c0471686108494540238066008c1238a0100f600ec91e898e8067091c0118033226e18c44da4033804600cc134807b048e48f406f894c8067025c011824726c226d49e18188804700cc01180b50dae02dc0838269022a453c31883231465008e00286d7006602d405b89f5000a0b3c05a8107004613ec0968369014e01547a280c9159e253c25a90e5099e1b72064c0b5025a3fb425a9273131102de4d7816080ab02dc27d8003011a02d44c180550a6a2b2a011c0b70dae041c1cb80330076008c02a8131046202344f8819f08c2144c0018179096e1cdc11784db00ad02de05a80c921ba4142011c0b500462b3c3188a928047001421282cf016a129401180b7022a1b0c1a893911b05015605a8b471596129472a914f20ce132402a8a32816b02d40118119007604be4db829d04c502d608c810709f60da405381891ff21b7c05a41198066046409790b5031104be27d8815025e1a4448b807b044104be0028d712032062208cc1190076008c9e289b0823342d4011410781f60464097888700f6041c84984fb102a245a097c00501f6056c27d812f1ffa01f44bf81290006134404689830aaa425a0adc107023303ec08c812d1a0a02da096cd051ffa253a08cc0fb2126046427d88151a0a252208cc063069e415c011403380e2221c019410786f2018a019c03300e2035c06fca33016d035e43689a1167e498406382311ec502de01d8268806701c427d8369014e00cc91e80b581d6095c48e403389f60da40538071102a04b4269905d01d6095c48b402b82c200ac13489a1217e08dc13e811711e100ae1a881f08047001436b81f500660714026817f0312008c03f8063135e00ac34980b724ca057405981871afa072c0a4816701a202d4083402b8312058c02689af00c60714056803301be07d406b816d096e136c27281a7005635f415b80610b12041c4368416820f00b403e805681af075c0a9802a819301f4863914f137a04ba05cc0af0a8212c434940b7809a136c26b84ed02b5028e0028a8c8013108c004409f800a148428f8966812f0c9c0c440698536077202fc965113e2692015c107054d00460b787a2800b06c401584f3002202dc04b80c90232311429884a101ae079c40480050a1a1d72015c01100ee02dc3d380690006084c668809f0c22187c60d802b089202e428d886d0e5600f41ff805f014506c6008809480d31e9c00881b1016e027c308861f043608f406b8068847b035c06c41b18f4e1cbc05b8007017302dc05c851a81a706c4069416180f600b206bc13d02c2023c31040cd89f6023e0bc8062805714bc008861700560334622847108da14340648119011e1d74031402b8022185c05b809e802302dc00840098056002204bc0d7012d029617b80a4813b0bdc04e40cb8c9a032a020c64d008108ee3268c5a82d30bdc0b44237812e0bdc12540b5816a025a0e4c64d039108d6326849e84670bdc3268346802f193400b423184de025a117c465012d006e00d809683bb0774004422d85ee41220f5c2f703d508ae2f98008844f193450241d38c9a074a000c001012d056e0ad80088443158404b421d8742002210cc2f705e905260a4800884230bdc11541b985ee06e2105c2f70abd081e17b86a8840b19342ae420385ee11ba0bfc17f00110086010800883ff2554004411d823a00220fec0090c9a0dc20fcc609001107de18f800883eb0bbc00441f393de00220f7c64d070507b6135800883d312e400441e78666025a0f1c32b0011077e2cd800883b7193461b41d7947a025a0eac2f7054107463268868839b189c00441cb8bfa00220e3c9110011070e29b809683830bdc1af41bb8c9a4b320dac2f7258506ce17b920c835f19347d541a985ee1ffa0d2c64d27c5068e8538008833f436404b419da6ce00220cdc9bf0011065e326915c832b4cfc00441938c9a4b2a0c8c64d0a95063e94e8008831742cc0044189867600220c1c77700110606385800882e72674004417191ba00220b6d0310011059617b87f082c71c1c00441578cf2025a0a9c669012d050e33380968283198c04b41398cbe025a098c645012d048e17b81f4820f184c04b40f18286002206fc2830011026e189800880b309ec00440238502002200cc2f706f5004602380190022240c1058006802303c402c80110046006428d84fb029e))) (q (q (ReplayFast.packedGroup 6 0x42441b404f809e01b406a8133070a0d641ab806081ab07f409980a3809a07b4035406d82fe0d5c051404b8df614cc39c8121027a06444d08379032606cc1098a0c804f03c40b9804b011e03440138194809f013c39c813103123fe4036803b0219000606a8000814b04140004067814a0002002c00500cd014e00280528197032c0004213800a0a52043c0870001082e8b38000808300040028040840b001411d8000839300140e48000840700040028234807f0004002803e83ff1fac00041fd8466000200bc001000a005a0f8c005094506fe0df800083df0004002822683a7074c00041e780020014102407780ee00020edc0050749075e002883083a307f400041cd879600020e5c001000a07ba050c0a10001070e8108000837745b400041b1958a00020d7cd5b0001069e6ba8000834b001440f419f83b600020cdc7a70001065e00289c70001064e002875283230744000418f800a072a0c3c001000a06ea0c0c001000a06ba0bfd05b000105c600281a5000105a600293d282cf44f40004161a5ca00020adc001000a065a0abc001000a064a0a9c005032200020a8c3af0001050e84f800082830e54000413b8c66000209cc5b5000104d612d8000826709740004131800a2b1a097c5ff000104b62fd8000823b180400041198bf2000208bc0051f6e0002086c00513e9042e00289b8820f00144a34101800a11d207fc00512c503be00289aa81cb00144d440df800a22d206cc0051165035e32b80008193112400040c1800a259a05ec005122502de32c8000816b093c000409f84aa000204bc65b000102460028a50811b00144d64089800a235a036c00512fd013e002804f01122b1c03684fb011a251a044c001000a022482d8a8d06a6066a044c001011213ec82d834f011a01841a98180811b3fe47fe80fb030502260028001046a074424189a0809f000c02784fb00da000412e844909f60de403182f304fd01b6002800104ba2b1c43f905b069e01ae031827e80c3001449c404f800a013c39c897f007627d202cc005007626b2027c003006b05ac27d4033800a135c26e84fb027a1d4a00dc00114ae131c35b84488003000400d84fb00d61a4401a80590c5a145402780a70a421be438985f70d561ae4001804700664a2c04684d900fa018407284550176090202cc001003613ec0c74001800a006c27d806b0d22000402c8963104a2124001808d012e006c0008059104a13ec035869118fa03ec1b480a70266243a02cc0350002016409b84a702de1be49a880bd116e01ac34880350a421c4c53185250ae2177421e841c80b3001401a806b0d22000402c834f0d6640449389153026a264c06180c100da235c035869114c60eac63e801b09f600044248003065202343ce88b9095101b602c834f22a6030c00088b680b3058c036800103fe22dc8b2805912e101b6002801b09f601ac348800118fa03ec50981ff00b201b44d49137137101b60358691003613ec63e80fb142607fc14888490006023406c80971a7500d600d84fb00d61a44000806d006a000c27688cf11a21e8c4b58c7d14c603f442480fb01fe0eec046836912da02dc05386b322860b643d084fd21ca49e40ce834f00e604d42ed8597099e05c4341908680db001400084ed12cd00d62638035003613ec001800100da066c008c011121502062109276806b01ac26386b70121006e123806b0d2200042768081003613b42598035013e01ac3488a6301120eec42483ab18fa03fc07e851d094a000405a86f90e2610f421f85030276268405d80e5026601cc4a8882b0e8e417437087c70d8216f205ac01b09da12cc01a81cd013f01ac348800104d241c43ca409180d61a4400089691fda26ea044c00500d61a4400080b4804f0474349401b80d61a44000801b01120004035804f02161adc053809f015e02cc013803301ae03ac1248005014e000404f80d7095604f441883df01220324112886d01060c14210872d18ad035e002800100fa01ec21089b9131a110c93b4033800a00ca064c1630e560dca013c00500524a2c210807d10da2d0c01340b5935641c44dc401b80d61a44000801b009e02264b7907112a5006e002806b00020224038807d00f602344f8819f016a450425e86ab00ae20b400d40b58002106421089528113029c07580010112031412689508113039405d806b0d2228cc83889a104d102064b49071128901b635b806b80d621b4036806b00fa1da40138887056901b6035808100fa0184023806d11c602241dc8334811313b4000896b116e254c1268088812302ec07280a7130a03344784081800a00040358247135602044dc406b816a04f412384ed0122268460880c900d604c43948153028204e406b820f0366087206bc0050f4a4e8c0ae881f10c6137c02b406b800a13b412380b5012203244d080bb06f2018c17990eb0a261c0c38288f10462006c05393a301ce14ac124806b21dd03261bc806313421b4c046806d00c2050c0cd8f63266243ac0f588f1042e045c17240918122091c0008795019241c413440c989da00044dd869b0b5225c205ac4fb00060234086806d00c2050c05a40b780021e8c253896c816b13ec00980d9012e35146a482eb016a350a048c247012102d66a387111105025e00089c48123470c00284ed01223d6401a40918572) (ReplayFast.packedGroup 6 0x5b4004816301e2179c1ef800b89f600d400083690006029c1068203004e05340524009800217dc2d68077012d0006000810101e20004004860d0a5a029c0058027005600d408e814b088a12d46c04009806a07d40b180a70002002c28f804302be008400f816112160474004401f806a029c3d181970013082c5e184230ba500060058001003e242c04f802301d5000600080090016058c002801f1216027c01f82050336083c03f8045021a16b422f844f0dce02dc0f4862b1f12026c3124045813e07d4038833f01d2059c05d81490f4500fe485809f033600de01a8edb1d99007e01a80050d8e01dc0a1862b02da13ea000c00900520002004c0350016029c00483b7088a04740154009806a05540ae80a70016147c0029275003e009c004802b814e07d44858161013e00ac3d14009806a0554053811d0416051c0044027806a0014363896b116e058404f882501be050a00fc03502ba05540029275014e1b1c07886910dce1ba400f884902fa25aa00fc4fb009a063c0b6841702d2084c1a6400b83f200160058027000a227c00f80c90a66062c0c181a3014e03ec01f869102c231f450388b6803f032401a85f7004e0654005889f0a3e00140c580a7102608342238013084601144198bb3031a2f1c2bb876e800b0014013800b113e00fa002c04f004e002c44f801f000a27c409b816b24aa4d441a780bb00a2074c01b81230bde4d0201bc01f006e02c414d855306d204fc05981b880a3013c0058027113e001492a834f0df6007c0b5861d0c1e08b401b8199096e19241b581c0809f002c0b581950021009e005816b0366062400581a10f29002e01a800500a621ec02788c71196232409e85330a3e009c37d8795018a045489b809f00d6013406a81790e5e10b428c8423001642dc2fb809701ae1104223856b0276029c05580a908e203ec0799041024e16fc0399168801700d4002805310f604f402786fb0a662324062809f00d61cbc06a8179085a146421a84230e5a05dc02680270f2a045428f88cb118e1a440448471014e4fbc07380eb088e27c40828051017e01e4096812f09d60204207896f18fa03f4261800b0b1e16ac3e2827100a9014e02981950f4601b43489071121d01b640385330df642dc2fb8139121d014e064813d000a14cc0368053011211c405980af011a05240f985c2811b14cc036813d000a014c0448471015e02cc25686fb011a14042e184b11a0e064c21a86b5096d0236299806d027a00140138053011211c405780b3095a183439086fb069e1cbc0bc842d0eba146436784230c96130c1f3838f091a12542078399082226bc0d5858f006a029c3488151005a092410482ad035209b407682bd10e621dc43e80e70a3e1b7405f86bf088e00d4096812f15a1022604480630e5e1c84299813d01b605e4216875d140502260aa84f4810f04f402681c500c6267c2384053800a074c30e85f70a6601b401386fb00a6021a013c04b004d021e0e1826880a700d428f813d1a0a453c8338a3301f627c42d6807108e2014c04980a726a6218a036c2f310ea1b0c68286dd01f61a44114405f8e660692002c203000600d402f81ff00da04f41018089032a21f448580c5229e14cc37d8fed20ce341451986910b5a03ec038833708e214ac00282c480db00d402f801703fe201c44f80c480bf080c036805f000501b60ca896d011225d44d2806d069e1b0c08a8fed05821214094406d811a14cc45d808700d9023645d804d010e01aa044c0c9002e062402584fa810b0814084407b8a4600d2032c00300c308143d5820280b304d4436813080af015c0238092809f06544b4403f840a000a01ac04f00b200d406080d900c20de401f806a80c3013c072804f03a101660278089009e03fc01a80c102de058407880a70e72076c042404f809e00d603d803500ca016408380610d0a02f202cc07b00ca00ec134807b0c620162032c08d031100d601a8064811b019427d807b064e00ec1c083530119019603d80ef012203ec1b4819d064e04cc3a180030412011c102888100ca22b2048c07b019a3ff40488189278a0182048c07b1a0a0334083931f012103be07781018336001a077c52d0202142403d815f0266000c02382050336004c6e88743098a13541938d9124ca0a640ee40cd819a141c2828003040608144f8870d01920ffc943811f023603bc1b480630e5e05ec24740ef8d26066c0f340cd80f604cc09e860d00c60134193819b0e8501ee08580cd00f644dc072407b826a06c403d80bb01d626840538528819b03bc26381010a4203ec0668ff681bf18ac0b640cd81de1a4407d80df019a0ffc4a58d0501c9033607d807d040a41049648003022a03fc06689a101c9037e263810101f64a5c34f869701be16b4095913b021604d40d8807b226e025c05b81d90226046412281b681df03bc0e1810a83a344dc08541b3848603120d0d1650189053608e80d70c56149c0738447100602ec211814c827302d409c8096832b1c3406441918432060689b887c82830504099838502860d3c31581d0829f053c0ac818081170a3c045417d823a052a040c205008e0202086c205021905ce2c181168263066c668410d8406011c4f881a0821327c410140d5827a14cc06d801f0c1a029c02180d501cd0416397846081ab02ec0be406d827a)) (q (ReplayFast.packedGroup 6 0x1bbc754400f800e05546c386d718361ebc01492651d8e3a040878ec100be016c373800d80123b42003c21f0052003a002c00d027a01dc00380050bee004403180cb0c56035a002c0050023003400389f101921cbc36383ff0022123c216828702ee4a1a008c13d000605e40bd81e109010016006800713e2018c00f8007001a018c478813d000a27c40c2861b09ba047c02b801103be066c19f4011801a04f40c28121000e000c0238077002200540cd8ec51a3e007475f400180760002013c1fd000100961c2800080473fe4000402182fe0002004c0090f59007621f8034803702ac01a4019801227e200ac3530001004e0048a5a8023002400081fd14b5003600384fb0446000c00280c9021a001c27d8369007a1b1c1ff883e800f001400180a7019204340388018800b066c00080070266001406486ef1a35001605781e7000a000c20989f10026003408f80d1060a01bc00a9257003a004400d401d93e2000c209800501a2047c03781e70b02067c257850d0481006e0f38005060a085c1ce82ac802702cc00281e7000627c42078007002602ec00a813d004a12b418280b90a1612c40a2918702ba3d24345817105da038200ac04302aa142a009c0010266039a003c0050006103c4f880a70336001c06880cf002a086c009821e802b029c10d857b03de004e06486e3003e01240694007800200d40cd80070006101409989f11ab210fc0088d5c800f000c20980dd000d00460888170800f0324377802c800b00140cd8006800b066c00480a7000a1b7c00c40058002002409980a701ce030c4db84fb0025000e04a8001002a00444f88133000605d40cd8c1b003a000400a800302f204cc0cd8c1b000a02cc068801b0a2610d401081e303bd00860008015000605e4099819b1d821ebc0da92c680371bec5ce4015800a02cc09e80110636141c00a860d0a261434230800513e200840c9803300362e640f840218022041200ac015000b025400889f1000a11841ba801f011e0a1a002c095002227c4010831b000a031a010c005003f04f41a5836908e205d4299801d81920ffc9434019800204cc075401582aa000a008c001026621b403e8130801f00dc690400b800204cc74087af005e3a8a004c03500021c340a0400183360002002c72f00c5000603b80050e7200040058011000a000400580090d961be400a800f006a0474000800500ce0ffa00ac2f10009003e01a811d0a3e1c4c0508af08017002c1bc80088017001439c8077002a002c2d6809680170054005800f00ea03e4003400f803200540058001001e027200cc0150016000442a800f0205005601a800b000204740cb816f1215003e00280090d9606bc1ff800f182e3b140ad804508360792007c00b001200d400082ff0a3e00441b28004801700240909027017601dc03180050d96000407380a700620d2c0148061008a00da004c001000a002400f86c700161ce400c803f02a6061c2bd85851c7a00ac0108215040e0054007801d2566008c03180770106248c08680f680470084003c4fb000d0086002800100161ce40f38077105e070427d8dce8033087c10b8099040d002e00f80050d8e0024000801900ee002c0f380270042087c10b8ecd183e02640598040804300040028009004208540f7822d0af6161400a800f010604340df402183ce000400c8077014e02bc05980210a1602ec0734021933e17dc01c801f8002001400f80190d8e01dc0108e5d17c60814042820300c21ce439783ff0efa05dc0f385410166001a010c009000200140b281bd042e1ce40ad401f80120004002801f02ca06f410b8547007d007e03b80050d8e002400087cf1cb2070417d80631c9e07ac1038e5d204e186c0078047010a472c0e48210801300d400080050012008c0108739009a072c08e890b003e2512026c0090046001436380210e72011403b8e60808b161c0ab4021800a002401186c70042001c000801902ee01dc72e8be300c100fe363803e8047008400380050d8e008c2fb82010b0e00e401fc73902ad00e6000801902f201dc06b80390302235201cc239048a353a011c035000a008c0158021000e00a4000820f0e72009c03a803f007209a44a2835d1ffe1be40e6890f0d2204f403b8c1f1b123b140ac875c807f06440004039816a035c04b8245039e06ea010c00500421ce401380771026000493280751d060c04752828d1d5900ae45b8953035a25c2013c035023a072c48581ad1289008e2638004804301dc4099265001200a40028739098e00d40008e5b1c9e39843e78309060e047421e807b12d5007e05a835d1cb10026002925d245a043401c400183120004011808709f600040118009001600840b88005003e058c0e3899f03ba000c147820507fe3f72011c009001600040108171000a1b1c00f850502b2057c00381fb01163f7426e80648043000400480050d8e178c0b680210a0a0564002801700060214030889d26810086000800901e2001436385e302da1e34010820d02aa01dc5dc402189f6071a00fc16302e602b4034400b8e720012004c0050e720004002800902e605c4a04801f133e071402e872f005601dc005401f8002001436385f706d201dc27d80df01ad002600080050d8e178c0b680e3003e01dc004401f921626ec8b287a28013000400286c70bc6) (q (ReplayFast.packedGroup 3 0x540e189088003000427d8021069e07040fb800280030014000802704d1001600180770145000e001800500ee081403e809501d202ec8a789a10025000e00282050006069c03e8059003100160cd8007000a005a003c007000a01dc1018c1b01921b5c0078d21003600243958011042a002c01485871d8e053c6c382990019004606483ff0dae17a4100817102e6045c71d8ecb1fba16147a6852b0eea22f43dd81251cb9002603b80050406032436b86c702ae061c02285851da208547638009012a03d46c3400f98361ebc4cf82c51d021cac0878ec0800f001403b82031836032400380af001e075c5ce872900b6) (ReplayFast.packedGroup 0 0x30002001c02587390009001e0c48000800b01dc011802503aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30483 : (runProg 6 (evenMask 217) (s30483,get4 s30483 0) p30483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h40 h48 h64 h76 h78 h84 h87 h90 h112 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u48 (R u43 (R u12 Z2249 12) 43) 48)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u176 := (R (R u48 (R (R (R (R Z2460 u16 16) u40 40) u44 44) u47 47) 48) u64 64)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s30483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4212,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1128,(R Z5415 u84 84),Z1128,Z1128⟩,⟨Z1873,Z6418,Z1873,Z1873⟩,⟨Z2748,(R Z7368 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z161 12),Z4484,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u90 Z1286 90),(R Z5555 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2029,Z6755,Z2029,Z2029⟩,⟨(R u49 Z2902 49),(R Z7572 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4715,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1471,Z5736,Z1471,Z1471⟩,⟨(R u45 Z2311 45),(R Z6871 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3141 109),Z7773,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z774 u111 111),Z5295,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),Z6114,(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2552 113),(R Z7184 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4266 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1149,(R Z5452 u22 22),Z1149,Z1149⟩,⟨Z1889,Z6482,Z1889,Z1889⟩,⟨Z2780,(R Z7393 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z237 65),Z4528,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1346 90),Z5656,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6779,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R Z2968 u26 26),Z7635,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R Z5210 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1517,Z5770,Z1517,Z1517⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z6976 u40 40),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨(R u128 Z3195 128),(R Z7834 u40 40),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z5324 u22 22) u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1669 128),Z6190,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2604 113),(R Z7307 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4306 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,(R Z5496 u22 22),Z1165,Z1165⟩,⟨(R (R Z1964 u40 40) u166 166),(R Z6558 u28 28),(R (R Z1964 u40 40) u166 166),(R (R Z1964 u40 40) u166 166)⟩,⟨(R u127 Z2818 127),(R Z7444 u28 28),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u8 Z305 8),Z4573,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1383 u28 28) u155 155),Z5677,(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,⟨Z2201,(R Z6808 u28 28),Z2201,Z2201⟩,⟨(R u43 Z3007 43),(R Z7661 u40 40),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5247,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1556 90),Z5824,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2500 49),(R (R Z7062 u16 16) u40 40),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R Z986 u84 84),(R Z5356 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,(R (R Z6270 u16 16) u40 40),Z1756,Z1756⟩,⟨Z2653,(R Z7324 u16 16),Z2653,Z2653⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4400 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,(R Z5534 u87 87),Z1242,Z1242⟩,⟨Z1986,Z6646,Z1986,Z1986⟩,⟨Z2869,Z7508,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z359 8),Z4616,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1404,Z5714,Z1404,Z1404⟩,⟨(R u107 Z2233 107),(R Z6840 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R (R Z3078 u28 28) u44 44) u64 64) u188 188),(R Z7733 u28 28),(R (R (R (R Z3078 u28 28) u44 44) u64 64) u188 188),(R (R (R (R Z3078 u28 28) u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u78 Z718 78),Z5268,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1586,Z6014,Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z7128 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3380⟩,⟨⟨(R Z1065 u22 22),(R Z5376 u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1815 107),Z6350,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),(R Z7345 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4228,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,(R (R Z5423 u22 22) u87 87),Z1133,Z1133⟩,⟨Z1877,Z6434,Z1877,Z1877⟩,⟨(R Z2760 u22 22),(R Z7373 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4500,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1306,(R Z5562 u87 87),Z1306,Z1306⟩,⟨(R Z2044 u111 111),(R Z6766 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2928 113),(R Z7588 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z5194 u84 84) u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1475,Z5747,Z1475,Z1475⟩,⟨(R u109 Z2316 109),(R Z6895 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3150 109),(R Z7782 u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),Z5301,(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨Z1652,Z6134,Z1652,Z1652⟩,⟨(R u113 Z2556 113),Z7234,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4272 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1153,(R Z5461 u22 22),Z1153,Z1153⟩,⟨(R u45 Z1899 45),Z6506,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2786,Z7400,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z251 8),Z4541,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1351 90),Z5661,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6783 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u90 Z2979 90),(R (R Z7646 u28 28) u40 40),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R Z5216 u22 22),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5776,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2360 109),(R Z7003 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z932 u84 84),(R (R Z5330 u84 84) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1678,(R Z6210 u40 40),Z1678,Z1678⟩,⟨(R u113 Z2617 113),(R Z7311 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4328 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z5506 u22 22),Z1201,Z1201⟩,⟨(R (R Z1969 u40 40) u166 166),(R Z6578 u40 40),(R (R Z1969 u40 40) u166 166),(R (R Z1969 u40 40) u166 166)⟩,⟨(R u127 Z2830 127),Z7457,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z315,Z4578,Z315,Z315⟩,⟨Z1388,Z5689,Z1388,Z1388⟩,⟨Z2205,(R Z6819 u28 28),Z2205,Z2205⟩,⟨(R u107 Z3033 107),Z7669,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z660 109),Z5252,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5958,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u113 Z2507 113),(R Z7066 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩,⟨⟨Z993,(R Z5361 u84 84),Z993,Z993⟩,⟨Z1773,Z6294,Z1773,Z1773⟩,⟨Z2666,(R Z7332 u16 16),Z2666,Z2666⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4414 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z5539 u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1991,Z6678,Z1991,Z1991⟩,⟨(R u128 Z2875 128),(R Z7526 u28 28),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136),Z4636,(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136)⟩,⟨Z1410,Z5719,Z1410,Z1410⟩,⟨(R u107 Z2240 107),(R Z6844 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 Z3090 128),(R Z7737 u28 28),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u78 Z723 78),Z5273,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1601,Z6054,Z1601,Z1601⟩,⟨(R u49 Z2524 49),Z7140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3418⟩,⟨⟨Z1077,(R Z5383 u84 84),Z1077,Z1077⟩,⟨(R u107 Z1828 107),Z6366,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),(R (R Z7354 u16 16) u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4243,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R (R Z5428 u22 22) u87 87),Z1139,Z1139⟩,⟨Z1881,(R Z6453 u28 28),Z1881,Z1881⟩,⟨Z2770,(R (R Z7383 u16 16) u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z4514,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1337 90),(R Z5570 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2076,(R Z6770 u16 16),Z2076,Z2076⟩,⟨Z2946,Z7597,Z2946,Z2946⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5199 u84 84),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1497,Z5754,Z1497,Z1497⟩,⟨(R u109 Z2324 109),(R Z6924 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z7787,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5313 u22 22) u84 84) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,Z6150,Z1659,Z1659⟩,⟨(R u49 Z2576 49),(R Z7295 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4280 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1157,(R Z5469 u22 22),Z1157,Z1157⟩,⟨(R u109 Z1924 109),Z6522,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2793,Z7406,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z282 78),Z4556,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1356 90),Z5666,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2987 90),Z7652,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z618,(R Z5223 u87 87),Z618,Z618⟩,⟨(R u90 Z1546 90),Z5786,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7053 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u127 Z3250 127)⟩,⟨⟨Z958,(R (R Z5334 u84 84) u87 87),Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6226,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2639,(R Z7315 u16 16),Z2639,Z2639⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4376 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1209 8),(R Z5524 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1975,Z6594,Z1975,Z1975⟩,⟨Z2844,Z7492,Z2844,Z2844⟩⟩,⟨⟨Z344,Z4583,Z344,Z344⟩,⟨Z1394,Z5702,Z1394,Z1394⟩,⟨(R u43 Z2223 43),(R Z6823 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7676 u40 40),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u78 Z699 78),Z5258,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1573,Z5978,Z1573,Z1573⟩,⟨(R u113 Z2511 113),Z7098,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩,⟨⟨Z1001,(R Z5366 u84 84),Z1001,Z1001⟩,⟨Z1780,(R Z6310 u28 28),Z1780,Z1780⟩,⟨(R Z2676 u84 84),(R Z7336 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3811⟩⟩,⟨⟨⟨Z141,Z4472,Z141,Z141⟩,⟨Z1267,(R Z5544 u87 87),Z1267,Z1267⟩,⟨Z1995,(R Z6721 u28 28),Z1995,Z1995⟩,⟨Z2879,Z7534,Z2879,Z2879⟩⟩,⟨⟨(R u1 Z420 1),Z4660,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1443 90),Z5725,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2276 107),(R Z6850 u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u128 Z3097 128),(R (R Z7742 u28 28) u40 40),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R (R Z748 u16 16) u47 47) u143 143),Z5279,(R (R (R Z748 u16 16) u47 47) u143 143),(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨(R u127 Z1608 127),Z6074,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2528 49),(R Z7159 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩,⟨⟨(R Z1091 u87 87),(R Z5393 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R (R Z1859 u40 40) u44 44) u164 164),Z6382,(R (R (R Z1859 u40 40) u44 44) u164 164),(R (R (R Z1859 u40 40) u44 44) u164 164)⟩,⟨(R u113 Z2725 113),(R (R Z7358 u16 16) u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4254 u22 22) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1144,(R Z5446 u22 22),Z1144,Z1144⟩,⟨Z1885,Z6466,Z1885,Z1885⟩,⟨Z2776,(R Z7388 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z4520,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1342 90),(R Z5584 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2096 u112 112),(R Z6774 u16 16),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2957,Z7608,Z2957,Z2957⟩⟩,⟨⟨(R u43 Z531 43),(R Z5204 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1513,Z5762,Z1513,Z1513⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6965 u40 40),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R (R Z3182 u64 64) u190 190),(R Z7803 u40 40),(R (R Z3182 u64 64) u190 190),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5318 u22 22) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1664 128),Z6174,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2588 49),(R (R Z7301 u16 16) u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4298 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R Z5479 u22 22),Z1161,Z1161⟩,⟨Z1939,(R Z6542 u28 28),Z1939,Z1939⟩,⟨(R Z2809 u63 63),Z7426,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z296 u72 72),Z4561,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,Z5672,Z1360,Z1360⟩,⟨(R (R Z2177 u44 44) u170 170),Z6797,(R (R Z2177 u44 44) u170 170),(R (R Z2177 u44 44) u170 170)⟩,⟨(R u90 Z2992 90),Z7656,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u45 Z637 45),(R Z5227 u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5800,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u49 Z2492 49),(R Z7057 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z982,(R Z5352 u84 84),Z982,Z982⟩,⟨Z1742,(R Z6246 u16 16),Z1742,Z1742⟩,⟨Z2648,(R Z7320 u16 16),Z2648,Z2648⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4384 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1219,(R Z5529 u87 87),Z1219,Z1219⟩,⟨Z1981,Z6622,Z1981,Z1981⟩,⟨(R (R (R Z2865 u40 40) u64 64) u184 184),Z7504,(R (R (R Z2865 u40 40) u64 64) u184 184),(R (R (R Z2865 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4596,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1399,Z5709,Z1399,Z1399⟩,⟨(R u107 Z2228 107),(R Z6829 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3054,(R (R Z7691 u28 28) u40 40),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z710 78),Z5262,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1578,Z5994,Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z7111,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩,⟨⟨(R Z1012 u148 148),(R Z5371 u84 84),(R Z1012 u148 148),(R Z1012 u148 148)⟩,⟨(R u43 Z1789 43),Z6330,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R Z7340 u16 16),Z2681,Z2681⟩,Z3817⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4476,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1279 u26 26),(R Z5549 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R (R Z2020 u40 40) u47 47) u167 167),(R Z6738 u28 28),(R (R (R Z2020 u40 40) u47 47) u167 167),(R (R (R Z2020 u40 40) u47 47) u167 167)⟩,⟨(R u128 Z2884 128),Z7541,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z455,Z4684,Z455,Z455⟩,⟨Z1467,Z5730,Z1467,Z1467⟩,⟨(R u45 Z2306 45),(R Z6857 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3115 45),(R Z7760 u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z758,Z5286,Z758,Z758⟩,⟨(R u127 Z1617 127),Z6090,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2532 49),(R Z7176 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩,⟨⟨Z1124,(R Z5401 u84 84),Z1124,Z1124⟩,⟨Z1866,Z6402,Z1866,Z1866⟩,⟨Z2736,(R (R Z7364 u16 16) u40 40),Z2736,Z2736⟩,(R Z4196 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4216,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1130,(R (R Z5419 u22 22) u87 87),Z1130,Z1130⟩,⟨Z1874,Z6422,Z1874,Z1874⟩,⟨(R Z2756 u22 22),(R Z7370 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4488,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1287 90),(R Z5556 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2032,(R Z6758 u40 40),Z2032,Z2032⟩,⟨(R Z2916 u185 185),Z7574,(R Z2916 u185 185),(R Z2916 u185 185)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4716,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1472,Z5739,Z1472,Z1472⟩,⟨(R (R (R u45 Z2312 45) u47 47) u173 173),(R Z6872 u40 40),(R (R (R u45 Z2312 45) u47 47) u173 173),(R (R (R u45 Z2312 45) u47 47) u173 173)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7776 u40 40),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z775 u111 111),Z5296,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),Z6118,(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2553 113),Z7206,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4267 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1150,(R Z5455 u22 22),Z1150,Z1150⟩,⟨Z1890,Z6486,Z1890,Z1890⟩,⟨Z2781,(R Z7395 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z4529,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1347 90),Z5657,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6780,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2971 u26 26),(R Z7637 u40 40),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),(R Z5211 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1518,Z5771,Z1518,Z1518⟩,⟨(R u45 Z2334 45),(R Z6982 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3197 128),(R Z7837 u40 40),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5325 u22 22) u84 84),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u128 Z1670 128),(R Z6194 u28 28),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2605 113),(R Z7308 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1166,(R Z5497 u22 22),Z1166,Z1166⟩,⟨(R (R Z1965 u40 40) u166 166),(R Z6562 u28 28),(R (R Z1965 u40 40) u166 166),(R (R Z1965 u40 40) u166 166)⟩,⟨Z2819,(R Z7448 u28 28),Z2819,Z2819⟩⟩,⟨⟨(R u8 Z308 8),Z4575,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1384 u28 28) u155 155),Z5678,(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,⟨Z2202,Z6809,Z2202,Z2202⟩,⟨(R u43 Z3009 43),Z7662,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5248,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5825,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u49 Z2502 49),(R Z7063 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R Z988 u87 87),(R Z5357 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1768,(R Z6278 u16 16),Z1768,Z1768⟩,⟨Z2654,(R (R Z7326 u16 16) u40 40),Z2654,Z2654⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4408 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5535 u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1988,(R Z6658 u40 40),Z1988,Z1988⟩,⟨(R u128 Z2871 128),Z7517,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u8 Z365 8),Z4624,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1407,Z5715,Z1407,Z1407⟩,⟨(R u107 Z2234 107),(R Z6841 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3083 128),(R Z7734 u28 28),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u78 Z720 78),Z5269,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1589,Z6018,Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R Z7130 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3412⟩,⟨⟨(R Z1067 u22 22),(R Z5378 u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1818 107),Z6354,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),(R (R Z7347 u16 16) u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R (R Z5424 u22 22) u87 87),Z1134,Z1134⟩,⟨Z1878,Z6438,Z1878,Z1878⟩,⟨Z2764,(R Z7374 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4504,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1334 90),(R Z5563 u87 87),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2046 u111 111),(R Z6767 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2934 113),(R Z7589 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5196 u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1477,Z5748,Z1477,Z1477⟩,⟨(R u109 Z2317 109),(R Z6918 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3151 109),(R Z7783 u40 40),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5307,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,Z6138,Z1654,Z1654⟩,⟨(R u113 Z2557 113),(R Z7259 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4273 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,(R Z5462 u22 22),Z1154,Z1154⟩,⟨(R u45 Z1904 45),(R Z6510 u40 40),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2787,(R Z7401 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z260 8),Z4543,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1353 90),Z5663,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6784,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2982 90),(R Z7647 u28 28),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z5218 u22 22),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5777,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2361 109),Z7005,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z936,(R (R Z5331 u84 84) u87 87),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6214,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R Z7312 u16 16),Z2626,Z2626⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4353 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,(R Z5521 u87 87),Z1206,Z1206⟩,⟨Z1970,Z6582,Z1970,Z1970⟩,⟨(R Z2836 u87 87),Z7458,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z318,Z4579,Z318,Z318⟩,⟨Z1391,Z5691,Z1391,Z1391⟩,⟨Z2206,Z6820,Z2206,Z2206⟩,⟨(R u107 Z3035 107),(R Z7673 u40 40),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z663 109),Z5254,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5962,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u113 Z2508 113),Z7073,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨Z995,(R Z5363 u84 84),Z995,Z995⟩,⟨Z1774,Z6298,Z1774,Z1774⟩,⟨Z2668,(R (R Z7333 u16 16) u28 28),Z2668,Z2668⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4415 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5540 u87 87),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1992,Z6682,Z1992,Z1992⟩,⟨Z2876,Z7531,Z2876,Z2876⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136),Z4640,(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136)⟩,⟨Z1411,Z5721,Z1411,Z1411⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6845 u28 28),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u128 Z3091 128),(R Z7738 u28 28),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z724,Z5274,Z724,Z724⟩,⟨(R u127 Z1602 127),Z6058,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2525 49),Z7141,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨Z1078,(R Z5387 u84 84),Z1078,Z1078⟩,⟨Z1837,Z6370,Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R (R Z7355 u16 16) u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4244,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R (R Z5429 u22 22) u87 87),Z1140,Z1140⟩,⟨Z1882,(R Z6454 u28 28),Z1882,Z1882⟩,⟨Z2773,(R (R Z7384 u16 16) u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z4516,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1338 90),(R Z5575 u87 87),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2078,(R Z6771 u16 16),Z2078,Z2078⟩,⟨Z2947,(R Z7599 u40 40),Z2947,Z2947⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z5200 u84 84),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1503,Z5757,Z1503,Z1503⟩,⟨(R u109 Z2325 109),(R (R Z6926 u16 16) u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3179 u64 64) u190 190),Z7788,(R (R Z3179 u64 64) u190 190),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5315 u22 22) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1660 128),Z6154,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2578 49),(R (R Z7297 u16 16) u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4284 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,(R Z5470 u22 22),Z1158,Z1158⟩,⟨(R u109 Z1925 109),Z6526,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2794,Z7418,Z2794,Z2794⟩⟩,⟨⟨(R u78 Z290 78),Z4558,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1357 90),Z5668,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2155,Z6794,Z2155,Z2155⟩,⟨(R u90 Z2988 90),Z7653,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u45 Z631 45),(R Z5224 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1547,Z5796,Z1547,Z1547⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7054 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u127 Z3252 127)⟩,⟨⟨Z959,(R (R Z5336 u84 84) u87 87),Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2645,(R Z7316 u16 16),Z2645,Z2645⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4378 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1210,(R Z5525 u87 87),Z1210,Z1210⟩,⟨Z1976,(R Z6606 u40 40),Z1976,Z1976⟩,⟨Z2847,Z7496,Z2847,Z2847⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4584,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1395,Z5703,Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z6824,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7683,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z702 78),Z5259,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1574,Z5982,Z1574,Z1574⟩,⟨(R u113 Z2512 113),(R Z7101 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨Z1002,(R Z5367 u84 84),Z1002,Z1002⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨(R Z2677 u84 84),(R (R Z7337 u16 16) u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3813⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4473,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1275 u26 26),(R Z5545 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1996,Z6722,Z1996,Z1996⟩,⟨(R u128 Z2880 128),Z7535,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z429 u137 137),Z4664,(R Z429 u137 137),(R Z429 u137 137)⟩,⟨(R u90 Z1452 90),Z5726,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6851,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3098,(R Z7746 u28 28),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z749 u16 16) u47 47) u143 143),Z5281,(R (R (R Z749 u16 16) u47 47) u143 143),(R (R (R Z749 u16 16) u47 47) u143 143)⟩,⟨Z1610,(R Z6078 u40 40),Z1610,Z1610⟩,⟨(R u49 Z2529 49),(R Z7160 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨Z1093,(R Z5394 u84 84),Z1093,Z1093⟩,⟨(R (R (R Z1862 u40 40) u44 44) u164 164),Z6386,(R (R (R Z1862 u40 40) u44 44) u164 164),(R (R (R Z1862 u40 40) u44 44) u164 164)⟩,⟨(R u113 Z2726 113),(R (R Z7360 u16 16) u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4258 u84 84) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,(R Z5448 u22 22),Z1145,Z1145⟩,⟨Z1886,(R Z6470 u40 40),Z1886,Z1886⟩,⟨Z2777,(R Z7389 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),Z4524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1343 90),Z5653,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6775 u16 16),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2958,(R Z7612 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z551 107),(R Z5205 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1514,Z5764,Z1514,Z1514⟩,⟨Z2329,(R Z6972 u28 28),Z2329,Z2329⟩,⟨(R (R Z3184 u64 64) u190 190),(R Z7805 u40 40),(R (R Z3184 u64 64) u190 190),(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨Z883,(R (R Z5319 u22 22) u84 84),Z883,Z883⟩,⟨(R u128 Z1666 128),Z6178,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2591 49),(R Z7302 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4300 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1162,(R Z5482 u22 22),Z1162,Z1162⟩,⟨Z1943,(R (R Z6546 u28 28) u40 40),Z1943,Z1943⟩,⟨Z2810,(R Z7428 u40 40),Z2810,Z2810⟩⟩,⟨⟨Z300,Z4562,Z300,Z300⟩,⟨Z1371,Z5673,Z1371,Z1371⟩,⟨(R (R Z2178 u44 44) u170 170),(R Z6800 u40 40),(R (R Z2178 u44 44) u170 170),(R (R Z2178 u44 44) u170 170)⟩,⟨Z2993,Z7657,Z2993,Z2993⟩⟩,⟨⟨(R u45 Z638 45),(R Z5231 u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u90 Z1552 90),Z5803,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u49 Z2493 49),(R (R Z7058 u16 16) u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5353 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1748,(R (R Z6254 u16 16) u28 28),Z1748,Z1748⟩,⟨Z2650,(R Z7321 u16 16),Z2650,Z2650⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4388 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1220 8),(R Z5530 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1982,(R Z6630 u40 40),Z1982,Z1982⟩,⟨(R (R (R Z2866 u40 40) u64 64) u184 184),Z7505,(R (R (R Z2866 u40 40) u64 64) u184 184),(R (R (R Z2866 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4600,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1400,Z5710,Z1400,Z1400⟩,⟨(R u107 Z2229 107),(R Z6833 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z3073 u44 44) u64 64) u188 188),(R Z7693 u28 28),(R (R (R Z3073 u44 44) u64 64) u188 188),(R (R (R Z3073 u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u78 Z711 78),Z5264,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1580,Z6002,Z1580,Z1580⟩,⟨(R u113 Z2516 113),(R Z7112 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨Z1042,(R Z5373 u84 84),Z1042,Z1042⟩,⟨(R u43 Z1801 43),Z6334,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2682 49),(R Z7341 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4478,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u90 Z1281 90),(R Z5551 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R (R Z2021 u40 40) u47 47) u167 167),Z6739,(R (R (R Z2021 u40 40) u47 47) u167 167),(R (R (R Z2021 u40 40) u47 47) u167 167)⟩,⟨Z2885,(R Z7554 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z459,Z4688,Z459,Z459⟩,⟨Z1468,Z5732,Z1468,Z1468⟩,⟨(R u45 Z2308 45),(R Z6863 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7763 u28 28),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z767,Z5288,Z767,Z767⟩,⟨(R Z1619 u87 87),Z6094,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2549 113),(R Z7179 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩,⟨⟨Z1125,(R Z5404 u84 84),Z1125,Z1125⟩,⟨Z1867,Z6406,Z1867,Z1867⟩,⟨Z2737,(R Z7365 u16 16),Z2737,Z2737⟩,(R Z4200 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4220,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1131,(R (R Z5420 u22 22) u87 87),Z1131,Z1131⟩,⟨Z1875,(R Z6426 u40 40),Z1875,Z1875⟩,⟨(R Z2757 u22 22),(R (R Z7371 u16 16) u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4492,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1292,(R Z5557 u87 87),Z1292,Z1292⟩,⟨Z2038,(R Z6764 u16 16),Z2038,Z2038⟩,⟨(R u113 Z2921 113),Z7583,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4724,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1473,Z5740,Z1473,Z1473⟩,⟨(R u109 Z2314 109),(R Z6885 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7778,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z776 u111 111),Z5299,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160),Z6126,(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2554 113),Z7229,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4268 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R Z5458 u22 22),Z1151,Z1151⟩,⟨(R u45 Z1892 45),(R Z6494 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2782,Z7398,Z2782,Z2782⟩⟩,⟨⟨Z244,Z4532,Z244,Z244⟩,⟨(R u90 Z1348 90),Z5659,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6781,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2972 u26 26),Z7639,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z559 u76 76),(R Z5213 u22 22),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1519,Z5772,Z1519,Z1519⟩,⟨(R u45 Z2335 45),(R Z6992 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R Z7838 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z5328 u84 84) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u128 Z1671 128),Z6198,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2614 113),(R Z7309 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4313 u22 22) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z5503 u22 22),Z1167,Z1167⟩,⟨(R (R Z1966 u40 40) u166 166),Z6570,(R (R Z1966 u40 40) u166 166),(R (R Z1966 u40 40) u166 166)⟩,⟨(R u127 Z2821 127),(R Z7455 u40 40),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u8 Z309 8),Z4576,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1385 u28 28) u155 155),Z5681,(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,⟨Z2203,(R Z6812 u40 40),Z2203,Z2203⟩,⟨(R u107 Z3028 107),Z7663,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z657 109),Z5249,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1559 78),Z5826,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2505 49),(R Z7064 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨Z990,(R Z5359 u84 84),Z990,Z990⟩,⟨Z1770,(R Z6282 u16 16),Z1770,Z1770⟩,⟨Z2660,(R Z7327 u16 16),Z2660,Z2660⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4410 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5536 u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1989,(R Z6666 u40 40),Z1989,Z1989⟩,⟨Z2872,(R Z7522 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136),Z4626,(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136)⟩,⟨Z1408,Z5717,Z1408,Z1408⟩,⟨(R u107 Z2238 107),(R (R Z6842 u28 28) u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3085 128),(R (R Z7735 u28 28) u40 40),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u78 Z721 78),Z5270,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1594 u63 63),Z6022,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨Z2522,(R Z7135 u28 28),Z2522,Z2522⟩,Z3413⟩,⟨⟨Z1068,(R Z5379 u84 84),Z1068,Z1068⟩,⟨(R u107 Z1819 107),Z6358,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R Z7348 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4240,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R Z5425 u22 22) u87 87),Z1137,Z1137⟩,⟨Z1879,Z6442,Z1879,Z1879⟩,⟨Z2768,(R Z7375 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z194,Z4508,Z194,Z194⟩,⟨(R u90 Z1335 90),(R Z5564 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2047 u111 111),(R Z6768 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2937 113),(R (R Z7591 u28 28) u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z5197 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1493,Z5750,Z1493,Z1493⟩,⟨(R u109 Z2322 109),(R Z6920 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7784 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5308,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1656,Z6142,Z1656,Z1656⟩,⟨(R u113 Z2558 113),Z7261,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4274 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R Z5464 u22 22),Z1155,Z1155⟩,⟨Z1913,Z6514,Z1913,Z1913⟩,⟨Z2790,Z7402,Z2790,Z2790⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4544,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1354 90),Z5664,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6787 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2984,(R Z7648 u28 28),Z2984,Z2984⟩⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R Z5219 u22 22),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5783,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7006,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z941,(R (R Z5332 u84 84) u87 87),Z941,Z941⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6218,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2628,(R Z7313 u16 16),Z2628,Z2628⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4355 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1207 8),(R Z5522 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1972,Z6586,Z1972,Z1972⟩,⟨Z2840,Z7463,Z2840,Z2840⟩⟩,⟨⟨Z320,Z4580,Z320,Z320⟩,⟨Z1392,Z5694,Z1392,Z1392⟩,⟨(R u43 Z2216 43),Z6821,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7674 u40 40),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 Z664 109),Z5255,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u78 Z1565 78),Z5970,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u113 Z2509 113),Z7086,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩,⟨⟨Z996,(R Z5364 u84 84),Z996,Z996⟩,⟨Z1778,Z6302,Z1778,Z1778⟩,⟨Z2671,(R Z7334 u16 16),Z2671,Z2671⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4416 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5542 u87 87),Z1254,Z1254⟩,⟨Z1993,Z6694,Z1993,Z1993⟩,⟨(R u128 Z2877 128),Z7532,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z406,Z4644,Z406,Z406⟩,⟨Z1412,Z5722,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R Z6846 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3095 128),(R Z7739 u28 28),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z5275,(R (R (R Z746 u16 16) u47 47) u143 143),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨Z1604,(R Z6062 u28 28),Z1604,Z1604⟩,⟨(R u49 Z2526 49),Z7142,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨(R Z1089 u87 87),(R Z5388 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,Z6374,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R (R Z7356 u16 16) u28 28) u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,(R Z5443 u22 22),Z1142,Z1142⟩,⟨Z1883,Z6458,Z1883,Z1883⟩,⟨Z2774,(R (R Z7385 u16 16) u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z4517,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1340 90),(R Z5581 u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2081,(R Z6772 u16 16),Z2081,Z2081⟩,⟨Z2949,Z7601,Z2949,Z2949⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z5201 u84 84),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1509,Z5758,Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R Z6927 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3180 u64 64) u190 190),Z7791,(R (R Z3180 u64 64) u190 190),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5316 u22 22) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 Z1661 128),Z6158,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2579 49),(R Z7298 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4288 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1159,(R Z5471 u22 22),Z1159,Z1159⟩,⟨(R u109 Z1930 109),(R Z6534 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2797,(R Z7424 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z291 78),Z4559,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1358 90),Z5669,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2175,Z6795,Z2175,Z2175⟩,⟨(R u90 Z2990 90),(R Z7654 u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u45 Z633 45),(R Z5225 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1548 78),Z5798,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2490 49),(R Z7055 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u127 Z3255 127)⟩,⟨⟨Z960,(R (R Z5337 u84 84) u87 87),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6238 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2646,(R Z7317 u16 16),Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4379 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1211 8),(R Z5526 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1979,Z6614,Z1979,Z1979⟩,⟨Z2853,(R Z7502 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R Z348 u72 72),Z4592,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1397,Z5705,Z1397,Z1397⟩,⟨(R (R (R (R u43 Z2225 43) u44 44) u47 47) u171 171),Z6825,(R (R (R (R u43 Z2225 43) u44 44) u47 47) u171 171),(R (R (R (R u43 Z2225 43) u44 44) u47 47) u171 171)⟩,⟨(R u107 Z3045 107),(R Z7688 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z708 78),Z5260,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1575,(R Z5989 u28 28),Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z7109,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3326⟩,⟨⟨Z1005,(R Z5369 u84 84),Z1005,Z1005⟩,⟨Z1782,Z6318,Z1782,Z1782⟩,⟨(R Z2679 u84 84),(R Z7338 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3814⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4474,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R Z1276 u26 26),(R Z5547 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R (R (R Z2017 u40 40) u47 47) u167 167),(R Z6725 u40 40),(R (R (R Z2017 u40 40) u47 47) u167 167),(R (R (R Z2017 u40 40) u47 47) u167 167)⟩,⟨(R u128 Z2881 128),Z7536,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5728,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z6852,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3102,(R (R Z7757 u28 28) u40 40),Z3102,Z3102⟩⟩,⟨⟨Z755,Z5282,Z755,Z755⟩,⟨(R u127 Z1611 127),Z6082,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2530 49),Z7165,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩,⟨⟨(R Z1094 u87 87),(R Z5395 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R (R Z1863 u40 40) u44 44) u164 164),Z6390,(R (R (R Z1863 u40 40) u44 44) u164 164),(R (R (R Z1863 u40 40) u44 44) u164 164)⟩,⟨Z2731,(R Z7362 u16 16),Z2731,Z2731⟩,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4260 u84 84) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R Z5450 u22 22),Z1146,Z1146⟩,⟨Z1887,Z6474,Z1887,Z1887⟩,⟨Z2778,(R Z7390 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4525,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1344 90),Z5654,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2098 u72 72),(R Z6776 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2960,(R Z7618 u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z554 107),(R Z5206 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1515,Z5765,Z1515,Z1515⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6973,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨(R u128 Z3185 128),(R Z7818 u40 40),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5321 u22 22) u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u128 Z1667 128),Z6182,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2602 113),(R Z7303 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4302 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1163,(R Z5488 u22 22),Z1163,Z1163⟩,⟨Z1949,(R Z6550 u28 28),Z1949,Z1949⟩,⟨(R u127 Z2815 127),Z7429,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u8 Z302 8),Z4564,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1381 u28 28) u155 155),Z5674,(R (R Z1381 u28 28) u155 155),(R (R Z1381 u28 28) u155 155)⟩,⟨Z2195,Z6801,Z2195,Z2195⟩,⟨Z2999,Z7658,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5232 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1553 78),Z5804,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2495 49),(R Z7059 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5354 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1754,(R Z6258 u16 16),Z1754,Z1754⟩,⟨Z2651,(R (R Z7322 u16 16) u28 28),Z2651,Z2651⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4392 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1221 8),(R Z5532 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1983,Z6637,Z1983,Z1983⟩,⟨Z2867,(R Z7506 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z354 8),Z4608,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1401,Z5711,Z1401,Z1401⟩,⟨(R u107 Z2230 107),Z6834,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188),Z7701,(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188),(R (R (R (R Z3075 u28 28) u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u78 Z712 78),Z5265,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1583,(R Z6006 u40 40),Z1583,Z1583⟩,⟨(R u113 Z2517 113),Z7114,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩,⟨⟨(R Z1063 u22 22),(R Z5374 u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u43 Z1802 43),Z6338,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2687 49),(R (R Z7343 u16 16) u28 28),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4480,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u90 Z1283 90),(R Z5552 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2025,(R Z6742 u40 40),Z2025,Z2025⟩,⟨(R u128 Z2886 128),Z7569,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u12 Z463 12),Z4712,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1469,Z5734,Z1469,Z1469⟩,⟨(R u45 Z2309 45),(R Z6869 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3137 109),(R Z7770 u40 40),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z772 u111 111),Z5289,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1625,Z6102,Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z7180 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩,⟨⟨Z1126,(R Z5412 u84 84),Z1126,Z1126⟩,⟨Z1869,(R Z6410 u28 28),Z1869,Z1869⟩,⟨Z2745,(R Z7366 u16 16),Z2745,Z2745⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4224,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1132,(R (R Z5422 u22 22) u87 87),Z1132,Z1132⟩,⟨Z1876,Z6430,Z1876,Z1876⟩,⟨(R Z2759 u22 22),(R Z7372 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4498,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1293,(R Z5560 u87 87),Z1293,Z1293⟩,⟨(R Z2043 u111 111),(R Z6765 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2924 113),Z7584,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5193 u22 22) u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1474,Z5741,Z1474,Z1474⟩,⟨(R u109 Z2315 109),Z6892,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7779,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u78 Z806 78),Z5300,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160),(R Z6130 u28 28),(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2555 113),(R Z7232 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3522⟩⟩,⟨⟨⟨Z35,(R Z4270 u84 84),Z35,Z35⟩,⟨Z1152,(R Z5460 u22 22),Z1152,Z1152⟩,⟨(R u45 Z1898 45),Z6498,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2784,Z7399,Z2784,Z2784⟩⟩,⟨⟨Z247,Z4540,Z247,Z247⟩,⟨(R u90 Z1350 90),Z5660,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6782,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u90 Z2976 90),(R Z7643 u28 28),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R Z5214 u22 22),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,⟨Z1523,Z5775,Z1523,Z1523⟩,⟨(R u45 Z2337 45),(R (R Z6995 u28 28) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u90 Z927 90),(R (R Z5329 u84 84) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1672,Z6202,Z1672,Z1672⟩,⟨(R u113 Z2616 113),(R (R Z7310 u16 16) u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4316 u22 22) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,(R Z5504 u22 22),Z1168,Z1168⟩,⟨(R (R Z1967 u40 40) u166 166),Z6574,(R (R Z1967 u40 40) u166 166),(R (R Z1967 u40 40) u166 166)⟩,⟨(R u127 Z2827 127),Z7456,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u8 Z310 8),Z4577,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1387,Z5685,Z1387,Z1387⟩,⟨Z2204,Z6813,Z2204,Z2204⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7667 u40 40),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u109 Z659 109),Z5250,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1561 78),Z5841,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u113 Z2506 113),(R Z7065 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨Z992,(R Z5360 u84 84),Z992,Z992⟩,⟨Z1772,(R Z6286 u16 16),Z1772,Z1772⟩,⟨Z2662,(R Z7330 u16 16),Z2662,Z2662⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4412 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5538 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1990,Z6674,Z1990,Z1990⟩,⟨(R u128 Z2874 128),(R (R Z7525 u28 28) u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136),Z4628,(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136)⟩,⟨Z1409,Z5718,Z1409,Z1409⟩,⟨(R u107 Z2239 107),(R Z6843 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 Z3089 128),(R Z7736 u28 28),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u78 Z722 78),Z5271,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1599,Z6050,Z1599,Z1599⟩,⟨(R u49 Z2523 49),(R Z7139 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩,⟨⟨Z1076,(R Z5380 u84 84),Z1076,Z1076⟩,⟨(R u107 Z1827 107),(R Z6362 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),(R (R Z7353 u16 16) u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4241,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R (R Z5427 u22 22) u87 87),Z1138,Z1138⟩,⟨Z1880,Z6450,Z1880,Z1880⟩,⟨Z2769,(R (R Z7377 u16 16) u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z4513,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1336 90),(R Z5569 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2048 u111 111),(R (R Z6769 u16 16) u28 28),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2942,(R Z7593 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z5198 u84 84),Z512,Z512⟩,⟨Z1494,Z5753,Z1494,Z1494⟩,⟨(R u109 Z2323 109),(R (R Z6922 u16 16) u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3167,(R Z7785 u40 40),Z3167,Z3167⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5310,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 Z1658 128),(R Z6146 u40 40),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨Z2575,(R Z7293 u16 16),Z2575,Z2575⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4276 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1156,(R Z5467 u22 22),Z1156,Z1156⟩,⟨(R u109 Z1918 109),Z6518,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2791,Z7403,Z2791,Z2791⟩⟩,⟨⟨(R u78 Z281 78),Z4548,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1355 90),Z5665,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2985 90),(R Z7649 u28 28),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z5220 u22 22),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5784,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2363 109),(R Z7010 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z957,(R (R Z5333 u84 84) u87 87),Z957,Z957⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6222,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2633,(R (R Z7314 u16 16) u40 40),Z2633,Z2633⟩,Z3639⟩⟩,⟨⟨⟨Z88,(R Z4360 u22 22),Z88,Z88⟩,⟨Z1208,(R Z5523 u87 87),Z1208,Z1208⟩,⟨Z1973,Z6590,Z1973,Z1973⟩,⟨Z2841,Z7489,Z2841,Z2841⟩⟩,⟨⟨Z341,Z4581,Z341,Z341⟩,⟨Z1393,Z5696,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z6822,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R Z7675 u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z698 78),Z5256,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1572,Z5974,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z7095,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3323⟩,⟨⟨Z999,(R Z5365 u84 84),Z999,Z999⟩,⟨Z1779,Z6306,Z1779,Z1779⟩,⟨Z2675,(R Z7335 u16 16),Z2675,Z2675⟩,Z3810⟩⟩,⟨⟨⟨Z139,Z4470,Z139,Z139⟩,⟨Z1266,(R Z5543 u87 87),Z1266,Z1266⟩,⟨Z1994,(R Z6715 u16 16),Z1994,Z1994⟩,⟨Z2878,(R Z7533 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z4652,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1440 90),Z5723,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2271 107),Z6849,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 Z3096 128),(R Z7741 u28 28),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z5278,(R (R (R Z747 u16 16) u47 47) u143 143),(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨(R u127 Z1605 127),Z6066,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2527 49),(R Z7146 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩,⟨⟨(R Z1090 u87 87),(R Z5391 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R (R Z1858 u40 40) u44 44) u164 164),(R Z6378 u40 40),(R (R (R Z1858 u40 40) u44 44) u164 164),(R (R (R Z1858 u40 40) u44 44) u164 164)⟩,⟨(R u113 Z2720 113),(R (R Z7357 u16 16) u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4253 u22 22) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,(R Z5444 u22 22),Z1143,Z1143⟩,⟨Z1884,Z6462,Z1884,Z1884⟩,⟨Z2775,(R (R Z7386 u16 16) u40 40),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z225 65),Z4518,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1341 90),(R Z5582 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2087,(R (R Z6773 u16 16) u40 40),Z2087,Z2087⟩,⟨Z2952,Z7602,Z2952,Z2952⟩⟩,⟨⟨(R u43 Z528 43),(R Z5202 u84 84),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1510,Z5759,Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z6950,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3181 u64 64) u190 190),(R Z7797 u40 40),(R (R Z3181 u64 64) u190 190),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5317 u22 22) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1662,Z6162,Z1662,Z1662⟩,⟨(R u49 Z2587 49),(R Z7299 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4292 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R Z5475 u22 22),Z1160,Z1160⟩,⟨(R u109 Z1931 109),(R Z6538 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2808 u63 63),Z7425,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 Z293 78),Z4560,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1359 90),Z5670,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R (R Z2176 u44 44) u170 170),(R Z6796 u28 28),(R (R Z2176 u44 44) u170 170),(R (R Z2176 u44 44) u170 170)⟩,⟨(R u90 Z2991 90),Z7655,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5226 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1550 90),Z5799,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2491 49),(R Z7056 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z962,(R (R Z5338 u84 84) u87 87),Z962,Z962⟩,⟨Z1731,(R Z6242 u16 16),Z1731,Z1731⟩,⟨Z2647,(R Z7318 u16 16),Z2647,Z2647⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4380 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1218 8),(R Z5528 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1980,Z6618,Z1980,Z1980⟩,⟨(R (R (R Z2864 u40 40) u64 64) u184 184),Z7503,(R (R (R Z2864 u40 40) u64 64) u184 184),(R (R (R Z2864 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4594,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1398,Z5708,Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z6827,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z7689 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z709 78),Z5261,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1577,(R Z5990 u28 28),Z1577,Z1577⟩,⟨(R u113 Z2514 113),Z7110,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3327⟩,⟨⟨Z1008,(R Z5370 u84 84),Z1008,Z1008⟩,⟨Z1784,Z6322,Z1784,Z1784⟩,⟨(R Z2680 u84 84),(R Z7339 u16 16),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4475,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1278 u26 26),(R Z5548 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R (R Z2018 u40 40) u47 47) u167 167),(R Z6732 u16 16),(R (R (R Z2018 u40 40) u47 47) u167 167),(R (R (R Z2018 u40 40) u47 47) u167 167)⟩,⟨(R u128 Z2883 128),Z7537,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,Z5729,Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z6853,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R Z7759 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z756,Z5283,Z756,Z756⟩,⟨(R u127 Z1614 127),Z6086,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2531 49),(R Z7174 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩,⟨⟨Z1122,(R Z5400 u84 84),Z1122,Z1122⟩,⟨Z1864,Z6394,Z1864,Z1864⟩,⟨Z2734,(R Z7363 u16 16),Z2734,Z2734⟩,(R Z4192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4265 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,(R Z5451 u22 22),Z1147,Z1147⟩,⟨Z1888,Z6478,Z1888,Z1888⟩,⟨Z2779,(R Z7392 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z4527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1345 90),Z5655,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6777 u16 16),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2963,(R Z7620 u40 40),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z5208 u22 22) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1516,Z5766,Z1516,Z1516⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6974,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨(R u128 Z3186 128),(R Z7833 u40 40),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5323 u22 22) u84 84),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1668,Z6186,Z1668,Z1668⟩,⟨(R u113 Z2603 113),(R Z7305 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4304 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,(R Z5495 u22 22),Z1164,Z1164⟩,⟨Z1962,(R Z6554 u28 28),Z1962,Z1962⟩,⟨Z2816,Z7439,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z303 8),Z4568,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R Z1382 u28 28) u155 155),Z5676,(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,⟨Z2198,Z6804,Z2198,Z2198⟩,⟨(R u43 Z3002 43),Z7660,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5233 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1555 78),Z5812,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u49 Z2499 49),(R Z7060 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5355 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1755,(R Z6262 u16 16),Z1755,Z1755⟩,⟨Z2652,(R Z7323 u16 16),Z2652,Z2652⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4396 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1223 u22 22),(R Z5533 u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1985,Z6638,Z1985,Z1985⟩,⟨(R u128 Z2868 128),Z7507,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u8 Z356 8),Z4612,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1403,Z5713,Z1403,Z1403⟩,⟨(R u107 Z2232 107),(R Z6839 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188),Z7708,(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188),(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188)⟩⟩,⟨⟨(R u78 Z715 78),Z5266,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1584,Z6010,Z1584,Z1584⟩,⟨(R u113 Z2518 113),(R Z7118 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3378⟩,⟨⟨(R Z1064 u22 22),(R Z5375 u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1807,Z6342,Z1807,Z1807⟩,⟨(R u49 Z2688 49),(R Z7344 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4482,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1284 90),(R Z5553 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2026,(R Z6748 u16 16),Z2026,Z2026⟩,⟨Z2889,Z7570,Z2889,Z2889⟩⟩,⟨⟨(R u12 Z474 12),Z4713,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1470,Z5735,Z1470,Z1470⟩,⟨(R u45 Z2310 45),(R Z6870 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3139 109),Z7772,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z773 u111 111),Z5290,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1627,Z6110,Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R Z7183 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩,⟨⟨Z1127,(R Z5413 u84 84),Z1127,Z1127⟩,⟨Z1870,Z6414,Z1870,Z1870⟩,⟨Z2746,(R Z7367 u16 16),Z2746,Z2746⟩,Z4208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30483 ok30483)
