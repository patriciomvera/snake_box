import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 1153022671622438962) (lf 57349)) (node (lf 57727112241161) (lf 954846693550620696) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 6715398563727063498796) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 828737101985054728) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325703) (lf 83572547674136) (lf 140753864458356) (lf 92919001325703)) (node (lf 11745419407) (lf 1144024266179592264) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769924) (lf 7822338317239982850094) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307497500845) (lf 828753594659684364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026940559) (lf 878307491057238046) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091751) (lf 8265006119719660945432) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 954873080219074632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 9002776801278559600660) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832607381) (lf 954870335600754742) (lf 14832607381) (lf 14832607381)) (node (lf 4228309039) (lf 7822320294045380313118) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 950352991003951142) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 1153055656032239652) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3359067) (lf 882808893406216248) (lf 1335443)) (node (lf 128105521160357) (lf 774711504548495400) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 9371765739143089799212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399556) (lf 105564056191040) (lf 1153052359644790852) (lf 7379454317793767399556)) (node (lf 12953444521) (lf 6715326495137909162008) (lf 12953444521) (lf 12953444521)) (node (lf 113813078204559) (lf 7822284278442500816950) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 1098979471933243404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 783718705078321192) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 954876378753957966) (lf 974919) (lf 974919)) (node (lf 25502253148) (lf 140750106034196) (lf 25502253148) (lf 25502253148))) (node (node (lf 8191210140077751713934) (lf 105564055994432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015642808479) (lf 1144001175227400222) (lf 105015642808479) (lf 105015642808479)) (node (lf 15101305037) (lf 950360688390766642) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 882808892198256678) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 8707908139066776682552) (lf 13221568645)) (node (lf 1417261) (lf 927836090902626348) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8265060173910305767468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 9002839845076273135624) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1207006484530044932) (lf 139647641436227) (lf 1153052362329145452) (lf 1207006484530044932)) (node (lf 417811) (lf 8264898033328603856920) (lf 417811) (lf 417811)) (node (lf 5436448841) (lf 9371900852629469298742) (lf 5436448841) (lf 5436448841)) (node (lf 202317388120144) (lf 1099008059235991564) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12282159251) (lf 927848737165393964) (lf 12282159251) (lf 12282159251)) (node (lf 8120639513) (lf 7379472335485979164702) (lf 8120639513) (lf 8120639513)) (node (lf 1630359) (lf 140751649439752) (lf 1630359) (lf 1630359)) (node (lf 9445881521099733975230) (lf 6789167521225479897124) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3020234789) (lf 954875284275494988) (lf 3020234789) (lf 3020234789)) (node (lf 141300197744825) (lf 9371729708147047514152) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 104466221785150) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506485) (lf 8707664936990316838954) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 1062957276816310340) (lf 11208417415)) (node (lf 1433647) (lf 954863186225037366) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 7600878309163263246382) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 9002947931467330224136) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 927848735823216664) (lf 96217938927759) (lf 96217938927759)) (node (lf 7852040213) (lf 7527055291976643887128) (lf 7852040213) (lf 7852040213)) (node (lf 1008921229322158224) (lf 927847084408291392) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443654372) (lf 140750105985038) (lf 16443654372) (lf 16443654372))) (node (node (lf 119309428007049) (lf 927848737299611694) (lf 119309428007049) (lf 119309428007049)) (node (lf 172627486720042) (lf 7379517371482252951582) (lf 172627486720042) (lf 172627486720042)) (node (lf 14564368537) (lf 950352989393338382) (lf 14564368537) (lf 14564368537)) (node (lf 3252619) (lf 882808892064038948) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952352403462) (lf 1144030866671910996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 8265042157312772997160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 140751649931332) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 8707718980185845383210) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1098981675117740082) (lf 1106053)) (node (lf 57728185999369) (lf 756691608480841758) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 7600842279266732589100) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 140746615259144) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 86871082557470) (lf 1153049060707205182) (lf 92918464454789)) (node (lf 16040452239) (lf 112159850692684) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472298815684) (lf 7822347324439237607470) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307833036972) (lf 828755793682972684) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 7600959361861928157208) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 1144024264971583560) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164312) (lf 7010564470111323176980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14765490330) (lf 1144014371850010678) (lf 14765490330) (lf 14765490330)) (node (lf 8523341871) (lf 7600977379558972555294) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 950357389318963242) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 6789203551122010554406) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3375457) (lf 1098981675520393272) (lf 872488965)) (node (lf 15637749897) (lf 900812294115098664) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147973) (lf 7822284272944942678060) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 846770197561163784) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 109964250185800) (lf 9003056057440805912656) (lf 5033287691)) (node (lf 11611218065) (lf 7822131139562495524888) (lf 11611218065) (lf 11611218065)) (node (lf 8191291231262545068174) (lf 7527172402059630149686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983726) (lf 114361826410508) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235077) (lf 900812289282998307) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639543) (lf 9371954879332323426328) (lf 8120639543) (lf 8120639543)) (node (lf 1777875) (lf 1008922872817385556) (lf 1777875) (lf 1777875)) (node (lf 1720444884563509310) (lf 1153049057888632852) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6510092313) (lf 918844286085726280) (lf 6510092313) (lf 6510092313)) (node (lf 864796144030826654) (lf 7379472340983537303592) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810637) (lf 1062965522482430002) (lf 1810637) (lf 1810637)) (node (lf 3227943) (lf 140750106181670) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3441009) (lf 9003074058645175894072) (lf 1105927)) (node (lf 59926403915789) (lf 819750799357165614) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 8265069181109560524844) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542568) (lf 936852085713534984) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863667727) (lf 774708756306296856) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089971177395601554) (lf 6715389545532692463640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 7600959383852160712768) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662515) (lf 1153011674090078222) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 8264916051025648255006) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 116010422517772) (lf 6510288981) (lf 6510288981)) (node (lf 141304358772929) (lf 1153014974101405732) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905692598437) (lf 112163273244748) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559293) (lf 7822239234749645635624) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564942032) (lf 129757338894444) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 7231952432688632627242) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209159) (lf 3416479) (lf 1062963873886077008) (lf 40133852209159)) (node (lf 34637770743823) (lf 900825488254632000) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1153055654153191432) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 83570937061400) (lf 113810124955787) (lf 113810124955787)) (node (lf 1387172460662915092) (lf 9371729699350954491928) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 680003) (lf 1008911877701107776) (lf 680003) (lf 680003)) (node (lf 16443539668) (lf 8560226076996030562318) (lf 16443539668) (lf 16443539668))) (node (node (lf 7969822186296669536392) (lf 1008913530592428078) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12886450348) (lf 8264961087021922041886) (lf 12886450348) (lf 12886450348)) (node (lf 1008925627771322520) (lf 950352989795991572) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178761) (lf 1071960076413943844) (lf 3178761) (lf 3178761))) (node (node (lf 100617059360903) (lf 1144037463741677664) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 7822338313941447966760) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1071972723750453328) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 8707800044979138199594) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1153029268692303922) (lf 1597573)) (node (lf 128104447402149) (lf 864777999537930270) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 9371729710346070769708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 7674512142180183867400) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 92368640737315) (lf 8707800059272789360708) (lf 110511187435657)) (node (lf 131403384971407) (lf 1008922874427998292) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960527) (lf 828760191729549324) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 1008895937332641822) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 9371846792941266337816) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 9371873843126332932172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543862660726840) (lf 846777894947979284) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228112411) (lf 918839888039215168) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672799) (lf 9371864810638310735902) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 950367284923760682) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 1153019372282200102) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1153025970560024632) (lf 1409392645)) (node (lf 58827026571307) (lf 1008898685172187176) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595147913) (lf 7527172396562072010796) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 846774595607740424) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 113262785069134) (lf 1153052360450097232) (lf 11476885643)) (node (lf 95669055717520) (lf 6346436649659320827928) (lf 95669055717520) (lf 95669055717520)) (node (lf 1712209) (lf 900819989085880374) (lf 1712209) (lf 1712209)) (node (lf 7449976937) (lf 134153036005388) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080579607) (lf 92369916461096) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 7084306415907579953182) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 116007603634184) (lf 1777815) (lf 1777815)) (node (lf 141304358985967) (lf 6789149506826970382372) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 1144019320927797406) (lf 8264916056523206393896) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 778271) (lf 116011094704184) (lf 778271) (lf 778271)) (node (lf 3195179) (lf 1153035864956862502) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 882809993186279486) (lf 4764852231)) (node (lf 15906218155) (lf 954858788178526254) (lf 15906218155) (lf 15906218155)) (node (lf 7181279307) (lf 954857687056285740) (lf 7181279307) (lf 7181279307)) (node (lf 128108407095464) (lf 140750105935880) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9961593105864873598986) (lf 819744752580083736) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825623061) (lf 7600833261072361553944) (lf 3825623061) (lf 3825623061)) (node (lf 123709085573265) (lf 9371846814931498893376) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 846770197963816974) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 1144021519279570988) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 7084333437505344225310) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 122608297689100) (lf 6510288969) (lf 6510288969)) (node (lf 141304291655872) (lf 9002812838871671652388) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8412490009117514285188) (lf 1008919579315667022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 7379562412976084877352) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 17181409375) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 1153022671085568042) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143286557491204) (lf 3539325) (lf 1062977068025610344) (lf 9740205143286557491204)) (node (lf 61027123585063) (lf 1008911879311720512) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 9371810776238875213870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1098959680723648524) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 1144003925751349272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 7822239225953552613400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 1153051256509267982) (lf 8121147495) (lf 8121147495))) (node (node (lf 253979) (lf 864791194952532022) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 7527136360068471586846) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 1062965520469164052) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 8707718976887310499876) (lf 3293449) (lf 3293449))) (node (node (lf 8486322021408760414342) (lf 756688309945958424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 927833890268758056) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1099008065611399276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375433) (lf 1153049059365027882) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1153051258925187122) (lf 1597575)) (node (lf 12416524453) (lf 954849992085504030) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 7600878308063751618604) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379382255801213173892) (lf 107214061830190) (lf 1153049061109858372) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 1144037460319125600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 9371954891426951331886) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 103366441500684) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704458261) (lf 1144003926154002462) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 9371864807339775852568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 1008918474770874444) (lf 974937) (lf 974937)) (node (lf 139654823035114) (lf 855787293226024980) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 999886538786652302) (lf 954868685058244672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117047) (lf 954849990474891294) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 1071972721200316458) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 8707691956389057855526) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 9002893914660080746552) (lf 4630683653)) (node (lf 1053937981860438178) (lf 819749699845537836) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 128106595131529) (lf 900814491527741484) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032805) (lf 846777894142672904) (lf 8121032805) (lf 8121032805))) (node (node (lf 1207006482449645572) (lf 123158389719136) (lf 1153051262549065832) (lf 1207006482449645572)) (node (lf 1466419) (lf 7379454317788934766616) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 7822347328837284118582) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260479568) (lf 140750642249740) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671562903) (lf 878301994438541356) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 756691606870229022) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 950360685572194312) (lf 1827015) (lf 1827015)) (node (lf 141304358887615) (lf 8707610890496253411364) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368227) (lf 109964249989192) (lf 1368227) (lf 1368227)) (node (lf 106115691421881) (lf 7379481348182792060968) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826975) (lf 1062950674377629752) (lf 1826975) (lf 1826975)) (node (lf 3506477) (lf 1153055656166457382) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 1098982775300456510) (lf 13355786375)) (node (lf 15906218149) (lf 864791193677463606) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 1144008871808794668) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1153029265873731592) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431691) (lf 900809545872900120) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852154901) (lf 9371720692151699734552) (lf 7852154901) (lf 7852154901)) (node (lf 123709085524113) (lf 918839885153534016) (lf 123709085524113) (lf 123709085524113)) (node (lf 991349) (lf 882808890587643918) (lf 991349) (lf 991349))) (node (node (lf 101715094462613) (lf 878307492130979886) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495894168) (lf 8264925058224903012382) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 129756532932620) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 8707691955289546227748) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 1008922875703066708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 864783495485456424) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1062972120357503038) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 1044938479052324906) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083657170948) (lf 3441023) (lf 1071986466303623276) (lf 9740205152083657170948)) (node (lf 12819226795) (lf 927851484065415240) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301381) (lf 8265042160611307880494) (lf 121510062301381) (lf 121510062301381)) (node (lf 892973) (lf 103365099159564) (lf 892973) (lf 892973))) (node (node (lf 7600842271574581174406) (lf 878296495940796446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015777091763) (lf 7379562404179991855128) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327403610181) (lf 8265069196502723313736) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798647) (lf 9002749779680795328532) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269899) (lf 918834390481076278) (lf 1269899) (lf 1269899)) (node (lf 69823350956087) (lf 864777997927317534) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 950373881590972452) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 864774701003046936) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 9371900844932887904296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1099009165123027054) (lf 7047258181) (lf 7047258181)) (node (lf 3490121) (lf 846777896961245234) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 855787295239290930) (lf 90117)) (node (lf 31338833158153) (lf 1008889889079164952) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302198343) (lf 7084333445201925619756) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 103363219914760) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 89620399390744) (lf 8560226103384309628990) (lf 110511187370119)) (node (lf 16040452263) (lf 927853683088670796) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697860) (lf 8265060175009817395246) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307833233612) (lf 103365233393676) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14026940553) (lf 900809546275553310) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 864774699392434200) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974708232082422267924) (lf 9371900862525073948744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781943) (lf 1153014973027663892) (lf 16577781943) (lf 16577781943))) (node (node (lf 12617728148) (lf 1008906383028650038) (lf 12617728148) (lf 12617728148)) (node (lf 4228309023) (lf 8265042151815214858270) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 116011094556710) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 6789167522324991524902) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1044938479991849016) (lf 1597587)) (node (lf 128104447385737) (lf 783718703803252776) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 7379562415175108132908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 105562780491840) (lf 1153055658179723332) (lf 1006739467)) (node (lf 11745435793) (lf 7084261376612771282968) (lf 11745435793) (lf 11745435793)) (node (lf 131405532717199) (lf 8265006136212335362102) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452463) (lf 140749836845068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 878297596123529256) (lf 14295408787) (lf 14295408787)) (node (lf 4362543159) (lf 954846691940007960) (lf 4362543159) (lf 4362543159)) (node (lf 581655) (lf 9371900865823608832078) (lf 581655) (lf 581655)) (node (lf 208914994790492) (lf 9002866873271107174420) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 4362330137) (lf 107215269593152) (lf 4362330137) (lf 4362330137)) (node (lf 140200551833775) (lf 6420241649148895789096) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843421) (lf 116011094655026) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 1044938478783889446) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 8781695115361749106744) (lf 11074183301)) (node (lf 24741897609229) (lf 1008900884195442732) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 918828890037256236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 1153022668803866632) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 139651064135806) (lf 1153055660864077932) (lf 1171471)) (node (lf 133602945163411) (lf 756688308335345688) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223437) (lf 1008906380142968886) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 140753326931980) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546503) (lf 954857689941966892) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 7527046288075924013086) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 140752454746120) (lf 2023575) (lf 2023575)) (node (lf 9445881521099197104318) (lf 846770199440212004) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6778363941) (lf 1008918477656555596) (lf 6778363941) (lf 6778363941)) (node (lf 17248559295) (lf 7084369471799921393704) (lf 17248559295) (lf 17248559295)) (node (lf 9445746397716005191888) (lf 116011631607876) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522869) (lf 9002812842170206535722) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 1071964476071067716) (lf 13356032135)) (node (lf 34637770743847) (lf 1008906381753581622) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710789) (lf 7822239238048180518958) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 9003056017858387312648) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124972175) (lf 954852741401444376) (lf 113810124972175) (lf 113810124972175)) (node (lf 1387172460663029796) (lf 7822203197156533583896) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1008921229187940496) (lf 8265096213702441074752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443654356) (lf 9002866869972572291086) (lf 16443654356) (lf 16443654356))) (node (node (lf 828746454143238280) (lf 954858789453594670) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 172627486720026) (lf 7527091324072197799966) (lf 172627486720026) (lf 172627486720026)) (node (lf 15101272265) (lf 1098994317085540366) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 936852087592583204) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 123156242038880) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 900812292504485928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1044951125986181200) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 9002866885365735079978) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 140750106279986) (lf 1138821)) (node (lf 11342766245) (lf 774706006990356510) (lf 11342766245) (lf 11342766245)) (node (lf 13490512007) (lf 7822203208151649861676) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 846754804398145544) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325701) (lf 89620802043934) (lf 9003074061943710777406) (lf 92919001325701)) (node (lf 105015105904807) (lf 1144026465202847820) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 8265069182209072152622) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 103365501861900) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 927848736225869854) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 7822320290746845429784) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 7822347340931912024140) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 8707664924895688933396) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120958896783508) (lf 900825489529700416) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523341855) (lf 7822338308443889827870) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 950360687853895722) (lf 1663131) (lf 1663131)) (node (lf 3490073) (lf 7010564480006927826982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 140750106329144) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 918826692624613416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 8265006130714777223212) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 7674611221371986198536) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403045515) (lf 112159850332227) (lf 1153049061915164752) (lf 10403045515)) (node (lf 12953428113) (lf 8264852997332330070040) (lf 12953428113) (lf 12953428113)) (node (lf 8781650092566125297806) (lf 7600959378354602573878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1076488969238724782) (lf 127555966140428) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295408773) (lf 900812289283219496) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558569) (lf 1143997876692516888) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 9371954912317672259668) (lf 1827033) (lf 1827033)) (node (lf 1720444884026638398) (lf 9003074038853966594068) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 158333969612824) (lf 918844288233209928) (lf 158333969612824) (lf 158333969612824)) (node (lf 1144019871287656622) (lf 7527046293573482151976) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 794719) (lf 1098994319501459506) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 9002866883166711824422) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1153051259327840312) (lf 1006706695)) (node (lf 1351139264859242508) (lf 864786795630952494) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8560262142083443753096) (lf 927836089292013612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 1044938476770623496) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961448981879698046982) (lf 878296495538143256) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 133052920774802) (lf 7084324427007554584600) (lf 133052920774802) (lf 133052920774802)) (node (lf 114912858316945) (lf 7822320312737077985344) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880243) (lf 846767998940528654) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 94568939716652) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719529) (lf 774706005379743774) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973385289) (lf 116010825220108) (lf 5973385289) (lf 5973385289)) (node (lf 17249059040) (lf 6789203550022498926628) (lf 17249059040) (lf 17249059040))) (node (node (lf 125905424130181) (lf 1144026466477916236) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559289) (lf 8264961092519480180776) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564909264) (lf 134154580099188) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522871) (lf 8560118005998136262698) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3441021) (lf 1071971073140834384) (lf 40133852209157)) (node (lf 61027123585067) (lf 918839886764146752) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162573) (lf 7527136368864564609070) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 103363622584332) (lf 16846250155) (lf 16846250155))) (node (node (lf 96217938911367) (lf 89620399194136) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 9371954901322555981888) (lf 942163) (lf 942163)) (node (lf 2023543) (lf 1153035863346249742) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 95668451344430) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 819742001653530654) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 950360686377500692) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 1098981674178215972) (lf 3211529) (lf 3211529))) (node (node (lf 6715398561535624495238) (lf 139648916504696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 8265060171711282511912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 140751650029648) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1153035865225297962) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 8707800049377184710706) (lf 1138823)) (node (lf 12416524455) (lf 900806796556959774) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 7084369473998944649260) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1153002877594271752) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 92369916657704) (lf 1153035866970128452) (lf 110512261177481)) (node (lf 105015105872015) (lf 116557897203796) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 954858786567913518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 103366038798348) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 7822338305145354944536) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 8265096220299510841420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496542763149099064) (lf 8707691946493453205524) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228112399) (lf 918839882200670272) (lf 4228112399) (lf 4228112399)) (node (lf 69823216607263) (lf 7822347315643144585246) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 950373881993625642) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 846777896155938854) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 7674728341350577111096) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 92368641392680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 7600959372857044434988) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 7010564463514253410312) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 116561319952468) (lf 1153055658985029712) (lf 13624500363)) (node (lf 105564794618000) (lf 6420223625954293252120) (lf 105564794618000) (lf 105564794618000)) (node (lf 44535523156041) (lf 7822338321638029361206) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976913) (lf 17181409292) (lf 7449976913) (lf 7449976913))) (node (node (lf 3691192343) (lf 107213658980392) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 7379454321087469649950) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 950340894362599432) (lf 1728711) (lf 1728711)) (node (lf 141304358985919) (lf 846768000416923684) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 319523) (lf 1008916278633300040) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 774711502937882664) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 950367285863284792) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 1153049059096592422) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 1044939579771912254) (lf 9597689991)) (node (lf 130303739125925) (lf 1008901983707070510) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 9371900847131911159852) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 7674701293364533772296) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105864873598982) (lf 878301993096364056) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7852204083) (lf 7822194189957278826520) (lf 7852204083) (lf 7852204083)) (node (lf 123709085556937) (lf 7600977398250670227520) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306159701) (lf 1153014972625010702) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3825410057) (lf 819750800632234030) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897448) (lf 7379481342685233922078) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120967257) (lf 116011630624780) (lf 8120967257) (lf 8120967257)) (node (lf 141304291655872) (lf 1153019372147982372) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1026913085091496068) (lf 113260637388878) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 614467) (lf 7527136365566029725736) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 17181696188) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 855787294702420010) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152082650513412) (lf 3359103) (lf 1071984267280367720) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 105562780926016) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 7527172397661583638574) (lf 114912724082885) (lf 114912724082885)) (node (lf 893035) (lf 140747420631052) (lf 893035) (lf 893035))) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855654) (lf 8264961083723387158552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 918844283200045128) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 1153052356020912142) (lf 8121147447) (lf 8121147447))) (node (node (lf 221195) (lf 878307492667850806) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 7600923336363444011038) (lf 8523358271) (lf 8523358271)) (node (lf 614427) (lf 950352990869733412) (lf 614427) (lf 614427)) (node (lf 3326217) (lf 1153025969217847332) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707295297670) (lf 774702708455473176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 9371873823335123632168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 140753326932051) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 1153051258388316202) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1153052358436831282) (lf 1204363)) (node (lf 11342749833) (lf 1008893187614048286) (lf 11342749833) (lf 11342749833)) (node (lf 48933166948361) (lf 7822239236948668891180) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 8560027915313891016712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454313395251101828) (lf 100066498052150) (lf 8781713136357328388164) (lf 7379454313395251101828)) (node (lf 11745468585) (lf 139647641436280) (lf 11745468585) (lf 11745468585)) (node (lf 131405666967751) (lf 1144009971320422446) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 882806686598234124) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5704425477) (lf 1144021518340046878) (lf 5704425477) (lf 5704425477)) (node (lf 9076626847213796245654) (lf 7822347312344609701912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 9371954907919625748556) (lf 729111) (lf 729111)) (node (lf 208914994790492) (lf 882808890990297108) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691307167) (lf 9371900839435329765406) (lf 106115691307167) (lf 106115691307167)) (node (lf 761941) (lf 1098994318964588586) (lf 761941) (lf 761941)) (node (lf 3178789) (lf 9002839861568947552294) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 1153029269094957112) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 864785696119324716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668971721) (lf 9371846803936382615596) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032777) (lf 7674674271766769500168) (lf 8121032777) (lf 8121032777))) (node (node (lf 9887797121270128132100) (lf 9664659523) (lf 9003083092232709718120) (lf 9887797121270128132100)) (node (lf 450611) (lf 7527028270378879615000) (lf 450611) (lf 450611)) (node (lf 5436465225) (lf 927841586850152502) (lf 5436465225) (lf 5436465225)) (node (lf 202317522370664) (lf 140751447654412) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10268893319) (lf 864785697394393132) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 6420241643651337650206) (lf 8120705081) (lf 8120705081)) (node (lf 2023647) (lf 950363984107126792) (lf 2023647) (lf 2023647)) (node (lf 140204578889919) (lf 8781397866791225835556) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1400995) (lf 1144024269602144328) (lf 1400995) (lf 1400995)) (node (lf 12953575613) (lf 7822203205952626606120) (lf 12953575613) (lf 12953575613)) (node (lf 1843297) (lf 1062965522885083192) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 6789203553321033809962) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3473785) (lf 140750240579646) (lf 10134610055)) (node (lf 15906349229) (lf 900819990696493110) (lf 15906349229) (lf 15906349229)) (node (lf 8634004080183119200394) (lf 7084369475098456277038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 900827138058944536) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825508373) (lf 6715398552731947221016) (lf 3825508373) (lf 3825508373)) (node (lf 1008921229322191048) (lf 9371864829330008408128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121131093) (lf 1044938477173276686) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 900815593925050414) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532782744) (lf 783713204634501150) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120901657) (lf 134154579509260) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 9002839860469435924516) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 1008922877850550356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 7527172394363048755240) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1098994320306765886) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 1062952877561839658) (lf 3408193) (lf 3408193)))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 1099008064067895404) (lf 84122371432583)) (node (lf 11745452175) (lf 954873081829687368) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323589) (lf 900815591039369262) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 855774093314916364) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574514024582) (lf 878297595452440606) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101717107957927) (lf 7527136356769936703512) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 927851482454802504) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 1153011674492731412) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 927841589735833654) (lf 10671579283) (lf 10671579283)) (node (lf 35738356146207) (lf 9371810767442782191646) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 1098994318561935396) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 1153049058962374692) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241189) (lf 900803498022076440) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1008898683561574440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 140753863868499) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 7010591508201761865778) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 1062952878098710578) (lf 90119)) (node (lf 57728185999397) (lf 83572548370456) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217785703672605851654) (lf 7379481350381815316524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 882780298318807048) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 83572547936280) (lf 1153035866567475262) (lf 110512261111943)) (node (lf 12819226767) (lf 954875280852942924) (lf 12819226767) (lf 12819226767)) (node (lf 1062970472298815690) (lf 918829989548884014) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307833233580) (lf 140748628738060) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114358941237384) (lf 900827138461597726) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802505339063) (lf 9371810764144247308312) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 1008916275747618888) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280365750) (lf 6789203541226405904404) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14765211796) (lf 1008913531129298998) (lf 14765211796) (lf 14765211796)) (node (lf 8523341879) (lf 900806794946347038) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 950373881725190182) (lf 2056403) (lf 2056403)) (node (lf 3293455) (lf 846770199574429734) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 1062952878501363768) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 819747500822282280) (lf 12416524425) (lf 12416524425)) (node (lf 99135754527527676485877768) (lf 7527136367765052981292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1153012773199069192) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 107215269789760) (lf 8707908152260916215888) (lf 2885787659)) (node (lf 12953444497) (lf 7379409281792660979736) (lf 12953444497) (lf 12953444497)) (node (lf 131405532684431) (lf 864791192066850870) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 104466221613068) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268876933) (lf 878301994170105896) (lf 10268876933) (lf 10268876933)) (node (lf 3825655849) (lf 9371900836136794882072) (lf 3825655849) (lf 3825655849)) (node (lf 974871) (lf 9371954909019137376334) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 1153025968144105492) (lf 2089087) (lf 2089087))) (node (node (lf 6509813785) (lf 1144019869408149568) (lf 6509813785) (lf 6509813785)) (node (lf 140200551833759) (lf 6715389554328785485864) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 950367285460631602) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 1062952877293404198) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 9003056044246666379320) (lf 13221666949)) (node (lf 59926403964965) (lf 94567664648236) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 9371864818334892130348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 855787292420718600) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43432789794827) (lf 734173610880778264) (lf 1153055660998295662) (lf 43432789794827)) (node (lf 100067571941522) (lf 9371702677753190219800) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510223433) (lf 9371954895824997842998) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 140753863868428) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 954870334929666092) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023593) (lf 7600833264370896437278) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 116008409006092) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445881518900173848766) (lf 7010528450110397169700) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274378863047984037892) (lf 1008918479804039244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 7379517376979811090472) (lf 12953559225) (lf 12953559225)) (node (lf 1013431976714764496) (lf 127557510332520) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 1153019372550635562) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 140750643232836) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 100065222787126) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 8264961095818015064110) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 1153049057083326472) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198713999) (lf 954870333587488792) (lf 113811198713999) (lf 113811198713999)) (node (lf 1387172460663029780) (lf 8264925054926368129048) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1728595) (lf 954868682172563520) (lf 1728595) (lf 1728595)) (node (lf 134706416615636) (lf 1153025967741452302) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972861642219094152) (lf 954870335063883822) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 172627486654490) (lf 7600878300367170224158) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101272217) (lf 140751649488910) (lf 15101272217) (lf 15101272217)) (node (lf 3482023) (lf 1044938478649671716) (lf 3482023) (lf 3482023))) (node (node (lf 100616656707719) (lf 123158389522528) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 9371846801737359360040) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1062965524495695952) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 1153025969620500522) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 9002866889763781591090) (lf 1204357)) (node (lf 101716168335525) (lf 783713206245113886) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 8264925065921484406828) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 7674485120582419595272) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 86871082819614) (lf 1153052359242137662) (lf 110511187370117)) (node (lf 96218744414351) (lf 1008919575893114958) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 927837188803641390) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307430383788) (lf 855777391849848844) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013707411) (lf 954852741804097566) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 8265042148516679974936) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 8265069198701746569292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466033208) (lf 9002812830075578630164) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14765490324) (lf 900827140743299136) (lf 14765490324) (lf 14765490324)) (node (lf 34638307647519) (lf 8265060166213724373022) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 116011094589482) (lf 2056347) (lf 2056347)) (node (lf 3359007) (lf 8560090982201348735014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 8560145035292481929272) (lf 2483101701)) (node (lf 3154485291) (lf 927833891879370792) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 864785694508711980) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1153014972222357512) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 112163273441356) (lf 9003074071839315427408) (lf 11476787339)) (node (lf 12953395345) (lf 711652312061558808) (lf 12953395345) (lf 12953395345)) (node (lf 8781650092566125265038) (lf 7822320307239519846454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696787118) (lf 129754989428748) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 954846693886673028) (lf 900827139132686376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 6346436652957855711262) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 1144030862041350228) (lf 1777863) (lf 1777863)) (node (lf 14093884494345342271550) (lf 1153051256911921172) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 158336117096472) (lf 927851485340483656) (lf 158336117096472) (lf 158336117096472)) (node (lf 1144019871287656606) (lf 7600833269868454576168) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778319) (lf 140751649783858) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 1153025969352065062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1153052358839484472) (lf 2617319431)) (node (lf 11611234469) (lf 900815592649981998) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 9371873825534146887724) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1062952875280138248) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593097067773902854) (lf 783715955561054232) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1089971177395601554) (lf 7379472332187444281368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 1153012773601722382) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677893641) (lf 107213927415852) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 9371720695450234617886) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901717) (lf 14161510412) (lf 8120901717) (lf 8120901717)) (node (lf 17249059008) (lf 846774597486788644) (lf 17249059008) (lf 17249059008))) (node (node (lf 774711505958748292) (lf 1144026468625399884) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1153027620231151800) (lf 819747499211669544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 17181409363) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 8707691958588081111082) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926082057) (lf 3473789) (lf 1098992670905106512) (lf 40134926082057)) (node (lf 61026049810447) (lf 927847086018904128) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 828743699054886924) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 83570937323544) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772796967) (lf 7379517368183718068248) (lf 31339772796967) (lf 31339772796967)) (node (lf 679955) (lf 7600977402648716738632) (lf 679955) (lf 679955)) (node (lf 8121147507) (lf 9003056021156922195982) (lf 8121147507) (lf 8121147507))) (node (node (lf 972878684850651272) (lf 107214061633582) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 9371765731446508404766) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 950367283447365652) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 140750106165284) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707362447522) (lf 139651063988344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377215173) (lf 918826691014000680) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1071984262045827155) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 8781695107665167712298) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 9003056040948131495986) (lf 1204359)) (node (lf 11342766217) (lf 918821195066474526) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 7379517379178834346028) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 846766899026231304) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261243017) (lf 92368640958504) (lf 8707908145663846449220) (lf 110512261243017)) (node (lf 131404458746023) (lf 1144030863249358932) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 9371900848231422787630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 1062947375842476044) (lf 8523735119) (lf 8523735119))) (node (node (lf 46730922074131) (lf 89620801847326) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 954875279242330188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816755) (lf 9002839851673342902292) (lf 17114816755) (lf 17114816755))) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691372719) (lf 927828392710619166) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321741) (lf 1044951123436044330) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 7010591501604692099110) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 8560172056890246201400) (lf 4630618117)) (node (lf 129204361715851) (lf 1144006673993547816) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 7674647250169005228040) (lf 1908841) (lf 1908841))) (node (node (lf 909820593553129611) (lf 123156242235488) (lf 8781713156148537688168) (lf 909820593553129611)) (node (lf 105564794585232) (lf 6715371531134182948888) (lf 105564794585232) (lf 105564794585232)) (node (lf 53331750412365) (lf 8265060179407863906358) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 1062953972912341004) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691241495) (lf 783720904101576748) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136281) (lf 7527028273677414498334) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 950352988990685192) (lf 2023635) (lf 2023635)) (node (lf 141304358953199) (lf 7010510435711887654948) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 352291) (lf 1008916280780783688) (lf 352291) (lf 352291)) (node (lf 4362592313) (lf 9371720700947792756776) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 1044936275599712312) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 1153051258119880742) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 1062953978281427006) (lf 10134560903)) (node (lf 130304812884139) (lf 95667176276014) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 1008900882584829996) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1153025967338799112) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 864780748853870616) (lf 87420906365067) (lf 87420906365067)) (node (lf 3422855189) (lf 8264916047727113371672) (lf 3422855189) (lf 3422855189)) (node (lf 114912724066449) (lf 7822338327135587500096) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121131123) (lf 8560117990604973473806) (lf 8121131123) (lf 8121131123))) (node (node (lf 84628054252196339615170568) (lf 878301994572759086) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532897432) (lf 7527055295275178770462) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288921) (lf 116012436029452) (lf 6510288921) (lf 6510288921)) (node (lf 17248813248) (lf 846777896021721124) (lf 17248813248) (lf 17248813248))) (node (node (lf 1026915284114751620) (lf 113262784872526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 950367286265937982) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 882808892466692138) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 1099005865044639848) (lf 79791760605869319544422404)) (node (lf 61027123585039) (lf 1144019868133081152) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323595) (lf 7600959373956556062766) (lf 130306155323595) (lf 130306155323595)) (node (lf 893029) (lf 801730896981164044) (lf 893029) (lf 893029))) (node (node (lf 7600842263877932630150) (lf 756694358199435294) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 819738703118647320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 9371864833728054919240) (lf 1728659) (lf 1728659)) (node (lf 7986896951) (lf 6567779561946705330196) (lf 7986896951) (lf 7986896951))) (node (node (lf 1302683) (lf 900819991971561526) (lf 1302683) (lf 1302683)) (node (lf 35738356211759) (lf 7822284265248361283614) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765570287955020955674) (lf 950357388916310052) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178765) (lf 1153029267752779812) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 783709907710230552) (lf 1384489) (lf 1384489)) (node (lf 125907840311429) (lf 8265096200508301541416) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 140753327775852) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 1153052357899960362) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1153055656971763762) (lf 1335435)) (node (lf 15637749925) (lf 86871083253790) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 8264961094718503436332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 100065222352950) (lf 9003074065242245660740) (lf 7379454317793297612932)) (node (lf 12953444525) (lf 6198817661073102192664) (lf 12953444525) (lf 12953444525)) (node (lf 114912858267791) (lf 7379562420672666271798) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 1044936275599491084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981044251920580612) (lf 774711505823563816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 8265069170114444247064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 1144026463994839116) (lf 680007) (lf 680007)) (node (lf 25502318700) (lf 1062952876085444628) (lf 25502318700) (lf 25502318700))) (node (node (lf 999903581552459918) (lf 1008911880586788928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117039) (lf 1008893186003435550) (lf 140200686117039) (lf 140200686117039)) (node (lf 761933) (lf 140751649718314) (lf 761933) (lf 761933)) (node (lf 3195173) (lf 1153022670817132582) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 8560226100085774745656) (lf 10000343173)) (node (lf 1053936882281627786) (lf 900814493138354220) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 7600977387255553949740) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032745) (lf 8560117987306438590472) (lf 8121032745) (lf 8121032745))) (node (node (lf 1207006484530044938) (lf 13087408248) (lf 1153055660595642472) (lf 1207006484530044938)) (node (lf 3691405331) (lf 7600815246673852039192) (lf 3691405331) (lf 3691405331)) (node (lf 6510223439) (lf 8265096208204882935862) (lf 6510223439) (lf 6510223439)) (node (lf 202317522370640) (lf 1099005860212703244) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12282175639) (lf 878307491996762156) (lf 12282175639) (lf 12282175639)) (node (lf 3825541145) (lf 6715389548831227346974) (lf 3825541145) (lf 3825541145)) (node (lf 1826967) (lf 950373879711924232) (lf 1826967) (lf 1826967)) (node (lf 140204578824383) (lf 1153012775078117412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1466531) (lf 927853686511222860) (lf 1466531) (lf 1466531)) (node (lf 141300197744829) (lf 8264925063722461151272) (lf 141300197744829) (lf 141300197744829)) (node (lf 12986944728738600517712) (lf 1098994319904112696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391797) (lf 846774597889441834) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 936856487249707076) (lf 11208351879)) (node (lf 130304812884133) (lf 918834389206007862) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 7379517380278345973806) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 918823944382414872) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852204069) (lf 7084333434206809341976) (lf 7852204069) (lf 7852204069)) (node (lf 941365585509941392) (lf 7822347334334842257472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 1062952875682791438) (lf 958549) (lf 958549))) (node (node (lf 119307280490633) (lf 900827139535339566) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228276267) (lf 9371729702649489375262) (lf 4228276267) (lf 4228276267)) (node (lf 15101272277) (lf 17181597708) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 1153022670682914852) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 116559172272212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 7600959370658021179432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 950373883738456132) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 1071960076816597034) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 140753327587436) (lf 92918464454791)) (node (lf 16040452267) (lf 1008916277358231624) (lf 16040452267) (lf 16040452267)) (node (lf 130306960629957) (lf 9371846805035894243374) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 882795691481792524) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956873) (lf 819744752982736926) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957911) (lf 7600923333064909127704) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 9371873840927309676616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 6567806583544469602324) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 927848737836482614) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956079) (lf 7527172388865490616350) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 140751649669156) (lf 2056413) (lf 2056413)) (node (lf 3326221) (lf 9003074047650059616292) (lf 3326221) (lf 3326221))) (node (node (lf 31338833174537) (lf 918817896531591192) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 9371954888128416448552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 140753864646772) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 8707691962986127622194) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 1071960077353467954) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1143997877900525592) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893181639) (lf 7527055302971760164908) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 936823494652559368) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 107212585435160) (lf 9003056047545201262654) (lf 84122371432581)) (node (lf 16040583343) (lf 1008918476381487180) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097464516) (lf 9371864819434403758126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 801734195516096524) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 918823944785068062) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 7527172385566955733016) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 9371954905720602493000) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077753) (lf 846774596413046804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120958896783508) (lf 100066497855542) (lf 120958896783508) (lf 120958896783508)) (node (lf 4228243487) (lf 9371846796239801221150) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 140751649685542) (lf 1728667) (lf 1728667)) (node (lf 3227925) (lf 1153014974235623462) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1071960077756121144) (lf 1089541)) (node (lf 15637881001) (lf 864783497096069160) (lf 15637881001) (lf 15637881001)) (node (lf 99135754527527676485861384) (lf 7600923344060025405484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 6789167505832317108232) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 109960827043907) (lf 8781695128555888640080) (lf 2885804043)) (node (lf 12953428137) (lf 7526983234382605828120) (lf 12953428137) (lf 12953428137)) (node (lf 8781650092566125297862) (lf 9371810780636921724982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 107764756545548) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295441557) (lf 878307491728326696) (lf 14295441557) (lf 14295441557)) (node (lf 3825655833) (lf 1008889887468552216) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038938879508502) (lf 1144027563506466894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1720444884563640414) (lf 9003056024455457079316) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6510092319) (lf 1144021520621748288) (lf 6510092319) (lf 6510092319)) (node (lf 140200551768223) (lf 7084324435803647606824) (lf 140200551768223) (lf 140200551768223)) (node (lf 1810645) (lf 1044951123972915250) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 1071960076548161574) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 1153049060304551992) (lf 13221798021)) (node (lf 59926403964941) (lf 1144008873016803372) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 7822347323339725979692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 882808890184990728) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789794823) (lf 878288798956634136) (lf 43432789794823) (lf 43432789794823)) (node (lf 133053122240674) (lf 6420241640352802766872) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912858317001) (lf 7527172407557188288576) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846332147) (lf 846766899428884494) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 7822194193255813709854) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 116009885581324) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 9002776810074652622884) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 95119098552453) (lf 112161125761100) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 7527091329569755938856) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 129756533588076) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 846777896424374314) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1044949475376562256) (lf 1122313)) (node (lf 61026049810471) (lf 1144014370574942262) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 819750797746552878) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1153051256106614792) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 1008913529116033048) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716797751540088852) (lf 783709906099617816) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 696403) (lf 9371900858127027437632) (lf 696403) (lf 696403)) (node (lf 134706416615636) (lf 1153029266276384782) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850667668) (lf 1008901984982138926) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 7822239229252087496734) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 950350790772703252) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 1062952877159186468) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 1144037461594194016) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 7600977385056530694184) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 1062972121565462608) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 1153029268155433002) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1153025970157371442) (lf 1335429)) (node (lf 92919941079177) (lf 819742003264143390) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 783720901215895596) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 846758102933078024) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001391241) (lf 107212988088350) (lf 1153055657777070142) (lf 92919001391241)) (node (lf 105015105904783) (lf 113259362320462) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 9371873826633658515502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 140748897206284) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322675) (lf 900803496411463704) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 927853681478058060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643491687329514818043960) (lf 1153019371074240532) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1302559) (lf 918839882200645667) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 918821193455861790) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 950363986388828202) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 9002812839971183280166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 9002866893062316474424) (lf 4630585349)) (node (lf 25841543503883) (lf 954855489643642920) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912455614601) (lf 9371810775139363586092) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 6789203534629336137736) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 113259361976387) (lf 1153051260938453072) (lf 13624270987)) (node (lf 105564794618024) (lf 9371657641756916432920) (lf 105564794618024) (lf 105564794618024)) (node (lf 8781650092016033906830) (lf 8265042165009354391606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712428351662) (lf 130854501072908) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1237015) (lf 927848736896958504) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 6420223629252828135454) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 1144037459111116896) (lf 2023641) (lf 2023641)) (node (lf 141304358985975) (lf 1153055654958497812) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 158336117375006) (lf 927851487487967304) (lf 158336117375006) (lf 158336117375006)) (node (lf 1144019871287591070) (lf 7822194198753371848744) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1040479) (lf 140752455090226) (lf 1040479) (lf 1040479)) (node (lf 3162411) (lf 1153029267886997542) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3506545) (lf 1153055657374416952) (lf 2617368583)) (node (lf 12684992683) (lf 918829991159496750) (lf 12684992683) (lf 12684992683)) (node (lf 5302231115) (lf 8265096202707324796972) (lf 5302231115) (lf 5302231115)) (node (lf 128108541313192) (lf 1071960074534895624) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9961593105863866925062) (lf 878297595049787416) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825623077) (lf 7527046284777389129752) (lf 3825623077) (lf 3825623077)) (node (lf 114912858284177) (lf 900825486644019264) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 6789167509130851991566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 1144008874291871788) (lf 3825410069) (lf 3825410069)) (node (lf 101717107875993) (lf 6715398556030482104350) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385241) (lf 116011227922444) (lf 5973385241) (lf 5973385241)) (node (lf 141304291655872) (lf 8707664933691781955620) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1026915284316102818) (lf 954876383787122766) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 565315) (lf 9371765736944066543656) (lf 565315) (lf 565315)) (node (lf 876647) (lf 17181597884) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 9002839863767970807850) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 3506557) (lf 140751448539216) (lf 9740061028098481635332)) (node (lf 34637770711055) (lf 954868683783176256) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 864786794020339758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 103364025286668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113811198828687) (lf 107212585238552) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638441930791) (lf 7527091320773662916632) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 7822338331533634011208) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 1153049057485979662) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1144009973803499566) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 7379562407478526738462) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 1044951121959649300) (lf 761883) (lf 761883)) (node (lf 3260681) (lf 8560145024297365651492) (lf 3260681) (lf 3260681))) (node (node (lf 8486285992611741450374) (lf 711652313672171544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 9371864816135868874792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1099005866588143720) (lf 1597603) (lf 1597603)) (node (lf 3342663) (lf 9003056036550084984874) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 9003074055346641010738) (lf 1335431)) (node (lf 15637749927) (lf 927828394321231902) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874309) (lf 7527091331768779194412) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 7231862342004387381256) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 95667175841838) (lf 9003056050843736145988) (lf 6198790635083801870468)) (node (lf 131403384938639) (lf 123154966970464) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 1008901982096457774) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523735087) (lf 140749434142732) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704425491) (lf 107212987891742) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925158) (lf 918817894920978456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729171) (lf 9371900864724097204300) (lf 729171) (lf 729171)) (node (lf 17114816747) (lf 1153022669609173012) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014032031887) (lf 927848738507571264) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 8265096195010743402526) (lf 106115691372703) (lf 106115691372703)) (node (lf 794717) (lf 1062965521945559082) (lf 794717) (lf 794717)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 8707746009480191049784) (lf 2483200005)) (node (lf 783720904639398026) (lf 783720902826508332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128107668906181) (lf 8265042159511796252716) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032807) (lf 1153019370268934152) (lf 8121032807) (lf 8121032807))) (node (node (lf 1206988890263601156) (lf 123154966773827) (lf 9003074085033454960744) (lf 1206988890263601156)) (node (lf 105564660367504) (lf 7084306412609045069848) (lf 105564660367504) (lf 105564660367504)) (node (lf 5436465229) (lf 918834387595395126) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 140750239547404) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893331) (lf 819749701120606252) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 8264898036627138740254) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 950357387037261832) (lf 1728663) (lf 1728663)) (node (lf 141304358953151) (lf 8560036937906308562980) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351843) (lf 109962102505544) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 7084333443002902364200) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 1044951124375568440) (lf 2089183) (lf 2089183)) (node (lf 3391789) (lf 1153052357631524902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 1071961177536184382) (lf 11208302727)) (node (lf 12684992677) (lf 1144009972528431150) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 7674728314962298044424) (lf 7315742795) (lf 7315742795))) (node (node (lf 96216999387275) (lf 878307490654584856) (lf 96216999387275) (lf 96216999387275)) (node (lf 7852154917) (lf 774702706844860440) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556881) (lf 8265060184905422045248) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131093) (lf 1153022669206519822) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 864786796906020910) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717040758936) (lf 7822203200455068467230) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901705) (lf 122609505796108) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 8560118002699601379364) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 1144027568137027662) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1062953972912513086) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 936852087995236394) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083657170950) (lf 3408255) (lf 140753059151976) (lf 9740205152083657170950)) (node (lf 11745452199) (lf 918844284810657864) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 7822320302841473335342) (lf 130305886871749) (lf 130305886871749)) (node (lf 893005) (lf 828752495148040204) (lf 893005) (lf 893005))) (node (node (lf 7600842271574581174410) (lf 774708756708950046) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 93696104730989123407757334) (lf 9371765728147973521432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 7822347338732888768584) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 846766899831537684) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 900827140072210486) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 8265006123018195828766) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 950360687451242532) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 1153035864822644772) (lf 3195149) (lf 3195149))) (node (node (lf 31338833174565) (lf 819738704729260056) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 954855488033030184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 140753327874156) (lf 7852597349) (lf 7852597349)) (node (lf 3457353) (lf 1153055656434892842) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 855787295641944120) (lf 1597579)) (node (lf 101716168319113) (lf 1144001176435408926) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 819749698234925100) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 846767998537875464) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 107214598701110) (lf 1153051260133146692) (lf 7379454317793767399558)) (node (lf 11745468561) (lf 6346391613663047041048) (lf 11745468561) (lf 11745468561)) (node (lf 131405666967695) (lf 7527136373262611120182) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485231) (lf 1062950674377408524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876947) (lf 878296496611885096) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 927825094175735832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974931) (lf 8265096221399022469198) (lf 974931) (lf 974931)) (node (lf 25502318684) (lf 1098981673104474132) (lf 25502318684) (lf 25502318684))) (node (node (lf 999903581552427150) (lf 1008913531800387648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117023) (lf 9371954882630858309662) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 140752455024682) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 855787294433984550) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 9002947957855609290808) (lf 11074084997)) (node (lf 1053937981793255562) (lf 918828891647868972) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035209) (lf 7822338316140471222316) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 8707691939896383438856) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797121270128132100) (lf 139648916652158) (lf 9003083094431732973676) (lf 9887797121270128132100)) (node (lf 7717969971) (lf 7822176175558769311768) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 954863184614424630) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317522337872) (lf 140753058463756) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10671546515) (lf 918841537910636588) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 7084324430306089467934) (lf 8120639529) (lf 8120639529)) (node (lf 2023623) (lf 1004417075240370184) (lf 2023623) (lf 2023623)) (node (lf 9445881521099734106334) (lf 6567806592340562624548) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 954875282128011340) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 783718702192640040) (lf 12953575609) (lf 12953575609)) (node (lf 141302345474257) (lf 140752455139384) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424565) (lf 7010564482205951082538) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 1044942878306795588) (lf 13355835527)) (node (lf 1062952877763674276) (lf 927841588460765238) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 7527091332868290822190) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846266603) (lf 8781587002582412951560) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431687) (lf 918841536568459288) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852204053) (lf 7379481339386699038744) (lf 7852204053) (lf 7852204053)) (node (lf 1008921229322190992) (lf 8265069192104676802624) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 134706416615636) (lf 1071960074937548814) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007061) (lf 918841538044854318) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228276251) (lf 7084369466302363254814) (lf 4228276251) (lf 4228276251)) (node (lf 14564368585) (lf 17181696012) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 855787294299766820) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 116561319755860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 7822320299542938452008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1062965523690389572) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 140750106214442) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110510650499207) (lf 3539327) (lf 140753461805166) (lf 110510650499207)) (node (lf 12819226791) (lf 109960827437128) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 7600977388355065577518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 140748494503948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 864780749256523806) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 7822284261949826400280) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 8265096218100487585864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 6789167512429386874900) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845205) (lf 954863187500105782) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956063) (lf 7600959365160463040542) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 140752454975524) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 1153051257985663012) (lf 3162383) (lf 3162383))) (node (node (lf 57728185999399) (lf 927825095786348568) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 1144006672785539112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 140753864745076) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 9002839868166017318962) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p39503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71601d81c4a3a3157c2d3850e8f4b16941f3850e8c6701cc3d288610ed118c631986310a89473e33486a8a39b1c043a051a183720d4c18485450c664682896c5e50bd244b28e5c85d0f1720cc3c551878c2a461a71ac62b1c33181c3244d3f9a7e38d432a82cf1c3147261208684a38f183c34251c58c1219228e1c6492383177c37051bf8bca1b828dec0b10b1d46ee13c8663047145b60de916c83570ed40c981aaa2c3198c8b051b98bca1a128dbc6071cc318ac10b86489c230f241b44d3f9a7e38ec32a8e1905b60b7470891671cc146d60de830b0c56085c13f81eca2cf06f48b351b38cba097a8d8c65b04da029c11951af850218ac10b916ea35b03c48d5c05b0a8946a608691a7837a0b128d2c0a704ca08ca8d1c59f0a21468603181eea33f04b48c6c5a7031144ee056913aa3170f3c23683e4a27709ec11d4e5fa2d21e6a729c0b51c5715ec0c44e21837a175c1644e0d8c1e1b8269fcd3f078a3922703c6090dc134fe89d81bd0caa38640d8918d05d60be417d8e531c42381c69f8e5b0bf618840fd81c50f3621843d281df03b6013c130826304e2383472f8e2a9a7f463417f82fd037a34f469f8227233e398436487590c120434372835b0b4e15848c5850ea33f06f432a8e1905c2384408682cb0bae177c1138648a33b089c326519b8c42190a89dc241227639228ccc3bf050a0ad28cbc40b0049465605280bea3270f3c27d83e2859b06f41665191837a17742f281f3059b0054166516d8026006c0f985df0599397e8b68e5e9c0f195470c80331c0d463e05180b6a31b06f416286551c32043470881bd058e1b241708e60a31710dc2a286290c9944fe304913ea313157c2a251878a161ba28c2c2fb06a5441e0229106a3071974342477790c61dda8c0c87510a545fe3d9876122691d5e3ab80068ebb1d743bb80b6a2e718948b9475b8eb6001a8bec6130d0945ee335858ea18f06dc86351798b1212120e9c1b70c1a074a8bbc1b703a545d6315864887ff0f541ff51738e721aa28b8c6250c951ebe3d788610fcd45be02e81eea2db02b4357516b8c2e073e0db81cea2d321843d25167821a1d62421c1b7008e18640e947a98c4a19223b0c7610f511e664218798894b0f5c02f84a50c5a10428b2c683229b197c330858ea28306042c741d5836e185c36481d5001a0b2289fc6c90dc144f60db913e8cab06dc8a686551c7644f48a08e10a2c71e9c3d8c8630f61453e10581b704ee458c0e885d30baa453a8b1c009001607bc2ee823aa2c309dc11c515f836e002c0ea515d836e07528add1510ee944e60db9138a2b30f54023861907f5455e1e187390ea545561ea80470c320ff28a9c1b70c1a073a8a8c8610f5d44f68a681b72279453e0f7801304751226298831c890712242bd8482a29b095c724514b87aa0ffc01285a92293115c242477b904e1dea8a3c55f1cbb169c2884e578ef21fae42887ea8eb31b241654655843206dc8a28e57228e073c0218e111c0e009c006800b079e06dc2ea85d70be6183430986171cb63974730846d09f60f943f387eb0eb21d843d288350ef2195471586c3814a091c05f46558476098413e827b04ee397c7068e210caa187c02781b30ba2078436182eb059238d28a3c219039b06dc0e65145836e011c30c81d08f3f21443cf51438cda02cc11e514185a20b7c71a8e61227f185c36482cb001a075289ec043039a075410c85d70c2e38ec73082d31c6a0434165513b878a0da289cc2c5058e00342eb81d48d1b167c2ae85c48d131a242ea868ca26f096c3425135836a013c13281dc8f1b21d43c640f98b16120207bc0f7002603e2899c6c90dc9449e89984c1224d44ce89384b714f144c61a2832f068e2ad2897c1bd225b05dc165512b8dba2a4a890d121217944a6260863b2149449e54184bb14ed4496026862103b9448e5d9863f1871448686186b12189447e6678339161d44762958529015602bc2c7511b815a198c11f476790ae21643ee4765958e046460546518ca22ccc31e8b848a47216c42e87650ece1fdc3c584250a46055288cc85b222f21343fb51158b66158c26c85c4a2272a9431d8aaca223036c88546518c7e18ec59c464f8ca2174c327510f8b6613bc2ae8544a21b16cc26484530951442e0ba8198a1df16d48774437886e10a42a24d518cd21aaa6a7cd4f1aa21512884c2cd0bca08fa225c17d00491116225852d0889441e1ea850b0c2a0ffa333c1b70c320752332c6670cca163a882c6c50dc1440e0bb8179004944062b3816aa1ff20ac87ec869102143ee0be80b4a1f321a441550f7836e06e411550f58b6e1514397858e8e7716dc2a2873b0b1d43ce247880b8ece202a878c5b5080e114c26384a8a1df101c25650ed880e16cc26684a8a1d716cc26985a10b8543a636682ca8d5f19a411f46ad8d5e1774356416d8e020eba0b1c16d0a62058a873c0b1047943963048646a1c70c8c1b690e185760bd286fc2bb05c943761e784c509860f8286dc55b066a1c3286cc6b50d6641c286bc12721ab05940b3808f06a5434e53990d1952e433e0d38a1ca19343245bc8ce9034a2c0a864d0c9173a068c59350cd82ea066a865d0cb06720c9c65250cb96060c8c57a50c98352069c55650c78086075273ec10d0591385e0d881c49c0b385c019802d1c09385e73e80291c2d) (ReplayFast.packedGroup 6 0x48cc3844ba9824e04f42b08166974f139c36b8500965b103c04d4ab1893e03da510c57f0aee480a48ec09122010b165d99249165a0b1455881a50ab62ec448e855d175e139c2cd86d7144221a440881190a0128865d99249165a0b1455881a51762496451091151752068c5d3863b123a15745d786d70b66156c42a87f30e121c4c29086ef02a62ed421287490962172248ed249165a0b1455881a5176249645109115175216cc0d18ba70b62171c2e287490962135c2688bb517562eb4922844f08061a54879884e858b49649248b2d0b620b145d9813d241e2ec42d985650b8e24745d3834d0e92059c5da8113024e48543778baf09ce15342cd891f8a02204440b88691066215443b886f0e121c9c358871a923b483c5d885b324b215942e282c5027a2ecc48e891f1442445426b8ba91756155c31d926f24d60592937cbb30226049c5d7833b0db6139c2cc87130a0249b687e8854a41f0b1492c9249165a247448f81a7174e28841a6920f02c649ae043807b24d3440c0c2520fa41e2eca933c08700f60092907c127175e1b6c2c98813241d49669248b2d0b622ecc2c885a30b4e16a45d88baf1756154c0d284e70dae2ac492c856717520f7425f84fd21fe16f292cd249165a168c5d881a7174e0b140d28ab1069a04f45108bb30b4e2ebc36b85530b522eac2c885b102ce05ac907809110222ea443484bf105616f2924c2c5176616e40ba923d028a066c5d3836b074a2ed42d786ef0e5221cc43a885324b22ec42d192671562156c1a38a210e1a44545d492490d1a1b5c5d75267a4b22ec42d185b9058a051448e891f0aca17149308a20a4cb0cec1db526386764932930c5b902ea066488880d501fe47bc0b252598b720b140a2817503360dac1d28bb50b5e2ecc377923d174e1ca443988751052066448e891f03522ac4510911101aa038c8f78bad030a2ecc2a985910b5216f425a8baaa28f1bbc8f04ba582e21f225d1c4ef228d1f3e2b381668f930bd43e3c3630f8e139643487ce858b2e8c5d885a30b660b1459684e517662e9437987c91562156c51091151752496486d885310aa21d44348873102247cc5da87490b92171c26b855d17562ebc2ce922b89ce0f7427e47c997462ec42d185b3174a0b14596813509ca2ecc2b285c70e922ed41c891f310f221643e490e097472e941628b2d026a2ecc379855306521b6415d83830e1a460417a47c590ea1f12162cba5176613949158bb5244204e455883350b7205d41cf819d027e247451080e117460d5c162838124bf0aec7fd522ba4562ec4272925715622ecc5d286f324b2436c92ec85324b721d44399230a4b31b645d952578b4605d42dc81390aca43342e39255877a0622915c5af02ea2ecc5d286f324aa2ac4510922b0e5221cc43a88530db2436a915c5b9245549562cb8bb30b5e16e45d286f3027243341b5872910e621d443292538db21c7a8fac5a723e949463869181a3021f12900d20102c5492e8fc8852903721d440d85269cbb1bec37f85f0906316dc910839f0a861d023fbc4ef1cb91f8e3f287e289cb2e945d98ba7065e1bcc4188b2d0b6204d40d181a7156228845d885650b66168c2e29115096213445d48bad0aae18ec201871110a6216c43a884d10361fdc293842109ce13941ed8baf024e143a418cba517662e9c19788311762492c510521597661b4436b9214a49f21ec404c84d1011492e2d181750b722ecc5d286f3222a2ea42ab92490d1a17145d785310aca139c8858ab101c604cc5d685ad0806149c40d887510a61b5c86d52499766155c2dc84b109a2135c5d68bab0c7616b4201844f0e22214c43a88030922123c06186990d2a06749248ba2906316e45d28bb3174e0cbc379891d123e16ac2a981a91562288409c9111221603540718bad249615842b38baf1752164c25c85bd106220cc42e924d8dae1c32925d1ef06a6059a924c3a71769491e36c870ca1c31bcc19490e0a48b2ecc25884d709b213445d58ba9175a19dc31d86950d71490e31d90b8a48318ec33b9070a47f155c31d8710a41316bc1c99208a47b05d4902523b8aa213142de52398c56192a90acbaf09de485291bd103031148d60738024a467148421252318b5e1bdc1c28728a34713bc8d1522f8b42135c2e2522d81fe05aa915c36b071e06740708ba2a4530bd4913c8590f91489633b90c2a3af475c43952238b6e0e7c3a0858d033548862db839f21991c5638b87150be1487e07184a88a2313bc288450d87ce143290ec5a90996114c240521b8c0e1a1290cc4ef0a19485e4198830a42b049c28840a18286102c2a2409f813e002405052138c4a4846303864aa41f044c0938baf09ce1524280520d8d3e1a8c2f8520b8576400a904c6970e55481e19382f4a40b16e41cb9203828a066a900c07b010e440a8ffc175031144460a19110a3fb05f406a81988f971f943e551dda3ba20428fdc663047547e643a8872a3ef16bc37b83790e5147d60938186a3e716bc37b83910e5147c637b837923c147be092811f004947b62038448a3d721a4433481390261c7c42c886aa3d3109c8f3c81123cb21a43f951e390b2204a8f0c5af0e3e1ca48efc86723bb21a443b51db8272059a87cd0f910cd1e4e4198792a3b320c4419885ca3af21d43ec51d5827a1c0418c468d8b661a328e9c17d0335)) (q (ReplayFast.packedGroup 6 0x199e0238666a55f148421052a18c761c4a922c44f091d46ee02283faa34b1a5c1c7872ca31719c4242516183c60c528a5c695091d44de0038778a24b1e843bd80c0a21300f4020850ea1af051c708c0590a8921d6338871a828305040124869896e19dc237848f10061fea431c045229521862b092ae90b3158486b48578b2e4a82291c5590a45214637b9244909b06f488448418646437a0e2c605038902862dc80a0907306e48b04837837646ea41ac1b3234920ce2fe918a904f096c70848258cbe44da3f2c201224907660d981d883bb06cc0ee41e1836607820edc1b303b508ce0da823287c30f3c1f043e3879e0f8a1efc3cf07bd0f961e783e48a07139c28144918b5a1242280c4e70a0113f627384fc8b7b16ac2de47298b5e1ca20cac5b103291cae2d7872a8e4f16bc39344958b5a1252247c5ad091d124e2d684928fab1f943ea47c38fca1f0a2bac8330ae91d7e419875e8ff320cc3fc400790a2001a3c3c8510f0d1db6428876c903f218c40f475b90c61d6a3f4c8630fd11e76431879c8fff21343ff452790b2149a40ec85910ad1efe42c87be8fdf21a43f747fd90d21ff23dec8690f791ede43487b68faf21d440e47cd90ea1f32202c7d70809208e3eb88408fdb1f5c3f64785904e1e123b8c8270ee1174643085d08eaf21843ab477f90c21dfa2e8c8350ba1208641c85d0903f20dc2e84575904a15d240ec8210ae91fbe41185748a4f2074293475f903e149a202c7ef0809001e3af8006a5bf18840efc1b303bd48ee2d5923aa58b08e42f2823700360b2a952c6c9021e0bf4164450d8abe1694286529182ea4a0e09c819a8e5b16bc39650db8de6436a917c5b3245d49fe2b39290a3a716e48e951d189de47428d8c1b5236144ee0dd913aa2df06e48b751118b724442885c5b92215446e0dd911a8eb306f43ac50e9837a43a2357c1bb0d5d0fde1ea83f687fb0f541fe46cf89e61b3a873c1bb21cd07460db81d083e306e40f841f3837207ca11bc1bb046d17262d985c88b8b16cc2e245c38b66170a0f7c1b903dd07b60dc81ec83d706e40f5451589de1452287c4ef0a1d144e277851288b70f6422d43f987aa0fe21fdc3d507f512a62da84a88b9716cc2e5441187ae104211fc1bb047d08e60dd8238847b06ec11e423b837608ea255c5b50955129e2da84a6895b16d425644af8b6a12ba3a3c5b70e8d1cfe2db873e8e8716dc3a142cb837a0b2a164c1bd05910b1e0de82c69cfb06f473e419f8b72067a0ccc5b90331066e2dc819a8e8316dc3a047458b6e1d1293dc563254946be0dc91aea28706ec8a1514f849a453a875c56321d5420e01291ef026e0592617cc2f2589396e2d185c78b66158c2e34c2f959630bc51d8c2d058a18f42d185b3127a171c88a85c90aba308c32784d7185201b47328c2507ba396c84c4c2f985e28ea774c6d90e2530be61682c50c7a2b2c1a485a3222a308c327806d25be14b429885c1185e0d6481e8e3d098212ec07e927e9cb701041fc40f981f24b42617c5a3222a308c2d98c2f098212ec6128c27221a03941574c2f9cb60abc07e8ee922162cfc0c9908307464a0c61784ad24f6429a96fcacb058a168c88a864f185a18f41a485b3245e3094344867706b6410296ec041090103ce0298097001603ca96dc11303094b660ba92d7828a0e840d0c5b9034143362dc90cca5ab10242a252d382264b462d48184a50f12f49439278a59f005409652cd88a61212965c1a5167d4b268fe8024833b16e40ce52c586b64b12963d24b0e194afe2db92bea58b0b145658c2d069230ac962874f0b2e16dc36c81a5167e05d495086f3182605141d2819a94430e9451052c5858a30b41a485550b56165c31e90470db2413c389860910ae192442c85dd0c4a20b4342904d0b7a1acc82552c38c121b7c960c5df0c914afe0a283a521994af62cb86ef25414aee2d3812b03094ae62928154a56f150c0b352b58cee4092959c5b5080e1512958c2df05c23d52957c16702d6048493351fd8b7247f2952c5b3254920064198800a55b205c43751e5a3ca1ff2955c60d0c954aa68f384209023204429288690f120552953c0d501b60092952c5a109a61712951c445088618243148648a543154c433529f8c821c4a94ec3170e3d4a6e2d9874d0b8d4a662d09297899211fa433c8670e3d4a5642a8708a5271d9c1db51d7a3ae0eda3fac8590fe94a4609c809102c94a3e2598c40a51b1c44429887390ea16bc4398728a43f16e420384cf243d4a2e19992898de61c42943c0e3184d47362dc83a5239913fe27384fea50b16cc2e35283850e0aba940c403084949fe613910d184949f6360885710b2212293dc695184d49e626184c5097a309461190f1184d1d8e00388270ec549de1048e1ca4eb1bac3798545027a304a939c16324e30594937c13d06a549ae221854102c93e2e38886951f16216a40bc833102d49662d985650b8d492602f80f4900721d440151fb837647ea922c38f241d48ce8fc88448a1b13bc28647a589de1e927c5c6bf109721344254f359f163eac16b8f34a42b18f4388520f83ae0bda433c70d062f0c5c4335203a4a643ce8f587da976b49b43864bb38a8214fc18c4bb188a6163a5d7c63b0841247e2cd891e975b472c386431790d2215218ac3150a860c5a48fc6ef09ce153436b891e9757) (q (ReplayFast.packedGroup 6 0x16f29fbc6ef0de62bda9fac6ef0de633129f9ca05143a069454b53cb8b520622914c32123524f2c91493ed8dba166c2a793eca7971b8c9e553f1a4524fbe2cd86dd27db204c99953cb96461b749e547cb8f9621fa9f5c54d0dae4fa62cd9342a7cf437c91891f90f751f0e9f28b2519821b6486d90df0f86217a9f2c54d27c71b5c9f0c59b27bf14049eed1e327b721ac92953d9a1be14049ebc8170f814f561c290e0a7a74a141dc853103354f4692e90daa79f48a459153cd8b1a0612914ccbf1a5a48c41c2813305761bdc9148878a7972cac57a838505764f2680683b920114f1e2c6857d03094f169639230a78702541a7813d22010fbe1f7812b23a14ed69da8440a78321cc41453bf801602623ffc54b0ffd1cb634b872ca77b02b401253bb893e13828bec66322f94ee63c88494a76f0b441b153b580820ffa9d9c3d90b1d4d1e36c9346a76313f49d7c3db09014eb636e871ea757150c0d053a987124caa9d3c39d0e814e9614b86aaa7470a0c35553a1869218f4389539f872a07ba9cec7ed0f454d062b28c2495971a8434e85f0947718441fd470f8de60ca4387493b959628ec093893a985b05f4074819898531bbc22784030d2a493a612c5a3250928ee51d8c25185224ec0898c2ca67b4d042804c2d8dba166499e85010a9a30b29cdc8650e354cf633b9340927724ec2d1933ca73349b43845383903a1fd42938711084a04bc1909382947724ec5658565245e28ea3afc75f10b94e5e09a91f3272b1bdc9c9c52710f14e4616e8e7ea71f1b6484050e58c124704872538d86c64e2e3ea8870a713115c24353878d8e1b8249dc93b1596049c2d3933ca70b0ca4386538380ce05aa9c0c407094d4dfe09e816aa6fb02049bdc13b02c94de631e833f0e254dde40e87f5255d4dd61488d50a6e702440b1537182e24dbe22787d6a6db14bc2a18164a69f162c2424c2b8c2a0ff2611c403248924ee49d8c2b18464d3a9b3c0df0049309e02283fc9847044c6118c290b26152456593670a0243f441585bd096212e425f8a3b184e3094092936b8b524874229936987fa184424253678dba30a29b2c1a126c7039c0758024a6bb1904945534f9276308c6158c290b2615249a78c25097e0f742de882b21fa4d729b0c08f02c54d7e09c91fd222247ba9aec6dd09f94d6e37b872898071fd440e8c02a6b318641ff53578272442a9aac579030d4d4e2a1816aa6a32024417493b985230ac49d8a3aa69f16a499e52798276420a93ac40709bd24ee5658567012224ec93a8c2ca4c304e4930493d8cba1a1a49dcacb127624f425e92790986309c6128ee981be03648f78ee8a4eb1b5c2c98549159616f497d882d022620740b281630a6e14f42a0832124ea1c329a6c3db0da248629a5c53f095d4d261d2819aa68f0d043865345901221ec39651e987ba16648f484fea6872ed42805341a55a1c6a99fc5af02661bdc3af887d0e4d2b2e5658a3aa49f123c9278726a67b0da40c6533b81da442a99cc5a303114cde2a1819a8caf195c9735335808a0612999c59b02324bc2998c589090d4cbe38083a50e8d4c9e37793268f2320243c8532d8aaa046497d532b8d2e1caa994c5250e194c9e34a8726a64b11542f853238dde1c9a990c03d013119968f384fc89471994251845aa5130cd49445303880e12a2943c457090144362018490982701041fc4c038dae18ec5d54acba50e304c5658c250982308c59fc5a3222905060a3814095974a1c6098acb245e12c43468c290b4217242a3852d0a5249ec61185b30976309c229910d094e030c07180e5167e300c0988c2d0e9a1cc42c7816f2606203c3c6838703294c0e36b859b0a0213f40899302a59743fc27e5287959630ac609928725953ba62d4921d030a0fac8814c2f8b5249a2609cc2f182613646118c2d09ae30947748acaa63f067c0ce85430b1a1d1a774c3410ab2167433b86d90c763ba498ec855263747ac38d53198ba21dd297cc8490d811ffe1ee84ff08de1ffc40a4c13959630ac0d28b3f25f2304c61652c98f8a4382609c1750aaa24ec49e859725f616f4614882d25764bd440e812325921b6486d8c12a62f1254927872aa55316641ee92a909fd4c560ba8184a627123c35c880b9016213a8f2c42123ca11ba988c10b03314c3e2d19268a61b04fc012530b8dde1ca2984c58b095d4b26888814525914c1e298910aa5ef18541fd4c2f959630bc1a08c2ca5db030c0824c2f959630bc61692f7185e2b2c34692eca60b49b427e530387b60f7407c8c24a5ff114c25352f78d1a30a42a786d70b36140487e88550b4644549508c228dd31a6424a46e38dd2175c37152e98b461712617cc2f159624ec49e8c2b185a4ba497c92f7167e4c0c61492f525fe38ec0498c23045218ec81e53038aaa4bea97ccacb1856044c0d28b3f25ea4bb608c8c28a5d32b2c615855500ce4be461492f7167e30ac49e893b25d230942ca85bd105647ac9765301889e124297fd1110256048c0128355028a47f297ec5fb1c2d4be66158c2d1596155497c92fb8b261b5c2de90ff0a014be60a68acaa5ef069456552f582ea4bce2d38184a5e31b7428052ef8cca1aaa976cc251856165c975c6770e414ba60ba92bb22224b44082812301aa0092973c76310414b963808740a5c7182c1fd52e183c60c72957d2af0e11) (ReplayFast.packedGroup 6 0x1b741908af5015251341dc83c1210151360ba8af505760674a2a838115ce038450253e78cae0d441a58321289a330c5938d290a9e04649f3544d8cae1f041a8834b284a5134a2c8cbd0de60c840ba92d11a261674433545da66e0612a2cc6570696513465e87c7172d515e9ce83e0a89b51347dfc1190db61f043718fbea89b1b6c1a88657284a1f041a58af30de65134501945b1556515ca2c90cd01c204fc57291a707021b8c806545b95e61f1e0b887c6a8b305d40ce945782ea0c841dc81870b22219aa2ad0cd201a04fc8d3545382ea060aa28d31d0e19513e0ba8186a89b0aec579544b8ee220faa24c49f09bd51162278492a87f16243a1530d82864c328a5c4c1089e100c8a5542781c20672791c5a11e451f1e15d83830f8e4382a02c68921854fc626885c8a7a715342ab8b0aa4471d2491153c58de64f129e6c2a70d11348e691869919294ee61cd80e1033d488e99b92850a5e14c4911475f8ebe1c4299bc57f0afa0e7c99b839f0e814aa62b184d90b953c8e26b85c88deb03bc0ce46579e46195c95486f4976b2ed427e50e1826a4382954c6f3064223b62a6859b10cd1e4e2cc870f8a9a219a37acf230cae1f041a586f50dc6168c0c685a30b660f1c2e4928509ae134429492a9058e469c2f286cd003605dc22d858e8deb195c79187c127a6168c1a8834b06421c3c15d8793250a14bc4768b9b0dc61b649dc83b90de94ee60c3900902ee469a476c3510f824f4c3878aa91e46195c474c1330fa750a49ea47939552156c3798749280a2e6a387cf230f82168c1a5870f07820f1c0c38177234e1c8e15d838320051c3e2d185c714f63c8c32b8383026a1bcc19082bb05ea1f1442985a3250a151c31d86d90e1d195e32b82ad1525195e1a8834b0f82195c79146f9a772065232bd3d306421b8c054854f0cae1b7419093d30152046479746f5a79a1d0232bc74927e1046e0bb81868153139ca1388ed11d22ab415d8171070616c42cd86dd06c61f443e987cd0f7e489c3c9857510ca437c17182f105ea0654391811b022e1bd437c80a9009e17fc32b4f238f820d441a5943f15ea32fc08c8f23077232fc37186dd1e3d3c8e1a5943f0f824f4c5b58f23070e0a846334f23869650fc65f835115ea04643e086e30dba3c8aa1fc7c127a60d2ca1f8b67288a0f041e3874919821b8c1c586d920b151161a587c1287e168c0c685a3250a14bc9e98b6707721b8c36c94451982511c2c68740a88f168c0c253d38b4605d40c383c727a551161c5908ea87f1f04371859b0db61534a1f83510696168c0c685a306420f1c2e38aed24a621ac950c81d254150fe36d93c982323efe1e28f1e8f831f041a583511f7e50fc9e493e1284a044ca2282ad14c551162c986db0a02478c43594398b26494a9f0d40119794f261a88fbf284a50fc371834b2352044c19086f327c251143e194390db24f22a22c32127d543861c190e0a7c31bcca1293eb1bf72e5c3e1c59710cd1f06a1f8fbf0f861b8c1a591a90226168c3a485c90b8e4a1425885470f82135c2688dfb25531b64a224dfba55216c436c817127c632cc65c859d089e1c7c6fd93d98aea21ba954cb6516c22d9c9548b628f833efc3e1874906a2168c9428547287e0d2c08993d9141e1b6419090df0f82205c50c933313dd4f662d187c30e923efc36c86e3069646a49ec93e105764f261c193c8a7c3298494285470b364f7499953d99f7e1b643e1874906a2168c942854702260d2c9ec93e115e14f667df86d90f861d241a885a3250a151c08983211402166c9ec544585764072954c63b2551510e07d84d101e14fae37993ea906320c42be91fea8831c5c3a3543f8f8650f61e588310afa0f148ff53d78a024f5c1724291852208daa1dc79f0ef150e615d8cbc9f7f0d441a58fbf15ea4fb465f4fbf85763efa9f4c67d0e413efe3e186e3069646a41a8811306423efca1393e916462e640b88383034a0d8c69487d10fa61d2491382f50a3e168c5cc85b10b922a4c26b84d128123454690844f0ae94fa6190859b0dba437c80487c10772205c80685010706153c5564fbf854e044c1a883211f7e2b5c9f48c509f7f0d443e1839f28620d2c8d4811306420a8411b8fbf19262b9c9f4c54f27cf1b74a1c5229a7ae437a7dfc381045a3efa3e1c351069648a49f4811306a20d2c19087c30dde4faca1d855b15e21b649f3543b8642044c3e186ef27d6168c36c870d27ce214c8fc872906d60e2c5b3817523fe066c1e3942f8a624a12433c6d910cd4fa61a583510226509419087c327d21b6495e53e98dde4fa49188879103a491a9f4d42f27d232f2a1cd0df27ae4ccaa02c38528094b3e00492cea86f010ca1ac61722b950ce1c2838907162d3aa18c00b003604b2a17c6db197950962a99424a553100c954542d808a0ffaa15d24b0e2150a691388792461509e09a8133155950962a6855b1641508e2cc8500885b10ec21685448c5318a43138544a843164c280541fa4da1402a0ecb4b2837069456b5419898e1202a0bd08120160b5c7b65415857633029e0d3c10b79504e37786f314cd50462c99342a81f0434096540d8db616649a1540b87ba13faa04c59b0b3a3452a03cb231a5206945cc54059736500e36c92c7a58e1ca2a00caf1034a2d9a9ffc6ef0de633029fed2170b794fee38693f9a3b2)))) (q (q (ReplayFast.packedGroup 6 0x554e2a5855713bd22ceaa985b1117a247c45955598bc2179c35385d90c8e16c409888c3117a22a445886950ab61bbc31d9327080637b49c955578dae548a97dc5e70bb21a0c2d4868506ce19c415592faaaab20ac8f59252a5f7060c08983d52a82388c97d89db0dba548c2a689e4aaa72784aa8c6dd2a45553e1ea83d9090d553604a953caa971bbc9e0554981ca1aa4253554789aa120297dc3d507b222cc45e854d25f612c4261848111593be677a8f15059e3be2aa2c6a9095d550e10d81d0aa8322e40d28886a74f4e9c39f553f91de18ec46d53fb8b2a4feaa9ec3d507ae159c2235481a9023f5aa9dc5b709e20f5ca99c7012a6554e6a9c84b5097e26baa9cc9bd097226aa711c5611c4554de1ea83d70122159c22155358b4e143aa99c13d0a8954c60d288eeaa5f051418e502784a21a1a782c2bb1e09401e8039027059e3da2a96d15d054e45daa95c99507ba266aa94c9cd13760f744f0552781b21164254465fa94e1a0c32f873eaa4b15242de55238b364cf2a90c59f0a1d547e28583fcaa3b154c97d4291815a0a42a8dc1a513e549762ad925d251154660d28a06a9e30e0c53354d1a9e20e1ca6855178c56082c30681d1001207baa68c5b70b7253c41c094d116d954561fe84808cdf19bc2f847e583661f92a89c057012d54462ee823a9bb3068c5604a9d83522a726a7c5390a7614f42958dd91a9d367e6cf82431abd543e0d181a715a9543631581ecaa1718341119509807e0742a83c0732a0b1dc43d055038bba1a1a6ecc2491bb154068ad91b0a9ff2dd41ee8b6ea9fb0dc450f54fb87062deaa7cc0a529ef196411954f58c5e07b2a79c05d03d553c62db85b929a22d741c18c68a9df00f404d54ed80ae07baa75c05703d553a631581eea9cf012c03754e5a87602daa71c77b016d53860c980caa9bf0134a6954dd8c5e07ba134c269014e08caa6dc04d03bd536632d8232a9af013c13994d2a9ab054c03754d38c460772a68c5b92865533e027862103b9533650494cb946206944f854c98c5e45ba7b7c2db1ed50bce7b782dd210d0bc6179852505e1531e01a83e11cae02e2a62c02d1c2d530e031805d09515306331825122754e9632e862f093e4e92a5fc0331c2d52f621a9158a97701cc3f68772a9730e6ca1354b78aca48baa5ac40309721242a59c1a5034e2bfaa58c9c1137e0092a57c56502cd52b62a1873f0e8218bc14a831303e54e9e2f39407274e1a9aa54c4c3295152ae25b84bb19e152a625e84c519d9529e32e8682a94b154425c85bc8217042c0558024a9471544a50c5970b79527e0a28397033d52762ab863b26ed526e34a914b0dee4d12a4cc561010e04a40b25497824e4bcaa4ac0410c1610e41fd54938c7a18ec5f05491864a0c9c5614ab5867e0ca41a08ab4a91f523c59383271985523e194834115e5523614e86a89e6f09f411d4e23824e143a70dce231eae3cdc0fe8e1a9c4752340fb82031c45523671e81f91f2d522e425882ea913104c32354878706403aa42ccbf03ae324a891c2c50c7a448aa41c03d013952067b182431d5151d6a4094751d16091473c5475848e51d2a40cead1ece090c7ed53fb8aa6130c9fd547fa0aa3f4c1238ea4a8fb279431d89b4925b18d400c801107aa24cc04b84470c7624b2a3dc2bb126d51e675982431fbd51de31d9076a8eb09247a1547381520d5aa38c2d505ae0704795867b178d4fe616b8f2e9f8309f47a54f4fa7f21c427a5c6690471022e045808100493cfe10d81cc9d2b0aec5b54e878576330a73ace871cea09141218e949ceb3d3c1238e749d0f3f0479f82491d0d3c36194834115b53c161928f4a9deb3c147868f5105be3bd2786c2dd05b63c32782cfff1e0a0b847a5546f8c26073aa36c59f0aba4a12a35c4c313f951a63a187450dfe1c52a33c5950b7951962ed94638bda1b82a30c5d90bd61b82a2fc39f01b951762ca9459898616f2a2ac59528a712fc2de544d8c6a1f02a0ac043008e143aa03c5e10bce1aaaa00c5d50d554ffe0f986ff0c5e1d1a9fbc5a724311ff62ce86770aba167c34684b1089e4c9c43b87fd23d611bc9a6871aa46b4f2497a90cd02ea0674095814324694f9e37086150a1d4f86386924b0e4d4f3e2a0814309524a9e22c80248f4b157c3d24fbf8bba191a0c6c5a702560632784c5a723fd03769e480dc8897440c8c640dda54e035e9e4819f033a050c225408981ae0374012407d82f205dc044807d0049060e0c1857f031937ee2eb82c68f8314c42a084468caf024c26a844481bf103c06f84a8815302a46fd8fbf07960d2c1a893e70152195ca128dfb1e121f049e786eb27ee4f1c3a053cf8b260c844334f09815237ec1dc83c10db63c22928c5e50dc93c2637190809c6749448704dfb86a2195c05493e7069638cca1283211e120e7c6fd4f0986424ffc3e14e33a7ce02a41a886570f820d2c1908e3328a637eea0086f30b2e50946fd81a51e122bc2719d3e70b2e02a41a88657284a0d2c1908e3327c23c2637988669c671f0437180a90db24f9c1e38321257a0d2c0ba93c9234e4074a2e9414815302a41a583510f8232fc59189dd13be0c84a03817505762a4c88893cf073e4f240ce91a701c20354649802507020224784814d1c65501e05483510cae501a9e4c17b027e066a054c7c106a20d2c36e86e32792) (q (ReplayFast.packedGroup 6 0x48c0958024abd31b64af3c6770e3957960bc8188abc741547ed835d200957861eb84f10a894c162a69304abbf181ca8155dd850609fc3a355db9a56069c5cd55d9937a158497b959ca4f314c493c55d7a076412c2368ea2a56f14bc95b55d582760192ae9c5db0bc650b4ae952718ace02449389372aba719243e055d19caa42241038f72ab9f05e422c80b4ab9b06f40dc831aab9714d427982cb06354e7e048939f2a7955fe1b8957eab93112422195c78c160ffaae2c56702ca059c04a8352ab87298c0d38a0eab7b56f48c455c19432069c548524d8a9a4932adfc567137a049c21a8164ab7b159c4de812708560592546c4c3096e2a32addc87709ca0d8a7c5c4e70b321fba332c6ef1f1501e62ab859d07ba1b5c332842080ef01dc00080788e171c2c28c8712a3d3130431d91e8ab731bbc2ce91e18db24782adbc70d10a647e4ab955af8b321534ad755b5a6e256c4ad9c6d91b8156c63e38caca6e30cec2a685990db64dc4ad7c63b07ba4c169828712a6e31b6c2cc854d09ce16c419d867728a21c74379886526e232aaad6c1710fad38ce3798e32ab5726f4ace949925ed56a609e808f069e05aaad3c7c714b551362a686d709fa1c4c1ed944caaaf1534aab52e187461c0409e834f25c156962d88a5f25d605c422793d8ab4704ec0418164ab43049c0c2559f810e01ec987559d824e1fdaacac3732b2950be0ce819f0afe50ba27fc4c109fd49462ea9250ab371bbc1bf91e0ab33133c98144ff8b320f742ad923f0c76215442d90fd222e13fc0a68426ab2f1c0437d82c89b8319dc6e0871cab2b1bbc2cc86d723c1564e2b184cd0b8956462ce83dd176950362ad811928193706260886d109619dc31d86c08aeb16c422785751b82375cac7c25b0d1156362ce86d707ba1c7c956d2ad09f9562e29685c4a2331444a9086d107b61c4c88c8420ab1305141d090ccab0f1a5425b86bcab0b13442e2852d0a6212a42c58198a8171664a05558386da0dcc53355818c7a18ec55c557f86da0dcc5b6557d93de069c50153e18dde4f82abdc59d25d54e862ad93a0a3d3152c8f450278cc6409aa55c4bd2955469637b91a49edf0b7c7b752898ab64a22202c3d108094fc62d193f0aa4b164ca92551f8c2a547aabcc6251c3152b603094ac9e6f19a479b4f3f807e3cfa9e9c55b27a54a1e2d49286a69305149a453338a9e4cca0e2c1b1038920e61288838906f094441b4833806a20caabbc6cb0bca177c35586cd0e8d55d62d7891eaa431574a90557386e64c2aab8c34d027a52baab7c6950e554a9e25684ab081e4a9aab6c84b0d8146262779188976b1b5c5da44a38b1e02bc251556b80b210ac2084869889e16744345553827205ac8fe9266a9730f542f585d90b4e554aa38c44f2969509e0ba94269efb05d4a5c49e1a04a41ec16e8f668d170aaca9483d5137a17ac2ec86e70d160aaca9483d5137a17ac2ec86e7027a3df44f0852f02cd4e7e2f085d90c913df62f58023059627842f0801926c21a2c18d939f06311a2e4f085d9002245749b085eb00460b2c1ea89bd1dea0aec2f385d90d16260449c94710dba24fc7be556982fe51d2ab3c08f0c9554a62f385d90d0a42724f0c11307aa26f4a9489df13c216742cb89c1296e276a4f0c3d5137a494c432886f23f2485cab389db0b4615949a085c509a21d244e7932713c1559e1ea89bd0aa616f42589537098a26c2a94c59b102615242a6854b13ca557c4dc53fda7fa21ba9f1c54927c542fe2c9854910271b744098500927f19dc33c893ea13b16a4aa7509b8bd617643734e23a63621da4dec5a71c45052e2f585d90dc2426c0a588b30bce17842d1909d137a19dc2e387490d4e22f445888c30db242faa58d27b115942762d1814b11660f541ec84871159426e45985e10bb237b432394b121361b6484e54b19bda26f294cc3d507b24a6284ec3d5216a0044011801f0032168c84e94b11356153431d90bd212e1d24a9495498dde1c244299297a3f2490e1c5930aa13b0f541ec9296a1370f541ec9299139126f61ea90b5116619dc4de89b913be0f7436e909c937b1b644de4ded8ac6133497449bd8bb217843238677029622cc85b89bb8c7622a20a5c8b324861d242f085e7212a1a9cab285d92abe191c2d889bb139226ac4e689bd0c761bbc2ab84bb0d2a100c9938ded214e21e42e087f52706149c940814b11bd26ee2f085e70d4e176432383d50cee26eca3090b513be26c44f089cf0c76426a85ac55d0b3e486284dc695216926ee2f585d909ee1b7c4dd509587b2179c1eb85e109a2552425449bb8cee17642f0864707aa179c35389bb07ba425484d863b13da1a544ea49bb937226ec4d786d7217f1a5485f556587aa0f642d084d708fd558e1ea95618bd617642ae859f2aa5557e1ea83d70bc217642b184d90882110c0498648a48717ac2f085d928da3c8c95486df0c8e0044011801f0032490c4e494b1135618ecaaec6d72179490e33b955d248626c44dc86d72185490e33b83dd2486277aaaec3d5213d556e2d09284aab30f542f585d90ac2554e3709218a74f135c24052fb8e32163a459c5d90bce1a14341867107aa0f642f083670b52060c0c484810b1a4bec26b927b099222cc3a492850a5e4e9a459c11307aa55644438e230b62556caa988b2aab726c44dd891f1371) (ReplayFast.packedGroup 6 0x5b2e2a69522ad9321549bc56c7870e3242b62c68920f55b0e02980f0ad8305c4b5fc71f10ca40a43e693b6a80b0f2493486e308ba19dca0256bd863a0c5437e82caa4d31194b088465078a26f42b0959d0c2a169caac812702c6059c020813b24d15aee1f795a324d3169c93456b9824e169caac92698dc217b493456b7824e26f41a88163012a0104aec5359808e4d62b5ac63d2d5d5ace1fc804503055ac6331823ea3d3053c0a991e8ad5f1bbc1c5928cad5b17542ee8648ad57010c8bb56a9887e193ab53c0432c915a962ea85d70e315a8e08682caad431bbc985863d28552eb62ad8bad2d255a7ea1b915921695a7636286e10ba61c12030c1eb03da0184318569b83261242b4cc55d23464bdca905697a05a064c76a5695886a44241fd56938ab604c40aa569182f208dab47c0b3047d5a362059188ad17450c2c74eeda10e064c776566fa92642f2b31c6630479591e1b38688ac2b18f45ef53cd8b1a0622971d56d10d92fce21992e288cb1b6423241e983d20c7a5d5c619218d1196b31846517e61b8c5d585a3279a1d242e3864f2c2a42f431d863d055628a29e6c59d022619dcb4686e317561174b23966f167e1a2432793cd216d59be33b81130556591a9e6d5570c7a2fe25d5c677022602a437193cd218641243a486770b3a5a3433b9647167e2eaa9e6c45d279959ae2a68ba6ac8f555c54a4bab8cee1674aab871b1a062c94437886b02a61fe440e8baa97e71194b318677022616745f99646acbf49b49d05647aaae1c6c5908bf52c7b21ac40e93a0a4eb181cb428e1897e71194b3186770226167422e80a917e60a9c34490490e3a21bc40b83412c8d2fce3718465acc61194a3683cb17e544a659f84d117b9126624c858e97e751b433b927507922fcc89490b510862782894cbf30b4e04aca36874924ea0f24b2091bf0cee44a4af2829d047e097a894c59d2d1a44a25f9c5a7025651b43a4868d096249d433b859d08ba59f485a83db0c220fecac9968d0cee167438f886f10da2004425846f0d82113c31e8bf2a99718443308682a4eb59aca36867708ba49d49e6907aa4eb0f0c93a548f903a1c4a894d1bf286e06240bc823d28ea44a293ad167237e1174b3e8677054e0a8411c95e2a253597c56c4465acc619dc2ce912908ca523cb374465a4ea598c33b845d08ca5a24861446588ba59f422e9107213e37cc2ce84651d85523e089834b0f8e58f45795275879644a633b845d29965a04b389129279a430a894d6630a121174b3e91070cee532cb409671291e1674b4591292d1a2a641cc9274ad1b0e2c711568b855650dc8b38f7f059e4062b40d04b2cfa413aa65d6630256169c33b845d299659c4b45968d2d02157c90c83ed07920a9ca96868913c15a0622e84e32d0218ec26090ad2d0e42a2b46d68b2cc6532cb38874b291e0e6433b845d220e14248949275a4ea459c18a5275842a085c93a512988ba59f4271968121ca44a2b45d4cb055a59c2b41c06717555a061a08b0c9757155c31d84c11755532eb3186770b3a5a0ca65845d2d024f348245683acc619dc22e968320925a261558688a38718248e156878c0e191cb42c5dd0d055a0e33b968188ba59f46dc845d220e40dc2ce8e9f08cb11949cd56158c9e42f422e86892c2a448ab3fc04302591b1e3638718a37f17548df567dacce3832a78c38b29e159ee0298096acf31d24972c39925c959de37986ef179d59d68208f59040e38fab39c2590d1159c61a0833f158159be19094caa80b0d9c36c9404acdb599cb1c566b879251b2187c30f061a15129cdd5ad2735388e711930aacd314ac2c754cba99618f4afc871aaccf175c2f28682acc71174b1686890cee596479681830cee598cb32c3c52095598e36c82d105b6430c80c913d1efd59861e38182acbf0d04812565d8aae5142b2dd2530c7657e2b2cc3c90305595e9e38746ab5b16c4ad656558a9a155c67f5653839a505ab28c6f30652219ab27c66304715556aaa85bcac9b0d04433564b896a519ab24c61322b9591ea128ba716414d9e06c9366ac8b167494b56438cfa1c72b20c61722ed58fe1659416ac7b1b641a081310ab6494c437886b0f161efc40e815505d21c2c5318207069628c2b1dc38b070e3262a01c6ef280558365d1960cac73183c36f56378db2413ab1ac5a70b1d58ce2da8407231150361a0940ca7cf169c3fbd3e70fed58c6320859907ba4c12b17c51f0e1958b61b38182a52f1b6494b871ea7174fa4116938a891314bc244562b897e296a9c5d38b06c958a60619598ac4f06944fb5625a6be49fab11c0e3221558861cf80e30339587e9e19270a4eb111c93a8444a85b1844a165527880e549ab0ec4072b914e163799384ac37015c04d5613a3d643f42ce854d0dae13f4b098f8aa59712fc1ee92cb0b79586625584af080e138aa20d4a728821a0a94bd29710c9585e0e08f66ac2b19f4861561388c61c6ab08c1270305583e0898182ac1b456428a4e33865238cab05c4b12b91582636896078ac25672b02c22d06c9580e03f8448ac030e2c9e055ff824e5764afed10902c957ee36c95e92bf30c5c38547df86de1a641db86bf10961f7aafbc6db2b5d57d631d863d145157ce1db90f30e3957c634c944510161af2a22c699288957be004800b01e147b62b184cd23d957b693e8710abd7))) (q (ReplayFast.packedGroup 6 0x26f42b081272b3a37b48ac86150dc204f436483ad1e4b403c79282d51ee54abe1b8818f255d56ce2ab958ca55f56e4aed4ded8b4e1584aff491f85e6247a440c85324992086377817107165abc985887710f2139440e870905a60d8a275c2f309d60ba23b1c7610ef1170e2b184cd0b851a4e27e881521fa445c42a92ae8c8b1f8c2bac371076d13b631e870a89d715d459f84611bda27fc36c8b3f110a2204063c4b70cee113c2ce85b102e21c7c9cd886510de21ac28b851d0a3e13ac27688030c8a200440e870909221a4c348846f08e218e406280c7104200d43b14ded9bda15d2994c37f26154bae40e93288aeb15d4b7e84610cee0dc4ad98b0b0dae0cecaf94575adfa1184b7597010d3e19dc2ce85b108ba05c41b892eb10ca21bc40195b31612113ca2187d715be145c2ba83a32ca22bb2b80d5b313f55bfe1bf95b8adfb11844fc84610b3a2cfc57c86770c76494c26092e2adf718ec94456f985fa1512b7bc5d30d555bd62ae91a2a32f0f5c8cb56f38dae28ba202c1dd080a1eb29dac6ef248d47b626684070ac64ed48f655af94de56bc53455f7abee3322b78c22706b55bbe3bb876aa69b20743fa8713269a1082230c1a308c15a7e38083a30e8d5a4631d95faac871b64b2156458e021cfa856c7010b4616cc9598407099a051c0a085c3220611642c78731094d3b061ed86d1216911862ce855b0b4611841a086d924a6219c432886b0a3e56b440e844f2d221c4a230c67708c11a7e268868c88c31a7cb4f86e30db20d0459f859d0ab6514438d92a10a3e21ac089939b103a060c227871304b6591476084d108c242b2950c71b2aae21ac9508ccaad3f156c1a08b3f0d1a134436c859d28a21c7428f886b103a1c4cb229699889e4e6ab22c63b19914e2e0228a3a8d3f0d0449d836908ba19f434f83550d12409234fd38b1276156c2d185b10b3a19f4b22870107461a7c36c88672c8605c428f886510d61f5c40e844f0e165a4653695930c7629a234fc93b0cfa0da422e869f0d125bba34fc45d0d122cfc2d1818d2d325a7c9e687470d3e06248739474ac8b5bacb2281192aad4e2e49d96912716292ab48c93b06d2117433e86892d225bbe37196ed8db241eab48cb3f0b4611740c696992d3e0624b489474add71d34a365645ac8a339a9c5c171070e4e2ab74c81d2dcf1bcc197870cadcb18ecaf656e38c0e191a58ec4b716393e2e2278f8aadc316749f456db8fca013431956d98dae1c7ab69c58b03155b063aa8740a71716749c5568d899e43baa22c63b09821afaa21c4b7019251123c8c4b7019206543c89444a6131abcb478dd982f2163a322c44f10061f5c28e924488c70dc41c58cea85d30bcc32286d90b3a118c6ec93090e3e21bc43588710f161efc40e87e30e16510c08982e9040e0edcb498b00a61357a4179948d0262156c32284631bb21b64437886b0f161efc40e870b2886044c0aa820705d1118e17986d90b3a510c984871f10ca1d54ae9859d08ba373484095ad220e59f4832846320f95a0684095d385520da2a46c3711601510e179944303060d6c1b482a92611079600a81e5028e1d6418f544385e6191436c845d0eaa19dcb40538da25e06128e0c5d323814c26538818f034655f26eccdd917ad47462af91d117460fb4a5c86e10bda1b141f792f302f2440c934c1412d192f7e0d18b28923f5914675464586760d045804465a71a1c7a179c46524d24d041e585a30aca17149a087490c8a5b64089812705e6247c21f86e317bd247e22e93410c8a1594b6c82f302d6049cae983c9024a15940b5813b0b46052caf2908285e75b6409386e32d820494089864526821d242d185650b8a16c40c7845d0c9e0f24a2196db2bca247c1e18103053a137404d96c3081e3bb4179952d0ba617540c4948d26110bce37186db05e55a162e99684a8874d043a486452db2049c09283c90c9e1b8c08985a30aca17142d8818f02d604ecb6d95e5123e0f0c14e94431dda1b6cb6956db8dc6117434481cd2dc51916b6d8645054e1174b5b86e30d12086cb7156d18bc217ac38295e08c8b5b6cb6c812508ba5adc2d18565031e05acb6896e10c8a0a9cb7252fb8bd6179c1ec92faadcb1b8c8ae845d0d125b8e33b89e0adc304ec09290f72a7a48dab68c56502d604ec09285a32da25b7491b96df8bb6178c32356dd8bb2178432356d1a1ee15940b5813b024a4d043a485a30b8a0ab415096d109b95b6e1e4934099830f6422c91ee85e756c4660863b05e533061c587c719815b66b2c9340ad8355c4092811f02260d345d486e3027a15940b585a30b8a4d043a496c10786040cb5e8057013610fc5ef55cd82f2161c09e95cd2bc2435c8f74bdf97be5b5e2a686db2dab19dca914bdf97be18f419f86d920895b4e5ef833f20455b062b293412ae2047c09e834d2d8205aab68c18902f2440ca219544ad830f0c10a96bcaa8b17841eb85e707b255125efd64517f1247e31d863d17be247c5f254058bb6178c32442f385e640b2934d6c1280a49a4b67c6e3271d4d0e2a69342ad8349a423296c10db20d34a0286770306044cb6596c6ad9b04f418e56138b6205c4b0956c584a21a22b60c6770e9649a436c86e30b3a501422e96c506d60e64b6396c12aad5b1e3e38cbcad8b1b64371818302265b14153829d2d962fd4b63833f205d) (q (ReplayFast.packedGroup 6 0x49ec36c833b03462b7cac587db0fba47ac40e870b0c762c2cb2dc59b0e3d2b7e2ba86e3080249ec36c833b03460eccb178adf05462804b1889fa95bf1b64571963115bd58be1ad95810c9e41122bac4010b4249ec380868d0aba12c426b84c90aea04f4527910ea407193c8294a4fac0e049c4de91c12ad605922bac33b034627ec495857488031b6419d81a307da100452792032c5e4f0cac587db0fba47ac40e871f1252166c5f4562f8db20cec0d192030aca562c3ee881d0e16474431d95a914ed480e19d8b130b36480cac54a4f8db210043718701034616dc1f6965b0ac658bc527813d27860e8c1b88ddb0b462cfc2e28a2b085a18f4843565b83460cecb2d86d92d063204b188c72ad070e8c970864f06e24744843565b8db22c4c58396318b36596a527cb3f149d58be59f89fca3a318f431d8bda88031b6419d81a30b6e0fb4346855d0b3e12c48e884010aeb1f742ba558b86f60eda200c81d125624a4583840117b5474634684d923a227f297fc5a10992562c97f56158b4a5682afbc4c90b8956d626c868cab5f0fc485a526987de49a4af555a58ada494aacec6bf10161252ac6c2270c9d523e987813b221d07a638081e8a3a3049c8e8530190921afa24dc49b0a894bae2ce8720a3470ddcaf94dc18a364baa495c63b0aae20749a68521247d0fb60d383ec89d7130448f42f3896a4c02063c4eb038e1594063812708ba26f42d185c523461854b4a8165027a1b441ed83ed09620bcc4958dc1293a21acabd4dc18f8e3272495c565024e11744de85a30b8a468c30a969507aa0fbc2b281650276523a063c3ed018e071c27582f30aca1b642ce87c70e3e3284437886b027a1fe440e892917aa4f0c1a78ccb2d0605aa494c33f09d90fb619d892b038e13ac2b282f312520fb4ac681272346060c368836905523704ad3558d87da24ac06396912b6149f62ab96e487db24a427581c70aca168c93e83ef137a049c8d1955907da4df4a47c6e1267b17b4987527d838e168c88a892b018e49f2494c92b09d6071c2b285a30b8a0bcc22e8353267a4dc449484d12b694dc64de95d9024e01040b1533d85e624ac1a984eb038e15942d185c5222a24a44de8127086a058a93ec7c714c124ae19d845d038e168c2758565027a24acaff80c724fa56a4b488a7aa4fb24ac27581c70aca168c22e813d2bfe031cafd91298c7658525e8d1eb2bd124ae19d84eb038e15942d185c5027a56fc9e191151253031c517863d2bf5225631e863b17a122461ee929e818f031c0e384eb0aca168c2e284b105e61b644488895123e24a426c8329193924a61948a58912b0c8436c85990a9a04f4a47489185e6071c27580c70db2166427385650b46171444884d909a257dc2278677273522462cc84f709ce19dcad795932d3229b2063c6db0676071c27585650b461714258891f018e225444895a6912b19dc06381c70b32153427385a3222a564c0e495a4912313449b840c78db6071c275813d0b3215342b28677018e0c840b381132679031e27581c70aca168c2e284b1123e19dc09e854d112a2244063834f02ce044caab40c789d6071c2b285a30b8a28a4494892b018e44a2448c4eb038e15942d185c50962153433b8895222a4f0cac98890912b18f493e4891912222540638a2c923f166448f548f82ce044c28092d5a3c621acaf3529f8a9a166427e527da4fa1c4a5f0c70325a9247e1ee863b0d2510062d38561024e57648848880838f071c2008a31123e2a4436b854d2d9110060e3891f15221b5c2a684e70b3a13ac5f0856705e629c42d880952786298c379832f026a1c345da885307b6206c20084470c6a57ea48fc1c709d62f8448f929f255f1f1c531529f824e49c62db91d09a3f18441fb46938aae1a4a5f0c1c714fa0bcc53884eb1a3e28c41a2864117c22a4436b963097c329f42ab85612b3a1b445f087129a3f071c53e85571a3e563454850d5867640ba68fc1c714fa155c1798a7109d611742d38561024e5674aec86d12212220453186f3065e1c345f0c85523d6579a440c13d069e05a240cc567024e0fbcad189bd07aa4aba322c7c51101071e0e3929e8a2f43cc1db41c98de651420e3c4eb08ba071c0898127024a07242b380912dfa1b6419d85170a9a166428086451031145e2d88d1f0b3a05c4af3844f10ca21ac3eb881d0a2e58ba0e4c4eb038e049cb2a86d902265b5436c8dc119fd071e27582f308ba2f842b3809126e65aec938961f21aa1b643718755026e3cbc8d3901d05aa42047c08369044207240e383ff0f812f8617984eb08ba5c0cb2a86d9291e1f1cb82959b2b1a2f84b64d6132d915c16ac68caea91f595436c833b19fe5b1cacd95e717ea21ac320948eae07169c2b095ab2bb204f4884818d02c65c061b482a906a54a7e179859d09d64a7c089812719c64f769ee966aa53f1b642ce929f26e65aecb0f832119c6328c2a686f30cee514294fc59d199a155c36c92532ca221ac651881d2b362f5c19f929eadfb101c26795c8ab370d3c9b052afa206525a5fec3210652247409e8ca2923f13ac957891f2dfa5aec36c833b0b3a566c69586772bf6153431e945117fa4f0c9fa56ff827a57fab5dc9bd0b4e1584093959d2ab21854b5d56fdadfe341a3cbc0770eda1e5a957c91f08260bcc3a784eb031e11741b895b3255e) (ReplayFast.packedGroup 6 0xba638693e305d2154c2cb8abb0db22ae4156925310de21ac90b881d0b7a4de4258966f157d2af62d4858b25ba440a55cd3e30e1a0ba455d86d90b52165c2a982ad24a621bc4359217103a16f49bc923b097a2ae4b608abcab1719e4ac556fd8b160622b64d21729492aee2cb855324a61b64435881d055a4de455d470da7c6156c0d286d90e1a1b8cb64811305560ab4b7e86790e3a21bc4358817103a118c9bc8bf4adfb313cb72c59b10255b2636c834103060f141e4904ea91b17a4342470d834a4f8c174870d291a044c15582ad2d92143426a83e7237e471c24156c98db20d04a49870b10aa21748f5878b2d261c7433c82c500da30da37cc3870d321be2b40c843090d523617493e3034a1c342d386d90682156cb1692d10f4a162ca4686790e3a21ac40e870b055a524aa46cc370c761c2c42a885b23d6445c38e8671090a121c25884cb07b64c14624470d8682156c3e38cb50e1a04ac9388d1b07320a9415582ad190631043448beb039a0e1c33c81c11ee149c61c594028e1b1f1c65a86d92c5a310433c871d10d62074385870d0c761bbc67892711a351ba620186e8a7c70ba41bf948d16022bec2a996c915fe5a049f18af8ad93154c2cb837f24a621bc90b85bd0b5248ec25e8af915fa5b0622996c0a91b0dfc2ad81a5291a4fbc671548d86fe0ba40d286d90682335c2ad87552d92044ca46871d2dca0d6c5eb904f0c7a47048e29046a91b21bc435878b103a5a4c38580670c6a18ec66684d529195b961bf86792dab0aa449d56c986fe1f1c65186d90b524b449e387a50b16333431d88210e1633ac42a885b0e021cfc8f5884b0d1e1c74338848509621afab60c4d507ce1202174c2e928b3154c2ce925310de485ca2c51ab80be46aa8c5d51d2aae12c48c553e38dae165c2a993e30e3e044c43792ad242e12c4a5156b98e960f32b01d1972c055a6665a93eb1a255a065808afb15fe165c26a86d72cdf4ab408993e2acd74d3c9e552ad8b524ab4968562f901e19c4ad6844d09094ab62c584810e3e0f6c95655918aae56429aec55726b9576e34792fea6d34da424055bd89ae1a32ad2c70107465b029d8c45309961212994c283055d4c162018420a53719e438e4ec180ba03c2611c46f1d821c6a5efc4b31845195e08984638b3659aa1f6c6410e150dfe19d83ed06fe475c994440187ce26f21f6c1a70db2195c20083b325361d3c19d83ed031e346c54c89e713d237b437195db209e118c8478bdf069e0eb25efc54d0b524c1426a8b2c88c7069c1d984628caf100494d8657284a4ec40d38bde8caf569436c929b0cad569694d83ed034e068c58a529bab4a10041d995bd0b424a6c1d996eb24f64f4c9d881a3140d56f6ad2840107da0ecc2d195bd2537159494d55bd834627f2ad2c3b3080256943a68f22a7630cec9d855a587661004ad295a78e9a4d02ad2c3b308025bac19d83ed167e4f4c0d18b1927630dfca01537b8de60cbc3af51e78dae166c201855726f61c2c190816702d6044c033966b23ce10929bdc59b0aae215442d90fd222e59ac940811300ce0592982c59b09ce1c7c432886f2b5a205c22693b0a5a71b5c2cd870b260a21541ed90fd090259ac2c592d2a1c71f1487152a3a52624a26f6d4970ac2049c4de817902ee0fcc012926726f521661f3855f232e01fc22144019bda10040c792a3067610046f6885907661b643aa86e3209e5a041a9545b8f8e32d242ccded0802063c42c92a38f8e570a42cc3ed034e068c6f692a307661004a2d8859137a581c09d83f107e65ae2a46c3e70889516e0d181a728b54a8e1d989c3150e2c5440c81272e0537b620083ed1bda4a8ca46927b296e1f1cad2548d8676523459f87c70db232a4b188cb2ab4b1b6419d8a612c62296aac5c3170e394a8e6f6856508021b6419d868d0b3e12c4951927b296e1324ad385570c76049c385911910a6100c3e290e114bd4a8e1f692a3291b1f1c52e52a38b3e0ecc88a93712bb20d4cae9818c9bdb100436c833b03460fb41d983551bda1b8c8148369254649ecb1782a90f8e27da6f6c1a307da37b4951c7c715dd37b634684b10b3e157419d81a30b6249ec26b84c913ee27ec4ff86f3026a155c31d840312561d7c435856b24a52b7e949870a949f0244222449387ce1e9494392688803100438086d90676068c0d385b707da0ecc0c787550926293c3718dfd2102413c1b48adf027a0d3c5968567256615142058ded2b8228c42cd892922930c5c9294ded8b52024426a8105053e096c8a480fa965b193cb374adf8766280c154835a949f0fb420084930e021b6419d81a70b6e13bc56f813d0ac215146f68ba9024e26f4ade8a4f069e05941f98b2c9bdb158409e95a91bda14341f3809109aa4a8a6f6c5610b4a524c3858855149e47ac22984cb23161c7256fc6d90caf0cec0d181a714062b7c494870b158218d431d8b0d07ce195a56fc1a3034e0ecca46929289270ecc3aa86d90676068c0d389c3162a04f424986e31a26413c2cd834f24a62fac4358575903a24a2249c8191bd910062ba86e30802168493d86d906762b7c2b294b70b8a12c4264969906f6562caf987d90fb61f7440191eb103a5694385863b0d6229e40648492ad331b6419d969914a258c452656998db20e8c970864f2bea0dc48435683ab4a124256fc5750802))))) (q (q (q (ReplayFast.packedGroup 6 0x4386b6f90f6a10718441ff4e3386820cfc55b4cdf801a175c1654bd7967e2f5a638c56126fa143c1f9802497fb0cbc1a38af297d71594ad44bd789ae4f2c2c59368978f0114a8f4bb58a1e4bdc2884ba38dde4a32596c04303992aee265936a8c8b1bcc32290e093b3153436d8e329387031c58348078dde56da0f4c14703d11c56af58ba2811f010cb20406980d2153436b859b0e2a023c26b880702264f7a403c59b255901a638a8069296e023a034c71500d20dfc57f95bd011d1c56034837f0b62023c403871515f633542b284e70dae153459f8cc70c76270c64f81350de61c24429881b0806334c26892e8938718ec2b2813d25d2159425884d123ce334a4c9c60b0c91263e4948bd110a9203e88b9280900f023c034837f0d1a15742cf84b109b2134438a8afb198e334c31d85570806201c64f8329024e4462403c68d09b2167c2ae96fe8e2b023c389c5bb018d1c3625b8cde871b04d41c6920e8df3184430792188ceb1b649c245238976100c06485228ce74b3c07d45238d325672204c4bb0806032437c42e3adc6181c2ee406980d20b8c047922f0aba135c93d85a10ab60dfc1a086d70b36139c9568113174e58bc95042e380d20d041bf808f245e157493d8ccb0c76135c2d0855b0db21c4c42a885b23d6445c38e8671090612141ed845319ba12ec98240c58c221a12034c37f034a023c59f80c7198e18ec03482e30dae156c035885506821c4a035d0fd266501a6047868d09a21364258837f034a031c6638cd30682100c31d898f1326167c2ae855b026216c44959119100e21ac08986d924a61c4c38e856b0ada215429186750ce61d7c24887bd00d601a437886ed018a0b9416092e687e3156c19a82e98de61d7a171c0c719a9071e1c38c70823b069457d408f85d2047404781c707e21b8c20482e326e62474089813d27ca5b1a171c2e9023a071c04783f10dc6102436c870d0b360b8c1f886e326c2060c1e48b2c8e1b5954204868b0db22764b638cff157204f4092811f0c76208469583990e025af48ea82cb21d2175c2ef874707fa191c90e8eed052e55da204c6d9069a0d44b638abb27ca135408996611659071e047811d038e0ba44e1870d103210249b9891d022604f4b4c832919691c3608e81c705d233c438693711a261b5c2cd855724a6204c4358113103a4d841f68bea8e1b023c08e81c705d210261a6945a811f0dfc08e81c705d2335c0478bfd09aa02442b3899f133a37b4671859b0a9a16a49698635088a11241ed83eb07d214cc29c840b08122ed484191030dde115c67587150b1d023e1bf811d05d2071c66b899d133e37b4671859b011e2ae4171c11327b9023e08e837f199a0ba40e38cd7133e26746f68ce30a9a1b5c371859b09ce16c419082e30eaa2cb431d808f069e1a4c3858e691946214c20a86f3026a206a171c321133e26746f68ce30b3615342d484b125a6105c3208bb517ae1bcc1a78ca2823b0ba408e82e307e21b8c36c870d0ace024426a8abb05560ab49b9891d023e150409d844308920fa4a02864910c617762ee86848e1b047417182e907e21b8c2cb8553178e1c34aaa868b0b5212c48c58113101d1c3636c85970aa61c3455dc351069a2aec09291a905560f141e59652978f047417182e907e2165c2a98bc72aaa1a2c258918b024a4dac8eec4c5097a33da8c5c5a925a2058c55c858b010e176ca8a4bc787e2165c2a9834d2b621314aaa4abb86a20d342d492d10306162c0bb83c70902469c797901d10860b547c0480f88c6203c27385972b5a11348c54ab9a4024b42171c11d05d20b8c2b380912d762ae455d9373123a044c09285412c16547255dc5670b2e154c1909253102621bc4358113102e2074a26816495732ae404885670b2e154c9b9891d024a150438695c895731b642cb8553069a0d443e39253179221ac40e937885c704742cb855305d2477455c8abb05c61efe2cb929e85c71b6496e9253252e204c4358cf502261efc1cc962d26c247546188bdb0572070419f82e29577165c1a6835125ba1b643e3925315762f1a96ec7c71951477608e859705d251648ee937119de4a7e929886f242e48ea8eec34d23ba1f1c65951dd878a58425eac8790fab207438447878972342a08ec2e90faa0474089859727ba0fc436c85970aa60dfc3e39253194221bc4359217103a16f45ea84c51995047617487d507e21b8c2d4845d0db2165c2a9837f25a24f1c0c1858b02f205dc1b482410eaa3cbc762803101821de43c3811d19ce21bc9294ce7a42e205c2de84fd09624eba08ec6d91e5e05244cd8999023a499c3e392970582058c9b68ca119ce407417c874087e316a44de96072ab237b41f894628fab0ba41bf87d50226049c09291dc97ab4f0c4948bd487db0cfc1f651dd8b2e4f742cb855319aa494c43792170b7a12c425f84b5199633742b380912c39217e33c90c28fab0ba41bf87d510be477455c87c7193d477636c85972b36587c55c8cc717a6494c55dc641067e57e255cc4e70db2165c2a992532c262194437882b2b5a205c2de845f253d217e2cb855319aa1f1c9298ca110de587c90b945319951f564de96070ac25aec97b95ab26e2063409e97008e1b12c4aaa4365a616477423142e9a7c61c3417486d902e20a9415582ad15ca2b545608387045a24a41b287d510bd) (q (ReplayFast.packedGroup 6 0x403c5fb85970f1e51c6b9a886f27591e3e3ff8bfb02162ce43c78407098a2f8a3c7c4b10b2e5c1c3c7972d018612a422984c317d940368f593ac821728cc3ff8bfb28e22f6409c93b9177e24c4499810b179a0e0415d974f17fe0e7ca2f93c92932469c5fb86e30dba4032ba7c9311266042c5e68597246221dcb83d1eb275a403c5fb410b82724ee40855471a8e25d3c5f8410b8216527a937d1f90d2a5c1c0c9956e8fff28cc2d185650b8a12c492c8933126252dc88a84d117da2f8c5f8859d0806113c33b900f17ee0f743ff886902261a54acf8bff02ca058c3a4926eabe319dcaf8417b827205acaa980ff02f60662085c397028a4a0c1a6817b02165af4297916f0632177c165575181de4b623f7c695080616bc227914b249e201428f859d0fdd51c6499893103522b0c0ba900f027258949af8bf722162f8c968859301862fb4956d2ad28e15d3eba78a332b0a2fec0d49750ab0b1344ac25751a6ae2b0aba7c0e314654a968f78184a01f24c4499900f1bda28ca807c9331262403c09e974b1465403eb0381270b4e15844988bcd2e9e0d4cb8d8b3905760e0c51988192b564a940c183c70772403aba7c12702c64dc40488a32ae9b581c4de8615024e169c2b081632d2a1a32ba5c561103237b4ad55749824e4bd2ba3c2f9234d5d165358a15034e2a1aba1c9f30346282aba0d74105b60b5480057419e2e0b3c787557daafa27e2b9fce51083a4192907c4b7241d4f6622784e727b15cf6092962cae771bcc19987c2abab26144f287c712255416a8281c49e9f154c7a740db81b60184aea5739908645dc3068446931f1b644c75737815a08fab9ad2172a495cce09c9220821705ac0b38053007a042ab98c03f03a557f605682368253158409495fcae5f1b24163572d82e204d41c18194a1f7169c27785b902ea44448ff8f7d25a257ac1b380d508ae43ecb88858eae57012cb94c02900e55a662fc87e507c21fa43d3428f815a0a3c11f47658eca5a6451b57278cd608f2b09d0091ed60b3c814545b82c605ac09285370a7a04eca2d552d836e584ca9657258b7205d49d94f0583823c12b91c2bb03823d32b90c12503055c1e40191f92e0d5c7e3a4946cae3b0d345d4571ba522513c1dc91da881f129c255840f01e15c6605180baae2f05d40ce571587660cec86557138dee0bdab88c66b04715c3e2d6859526dd3cbe797904f05b63e02b86c4ef09e61b9a396c37d0e595c2e1d98068871b1bcc199838cae131c043a35707892a5c162908726ab0b038cac2857b0afe12a42a08198ae070d3448e57018272067ab7fc60923821932604c301181159862f282caa69b00a42fa846d25f310741f04c09852608340f54c0780b6017c2a2815f06a913fe8d382c7002a177c0f944eb8b4613ac60886ef180e445460292f9158e598460484d10d1a13fc60552f9a22a30142b296610b8a134460444eb980e19dc2758c0b0d1a51b42ae859f0962134426c87491812301449d929d0806155c31d8ac7068e4d3497c44eb980e1b5c2758b3f180919b6336823a8f87154c3e1541186525042b71c6db28215b4e0b58057042a07bab63c74907994fee2cb85530dde4c2c9e08e2310f21adc3ea529d9276301c2ce93fb18161b5c94e96c6a8c747ac38f53fb980e518c60096090de624ec19786770b3a4fec606859f28a2155c6029115146d518e60386770b3a1a2449d83690676494c36c902510d60d3c40e946305895b1e36b854d2dce13aca318c01180a5aee9e182c49677303c2d785650dde5aec605868d09622cec93d84c9180a302431d96c18d2a4c9c2018879249e15c49c14b3b8b76301c063925716755aee2cd85650dae55d42a681132ae23004b5d8b3b0272059c19093c4ad771bbc1c891f31c4621e433b881d180e1c2493d863b18095a6634695bd09a2301c3fe8c088ecb052460587652ae95a3e0a38318acdf005c00e80f0acab165c9be5473a8e60d52a10c54928414e662a49398ab47154cb2a54cb88ee532aa05c54b281546462b395a2a2db19b4b47428b86160a2c8b69191047d4e0e2ab9382acc312dc614492d87ae24b2601c54b1805112e0c6844aa79f04fc9e754118a9a50429bbc55726ed4e5e2d79396818b0314240534ba6961d12b29c09f1cd158be10b82b4ac3f13d4096561d8dba4a6ab09c0110be156c628595b0a7c71a949f1440d881a12a2b05c33110a156de878828925ed56c68e38486ab3b006400f83d701e212a25d3c553174d547604a951c95d70d041948aeaaa4f40ec20e9046aa3f133ca93551d8ace1f040b455158b2e494a9d9c4f12765518e1a284eca8b7440c2c75453898a29a2a26c63b0d71507e7a48f7f048e39fa86bd0d701354f8e07284cb27bf114c25553dd8db64e125d3c593174d4ebe87c8720a733164c27e537d8cf21c82923c33b248d11062af8440a6d7048c09581412d792ec62da8bb0a6a70fcc287453f8a7e01929a8d4bb07c120f63f4883ca68b1b5c38453058d4a4bde22984c727014b7638083990e89328615d8ca0a5a716a427e850107b6044cb698480a4db49b438551d98db654948ec83eca55b4d44a5252a1a732140294fc58b03094a5e3279046a51b190419f8710a41f1a549a29244a40307047ae51e98aa6164c36d941f1251479e0938162a23314bc9a950f78c7a4a2a27fd1e909fd) (ReplayFast.packedGroup 6 0x301636c8c04aee70cec1918a64aee3163cbb7c0af01e95db636c86dd17315dae1249769a24a2a525a7c37106da0dbc5a757679cae02fabb2c41d298d5d8e034810aaa6716dca99575d8c7e29fabadcce507ba333abacc13b1c2156fe8e8810b0c7e33ca608c5a325d21594093960727ce4424aec91c10d8a1324608548f88da531a2eec5d30bb944ae895929d8db60bd286bc6d90dba339262dc42f00b21042608c5a30aca26f4a5c93e7221255ac2f6948e981b04ec9874c058dba277a59dc12727ce17b451bc13d2b7e2ea4093974b02520d3c86b81648ecb2d441c18c5a8c4f13ac88583a889d704f409c83a88933065c24c406b981a13ac0358f23146d01ae60784eb0eca1d2449d806b181656f451b406b8c4e2b1c1a384eb24f6301431d86d70e1601ac42a47658c4e2b1c3b28c1089d7303c2758a368c4f168c2b28627245e28da313c565250a189c94e8c0e8c4f2cec3a48c10886f189c21b864ea0d741acbabd0d920ce1ac4834506ba0d641cc35b9078ae1f5c3c64b5553a0563db40fb8fa8a62304e40b5955301fa4c42b87c3bb07860efc8158a53055a0cfc5de5705872e0b22b80d0810e0e41dab29c20303fa3cca958cf11256240a2afbd5f705a60b747a655f79eaa0b5c7fc55c1843a454aa4dc33f208d48fe1cc870123aa43a43a0483d805617dc20e84fb07c620f432151d382b6474a72fc02d29b6397c70b4f0784323c1a8f0c2571e7d474e01e822501fa59ea8d0c061060e468254ac5ff049252fa548c80323f25c149224a858b4647fa53dc5a12bed29be10b94e894c3477cabd4a51866a48fa517c52f2509286643b84e52c09280687c946685eb2a4c5308a1905ea29ec5008a95248621dc8f595149403474c5378a9314f60694500834d02e20e648ea82b90b2e1b64929846510d60e1c40e8a5125c224a45174a7b95262a4453d8a010682156c542927115292a165498a010682474c53787492cf21b8c2be86d9209e02a42e3949b2ca529ee54891d314de29ec54a87492cf215f492c4a7b9522031c542927b14f6155cb874a6185ea474c91e8a6e85eb0bd453091e114310bd617a8a1914c329843e38a9285eb29845008133064e0aecae08a95070a1bdca1482f4ab83298450091d314de0c9c9119757152156ee15d95bb246147868e98a6f24ae04e491e8a912442298454a923110ee165c8f59253152540c61dd83c9078a40c28e9ca211522474c54a85972b8229441be8a930dde4782ae0ca212b82474cac4975aa49347342c69348a3a7474c50c8a2102ea4d24bac4a21944228648e9c37f15252886bae8a9302ea4d2454a86ef2ae621e440e8a211402156c9234a2182ea4d241d995a6893b15940a285b30e020e949a48a212e02474c2c385c50a8a1274924576180c607babaeca6115260cbc1b6975d150a5d7e28b957aaebb2984549832f06da0edc3ee881d14c22a4c379832f2eb248fc93d8a7aaeb75d641d98a952eb6569c500575b94c20db454993d5a6b621e4913813327a95d665308a9106465d5e54997558de61f0aba9c2bb08c94ba62b292e8ae9f0c8c1db5735810647bab96c14521995c3e41087c70c7a18ec5308a7b278628ba041c13b01064402b83d07d1eda09147ef53aba7561d1a5dad109176955460a2819aaa0b12d4a33970f105145fe8bf8834851b0a34315916e8cdf13c427985830b0a19baa4dca01145e01b453d54918c160ff2134c65904d14fa6233841907c14a1e2b285ca8d0f0904343500f885a193a7b5c13d0ace2f82783c257039d2fc61df82b497c7096c15b4bdf8026002c04d4bd782b6060a499c9331dee3dac16c8f4c926724cc78382d71e3d24ce17082d5201124c6009800b012d216621d864e901b00bca8280728fdf029c8d880cf0f0a1ed23c7c1dd000a08ca37ac4d507de1e941f3928702462164af5410b821628ca248c36723fd06461cd86f482171e3c5fd810b158606445ec81a316722cfcac28be317e21fbc5f6880d0966113c201914b17be12445ff869901862efc1d39716901b1e3c5fd810b158606445ec8b3f03462ce40ba85a3126624c40c281130fde2fb45f18805101a43f43f1940b17ee04ac06e833906d60eda3f7c10b158606445ec81a3167205d496881130f1e2fecade8bf7167e2f8c2ac96e48323042c561878f17f62cfc5f185590fde0d9c162867903221e3c5fd810b158656f45eb8bf68fdf1e3c5fd85a30fde403626b87ff2796060c2c5804509011fbe3c78bfb03232fb40c88bcd201a1fbc59c500d967e2f8cac292231efa2fc45ff8bbf071e526a3f7c78f17f619dc0c88bcd167e2f8c8068bf70d3e5c7c5f88bff0722526a0c8c78f17f62cfc5f184c1247a2ce433b900d17ee1a7cb8f8bf117fe1a548a587ef1012064443d872aa01b042c561855917af0464aa847ffab7a2f5a3c7c59702162b0c51981a5167206a45ec8f7d177e48f45e6893312621e3c1b382c505760e0411683610fa21f348f1886526664fa45fb90fb17d91e3e0858ac303522f640d28b39247a0d5c5e6949114664444499893108962fdc37186dd2051042e3ff8bfb02162ce40d38a3317b21e3c5e6813d069a24745f1900f17ee1b742a4859725962fb42d493ad201a21bc5f8845319cd1e3e3ff8bfb0f1e2fc4806d00f17ee403425e9524a01b403c5fb8597201a20aa3c7c7ff17f6))) (q (ReplayFast.packedGroup 6 0x303431380f508ae163c19d8dbc981b4a445a790d4845704ec09e815709d64ffc1154c03adbe089c114816b28b6115c93c4bd19fde3af47bc90b7014a17fc0198e17287602fa59dc1270dc60984bbd8b3b056e193c32882410312095c413824f2eda3af47bc90b71fde00cc5b9c659014a02fc5b3d15b04652cee14d836903112b7e092815902ae438493c42e995be2d4c217808d0b6e0ba45b34adf86760232174c5a325d2159427794b9024e581c9f382e90da20614362817516762b7a5b3cb53085e028404693410b464ba42b28b6709ba2dcc948977b093a4a941b587c912f12dce36c8b8b2c622df25b3c6d916a610bc5b38b8b0a9a166c9d6886710d61bcc40e8b6312524f0c59a4b67811a10bc05093410e924a4409c977b093a0dacae283b70f92044c3ed8cb321fa118a5a9c37f0119247e0b28167123e0ad41a98185278e161cb4f95330d46316a56fcb6316fa0db4197863b15bd10be04693410e9210bc093856508ba26f42d192e92c0e1854b4a8165027a04e4ba6832124e6060c1b4829b169e0edc5e887da923f059411281668fa304e48ed822502c91a4e0898812885f02340508a21011a4ba425886d70cee0cecaf4879310de21b4af986eb102e212c1b584630d7a044c34796568143023497484b126821d242b28101020652dc59f84d126ae0284097813d23ca10bc03486930fa20cbc379891e8fa32d9c3e88b60923f01a43c98b810cee49f2349cb7d17122e2c5b185570c76100c2d684e726f510be2b293410e9247942d192e90962023408194b7167e13440809357014204f43498b8f1a2a32dc1bb8323085e1b7408995f324e619e41548c428d2704f4349832102c6044c1918cb1197e19dc2814693827a1a4c0898677123e140c5c28cb10dba468a349c18502de2d4c349891f9732247c65f4b53972a32ec48fc3772ebd1a4e273859d082b16b422787d710ca55ea050d5ab02ca05ac08981250642028421786770b3a1a4c67d8d01170a1b7420a46938cee140c5cc8d210d2622064028815a3d655ea349d44319260a7c15181cd18a2193c5fb81c10c7e0da47b245038b3a502c8f1886b0e4110be6798d1528120b962a58812814301a40508b7d17161b6431d926d08c5028633b8bd1108e1b0435e863b0ca22dfc151869916a5023697484b126821d242b285a3011a0404a5b8b3f09a24d5c5b98c0c811b4ba49a087490aca168c2dd850305ca49ec26680a105d2023466c8ce119ca502433b844f09ce4e6c5bc817502724d24ae242e9a3221594a5c83ef267a4f9a046c5bb0aca4d0497485a30e920b9493d84cd0142140c371808d018e0ba4ae2813916be5de42a6859d2ca10ba62db813d0e024f0c0b282b52d5210bcbbd85452efa18f46f7408d8aca0b942dd934125d2168c3a4927b099a02848c88995132233542a6859b2ca2327c09e8165011a4c3a050c5030226049c0508a7305d2335431e854d08c62f4c87e93c310aa4e1464f42e9adae0bd2050c1270dc6140c25880a105d233646708b7919ca502433b8415889e139c9cd40a18b6e05d494881392ef6442c39b8733056a02540b582271bde0284bb842e9824e044cbbc854d05d2508c40a86772ad90ba62a6859b08c64a8487e86f310aa327c9bc93c317a50b962b293410e924ba42d185bb05ca13746e092a5181a0ba4089812727ca5de2174c5650b464d043a492e9096230342dd8c710c76140c60886e32ef2139c2a6891f16e2166c2d8869319ba0ba40338c0327b50ba6731816302ca49cc4408415064204bc1748c9e99bb193c113822902c531c666380c716dd30462b285a326821d2497484b1181a140c4de95ff18220f6c0c1813d24e60da414d83a926da1a3c6389785193931c631d949d260130362818cd9199e2de433b859d146e3394aff95a1027a05bc6528bb387065d4a51bc59d0a960f7427e91e310d64baa172d3410e920b9453946bf8aca3032281c6d12c0e435a172c56526821d2497484c92eea168cbc19775096216dc172813d0e0254ec28182b5069e05ac0b38081042a047cae691ef2b96115c5d94503a5c2225438092e1074631c4190953b0db212c42db870b10aa216c87e884b0d821afc338868f2d3e16142c493c7146e121c08983db0a060bd2638c13d063a05ac0b3805729dd0b9636c82e514b1109e09c819885cb1bcc1949651270a166c42d911705ca162c2c6817902ea05dcbc2863b2bda19c4243954f07b6109c21080670806516c66e8353024e31c2bc2c7c716dd5e0e2b2854d0aae26346658c0d937a049c60883f3181a0592bbac017037a176c2f181b70bda262c4d096df0dc210442ab863b0db237bcb0390151ef254cc4cc82d512e2166c37992a099435dd453942e586524e1442a87bd21fa0614089812705ca118c650578182265b92b41c7f10fe64b2640191eb2d054a962db8175252204e40cc80e90e6e03b4af092a4a3cb2cfc2b281271822060cae9927296e701a45b98b7116de113c20186770b3a56cc2ab863b16ea47941ed89bc9b83003c4c589a113225764ad989988fa31b6448f47c98db20cec15d86f30f9215bc929886710ca146c96447c98de60d8c3e48dc10fa15dfe0928184aefb2cc45ec80c717a55dee1d39290aef333540638b74976716dc2c790f50e6643a45d957778dba3452bbaca11018e29aa9b6d36d2cad) (q (ReplayFast.packedGroup 6 0x30eca13c3a7284d4c86aa18acd0ffa4c82ac3ca3d2a87550cac341c98a9a1b5c0e45587967e27caaa1c7fd2a8555b614482872e2d550e2b185a30b8a12c4ac98b3f24f628fc33b8a412a86291c34a8a91108a561aaa1c93b2e86167433b92bf148a28e41a3953b8ab61bcca77c6d928a152761bf8a9e8ffb53bc3fe922324f648f4a4e8c43182e2b3c4748c44a93b1ff42d18b3f2b2629142ce923d2446527456c8c210ab61bcc19a8866a93b167491e86ef2a362b44a4e855b10cd546e33b859d264e4c6e43b91eb0e411ff62b1927b2a362d0c2d18c250b3a564c5a586770e922d145a687fd264e2d1c43b86d72635546e93d951b167e28faa8dc5bb167e53d60638a44a9df2b342dd8c390ab628f4a778b41018e30c479195bd0e9230d461d95750716053c70254ef9872488c91e8c3b11d23052a4ecc19066a2b42a48d3f10d55512e32e96f7127950d6a0a9434a88f2d2c31d8b40a8873e5c76a82651f953e2613d95fc9e633e6c79882d71f1150fe2da8544a84704ccb05540b8bbe1c0c1658318a813546c50553ff83522b5a56fc02f15bd48a636e811926660c9c91453dbaca6387a9d9c4d509094e760eb83811f3d4e6e14a94f4a71b23240d288f6a6f70c04a7a5379807a04b29b6c04507f14d2e0d4893aa6870694564533d873648d20acc15f02b2151299dc1ed29e607ac2f0800901ad4cbe2ef864ca643068c49d531786da482a5d2c6f7026a0ddc15d8ba4a51f168c2e444b9a62e12e49475317986e12d4618530f95b206945a6530183462b5a97cd46d01514bae0d18b4aa5b709940279135081f032c3c287aa8157065c055840f01ed4b2614194dca58f05440158074a54b06d4053804b0ead4a862b09218a4fb1074017867b2d31464e01c9192a4f30134310820103bd48e610b9238a4db1fb43b98074a3cb08940ad835aa3c700fcaa151a3ad464e328a3c041147543d6014846915bd2f8e1e2822717c533d6321944b00e927362348a7693970dfc5c889cb1a36476c08991469397468c87a8d1706fe2e4409c910b0186166c4e689cb151658940718cf51a22529420184b910524b2441551db82ea511a8d1c37f172205d458c81a91a36168c96d9147a1ea4f9468b50f5876643d4b758d1aa1eb0dfc5c881750352525c58c50e1abb20fe2760c2811d81435630283e321174e740e2508783064f1c1e38740a02b4c840c24fefa69216349974fe381c24b627d5d30d0a893de61a6870106393cd634d93168adb12e42b694b5101221ec985456d8aa61bbc2b693c09e4f169c09385612e353b8e379832f05d2215a75ed1ef2b893a5688585b90032007cb68958901e9381636b86ef258d37e6a1f934a9bdf168426484809b8300fc0b142e58b360b9266ed341196302343a6442f885e581a638c3c31fbd12462d48490982349e40b54c0d8b5205d49af8184980f37b440c95d89807127c3564bd18b525bf424344318a8a10c40b54b6b871228d259dc1bd03720c5256fc5f925f11e3e311865b04ce1e3a4c3d16922a244d42e788348c5314e429685410a6618a411484310c95247e26084b718e9204e0178e048d7f41fc7ef82671f51189e1d380ef0e8e16242c684af0a82068224ec59b0dae451a04ac095220108ae09d933a81431b6c1a09342811b08ac04080a1011a4d043a485a325d2159435f862725225dec24e836b056a1f44093940910260edca3187da902704e4190832302d6261c04a92a509b9189e05080810c4e287235fc565085e581c97484c909a6189c046822b010202849a087490b461afc13082b5143a29fc17a87d10a965e0235fc6bf0b362e64bbd8c928d7f1afcbbd8b851732152c4098113123e061409e816f1d2a2dac1b684648d7f0ad45ad8c7b19261f442a586928c4f0234115808101424d043a485650b464ba431384d3099210bcb038a7f05ea0dc40b8854b0b365d4c4098a65022604f448f46279512189c1b8867714660cdcaf94627951255ec1b881710cee167443784652be6205c190977305a22ea417a93c3281629fa174c6d12c0e44aa115c6d12c0e0284895408196a60ba40408175085e581cbb6822a885f4ba426985650dc6518409386bf0bda4f9a115c565011a2d4c9a092e90b461d2405082e909a61324040817502ee16340b79607045605fc1b4891f19ba095c09e91a7085e189c7bc82d52029189e328863b05362e045b08b4f0b365d4a217cf270c76284a115d6070306044c092822b0c9e5b74601430f8aae5b92115d0750c764f945c040818aca4d0497485a30e9202340508b5305d2134c264842f030a049408f81270dc602042c285890e5e1ccc87492912eda08ac3718189104e0da41278487053652443288fef202a0d74843422ba5220614093812505660ad407b824103ea062412b8827049e553c24380b507fa524456f85db17a243d48f78063063e2d3c845830f1f5502062b2934125d2168c3a480a105d213240c281270dc602345a984d3085e2cec36c8185024a16dc9d982b518060acc0c4824f104e095c0fa824117a202041a78213235208ac94880f7169e3cd4845830f9dc63f8c310865922fd08ae2db87390e6e189c115858f180e115c07a422b9be21ac46fc4081830a04942db93b3056a300c159818904ae047c115816b010208546068701063a0c6cae5830f0596177c62d4c0d8b6e) (ReplayFast.packedGroup 6 0x15b41cf839707360dac48e8c6519320ef49ad8f2710ee324449ac6d923d6596a48fc6f7278124761cf80db0736295c1b588e98db24fea382c2592b8115b62b68705123a23a41cb839b073e247c6348c95190e1bcc2a6859b0dae19dca91871b022621bc4358817103a13f492690f70e12436c1ed8321178218d4a8e8ae8923f23a4382891d07360dac985887723d6247c490c59b2db1247e64085a32a36564c6444705923a23a4382839b073e0dac63e95b918e52476382839b24f6036c52648e98e0a0e6c0ba85a318f649542e3470587360e7c38280db14ad1c16382839707360dac4748c6726161bbc92588cc91d348c438283f18b360fc2466c54b0c764d12382c56d072e0e6c1cf8c63192a1c1492b8ae28e0b1bdc9188879103a2944649456d878651b22b5d36d0309104664d8c670b2e324c91883f1a3be4eb21dec39707360e7c6328c99192e23a457241218dba508206dc39b02420ef464b839f073604841de8c9901b60e5c632836b27a90ef6ac280db072e0e6c1cf836b0d5a0fc46348c610d2a1cac43c887b103a20246338411077a05d4a8d93cb18bd0fc6ac280db07360e7c1b58b3f07e2481c64d43f181b60dac2ad833528061bcc06d83350ab604cc1cd839f191e31f42d684030c760fc42b5886688234aa4791856d0822317cb7d8c728adb3184b7d8c748823156c34a914b18ba0cd487b904d25f22ee206dc39f0736036c574839715b60dac91895bb10ee15bc8f5925315cd048606d839b073e0dac090859708222ba446788cd26b621dc8f593ad15c643ec1558f11158d10461cf839b024210441938704882304841b592068243036c1cb839b15b615544aa89530b2e4fbc63181752222112c95d90fb06ce317c600812121f25b82090c95512a616f4b2584b1126a318206dc12102720e5c1cd839f06d6036c6348c6712aa442cb11962524ae030c6308c5d0ada319206dc12101b60e6c1cf836b0822326c37b891d0b261524490891f278124861cd896d06a24d7c490491d8736495c64b441187360e7c194841124ae1c1464c4411877e1bcc06d854d06d6247c7c685932781048606d839707360e7c4b7895312d61534918924b27b9036e1cd839f06d6036c09083211e4e1042382d7551935104664a8c930aa6500a090c0db027247f41cb839b073e0dac48f81210aa23c9c6318c950dee165c9e04121923a256c4ae886118ed036e09c839b0e0a036c09083c1123a1042090d46d255231da06dc705027247f41cb839b0b72259c4b48c79192249fc2b38091123a13bca4c812106a2465c06d80248e0b0e6c3828f2719211c16209841107824d02208c5b9073e0e6c1cb81390aca5b44ac2816b00f63e542f185ed12c61044382910e9f2b04e4a57856526213e3609c839b22161a2c782896726be4d84490d62d12413c162b2922d25d1247e09c891d0736383c48f8f0512ce25a463c8c8b096630346414f059c1e04e448e839b098a12f463a4e0f8272588a48fc4b1027224741cd839f0d1a52dca578113123e321c6429575190137ee6fd9176924705d49e5492187360bdc4918e0f037a06dc4909723036e06f41dc8f0492470e6c17b85d90022248c0e883bb004617acb8297229c1f383c9af83bb0305383e0ba839b073e0bdc7c6836b2576383c1b593cb25a20ef41dc80431f293e361cd839f06d60bdc7c683bd077207347cacf95240e2acc19292009f2b2ba45e081c1064e3d727c6c17507360e7c1b582f727964634707ce0f1e231bdc394887723d65b849038ae09c1f32549148ae8929f253c78881531c1d253e0a7814d1c7124d6b1180e3279d0bde17b82c5054a595a17bc9351f1a0b14175826103ae0bdc99d832507020d5c7ca42f7858a0c941cf836b058a075c7c6894f15b204ccaec8c5905ee156c3e28853268d253e1b582c503ae48c443c922705760bc249acf8d058a2324099833112961bcc152893503ae448c1b5839f05ee50a44a75123854a24d41628f8d11920cc40dc912307924e72891c1d707023e747d683b91f513e3609c93b9058a0bacb2b81d722460064011939f2dba25340f591a70c7a0aec7c65123858a04e49dc965703ae0bacb189651224649fc8d496951f2251ecb12569587824a42891c64f22460f2c7d9565182724ee417594f326ad58c6162832502724ee4b2b81d705d6247432791232c6215942b086e32ca2411c7cb874b073e4ceab2bc06b2e76303ab28c1bd037206dcb288934ac6304e49dc82c505d605ac0b3808729d646a40e696310bb617b449a86e12ca3075c1928f30ac6304e49888166ac171a5454855ff870a481e37b9206abdb18ec5d155d98dee1bcc62c55cd8c761f7aae5c4e707e1481e9188879244e04cc15d9206a8231b6c3799410ab570d349bf4bf3808a2fcaa22d38310f1202e20184b30d3251144059244a26f44dc05b55a185120acaac3c4b70cee1c84990c695152221923fed3210ffa49ec04685a3167e564c5228a3f148e546c520554381c20eaa990cc390ffa16ec990893b24ae2d040638c31296e28f2990c3b319ba1ff6aa18a3d2a861ff449d9321186248bc61c8069168256f461a85471e461b5c3a692bf2cb63054b74886aa643550c2dd86772b0e4c845a09585186612dcad0806b0d321af440a8846ab43550c9908b412b0e1ff449d8fe3182a55ec43291f923ee)))) (q (q (ReplayFast.packedGroup 6 0x1d7c443856711ca075a443c1a9110d1d7e3df873b010201e404a89d711e61d7c25e855328ce06a446f475f92e631743af4973905647aca1c48f393ae154c1ea89bd01222b6ca9e8635067623cc416881d0e161c4436d86f3130123cea33952513811efe39d808100f202542cb837f035225cc3df88c702ea4afc4b088f32b0e237a4b9c8b103ad239e47389e891cb007c00c85b902724a4488588e52da1239e27887252b2a4bec2d389da91cb0e9c07a48e18dae2ee23dfc5672b524e7a39dc0810f7e279404a807911ae31744ef856713ca0f6427883d7097a5494414882b23f247ac47089ed034e245c0ba813925221cecabd85a913911efe03c8b3f117901e603c8081012a1d543df88e513ca277c25e841091cb17ac2ec807901021d543df86df2dba2394a3e955d13b5239604a808100f21d543df84bd2b46165c2de882b23d6301438f47bf812a1efc4f289b9097a528c2cb882b23d655ec39089c90ce21694aa747bf8b4e2394aac88e70f7e236a472d6dd0db2518485e81a928f901e62d984f10b4601e4472890b82ea4bea472c0790102025447289b913da245c470887b1012452c0d189c911de52dc45e48e58bce178403c86a72dba02544728905123612ec31d86951852429c48484d7111d2396040807911ca01a40d18095110e18ec25d84030b5a0f542b289bd11862884ab986ef09ce5112472c5bb018e26ac0d188db296e22a203cc08100f2023446d89b90ab6558c4d881a30dae596c482886b257e2074b73897680f3020404a840311ca242cab184bb12e655944c680690c76243c03c8908931b16b448b89df13921674abd817127b125ce2d183d507b2179c2ec93a70d05249e7bf8ec304863fca485c08d2ac6168cb928011004604b49e348e5812a100c04685a30b5a007c00c88e511625c94ab1890b01ea0e9c866812f110e22f417a889f0c76572a485d10b2e2e14c43998c2491cb023444381a3111d235e0d488ee8ebf06a447241d7834e223a040c8a50102268c3af899f1216300449389a3012a557c633863d131a25cc2ab840309764d7442d91172502108403688d7296e075ca95490b93461d7c4cf890b18011d7e4d1809518be12f4600875f0b2a26540ba89608ebf268c4d386ef0aa64f041c283890ebd317e4d185530102249c04a84bd18be165c2de882d103a43dc4b98c678bce17847f186ab1fdd317e60089a298bb157ca5c475f92e63f8c4ac4081812a22943af88d70102267c25e89a317d7154c2cb95548103268c2d9856517d601a4480813901025b423afc9a318be25cc19a81330de631742ad8149114a02542d68c672dba2634201875f06aa36d2633c9a3012a557c4cf84bd0b2e3d3a62fcc5d114a268c04a85e7003e178462f84132dba30047f18959047e1aac34c8fed045a5b52630d521286e42d2204c1710811317e4d1855b114a263462f92bf1801317e04a955f133e12f42f389a30bc2269c35387530d2a4c8c858887d09aa485ca33899498bb22944d1809507aa0f5c31a863b131a557c049899f088e12f42af932d133530060348900810302044d14bb98e3e47ac94a4ae38a924b2a4ebc3d507b216a4aa349618b7213c44b049d5a19a550c88549d1916642724e7d46310ed265e09c8996935f05fc8a04997803e0064571497d8d2a21a24b0c5a925f5250636e91f0925f0cac1db490b8bce17ac38c85a32e4923861b9956e9163051400f80192b1203d4885485782664e54918469387aa0f642d4847e8a1f0aec1b68ffa812b275434989d7012a265c287890b257e25f43e4c36d0f91143e28788e1012a068c4cb46938a1e238404a89970d26273c458886b103a215c4ea48b18d26273c2cd871f0dae2752349c3d52ac2143c47080950d26265a42bc3470dde4932349c1a913a1143e04a850f1216275403488b08a1f1a4c28789d10aca16cc09c95e110ae25f4b96910b1d2a0c1478248578a1e27442d9856502721a4c17596d08d27143c04689d08a1f27541ea89bd139e02544cb86d706fe242c948836b0a1e12744eb450f812a265c1bf890b257e25f4379832f10ad11062b0850e83af167caac409583ae273c2f585d90d2625f437089d507aa42d44e885530db254542cb886f10d6485c40e85bd096211044a08341067e23844979559027a02542d295389283413c1e49028888327541ea83d706420d2c385892f0c6a190422089ae8d2751844ea83290de60f5485a87c313a1075e01185eb0596275400885e10bb2006427b86db21361a4c4be832905763ffc054892f03e245dc7c78f5103ae07044b0829d12811a4e4ea854d004617ac165859b17721a4c27b909b13aa1b6c00885d9180245741b390291e3e0b448044c019dea3be416882d51eb52ee64ea854d069a4fbc4704ae984465cc2571d29122160e6c07a4adb896254dca9c4a579cee3a241228e9e94a30dbc64c4a4d867e0d04562496384ae45aa4adc28122dd21a620183dd10d125562368eb2923b09348f1456d843e59021dec6890cba1a142e98611243a1aaa06dc0db072e0e6c1de8a488823165ca3843bd873e0e6c06d856d123a27d479383bd072e104248ec0db07360e7c1b5920714ad15b62b6839707360e7c1b58c65193224742cd8c911e4e481c572491d86d60e7c1cd856d19320e5c63286f70e5221dc8f5937d00d61244abd8c82877b) (q (ReplayFast.packedGroup 6 0x13bc3714f8f8dba1b646284f8d8cba1aaa7bcc15318f13dbe383810a9eb7161c2bc81849ea33d446cd44f389e60b6c1678d692d4636227a8c6092e193d3e14383c30e720eaa78fc5870af20622788c4f309ea0b2a782c58309de15e49b483f89df317cc301970d1b350766027826f03b13bde29496689deb16a42424ebb8eee02e274ac1a300dd39de2468e33a9ae1eac3c280ce99b74564047921892c3258466d4df38a9e548a6efc46d1bb902ae25380ab0941375e2e985d50d5136d62358dde99cf13bcb1a4ae38032007c07849cd8a9648aa4e5c5a926d125b653b84c314f925964b28eb9212611ac84f496988322732250c5b50a6612842c7496592ca42bc2348ec292cb119c2368eba92c3272c68e495f815a03c24aed2b11ede3bdc16e8f1e92b357dcb0948fb8d52473c8d9416d82da0ea2467c65b04ce537c8b1823289ff08544b0429386160a4c27f48918dae224244cc8cf11f6257c04a889891f7233c03c896d0b46558cac989652b662572467c96911322b8c4ac80790352069c4678e0f11f52b8e44c896900f2339c47d8ae3099e54dc0d288ce95c7226403c83d5243a257467388fb12d2257c1ea81a5119e26f44b28c0515c5339e44c807901c6036cb8b4c9581b64a42647c41d07c531f633b8a3e8fdf09b43f74765969e1d9263dc02f2d3125ce01d897298f300a4a734ba586462e9263bc03b21a931d609e8f7898d317f49f449d786525d5237ac9d70de91ffe2d087fe95c7165457143e58c0a0f92129c25322f9319e14a937a98bf197490d42c785f20b1a409c06710253176300919298531b1470349a787b2269a0f4c3a303d13006aa2807897d7425403c456d807e15b2336c0b30cd92ee694c807896a715246734adb8ac642b2510c669261127b61a292a293d3155c94649b18ab64d1a4d3d59d00f1265e2cd93ac931b0cec71943e580760f924c2c139293203724c0c15100e925de2d485a707fd25ce30294570389258602b92c892830434283892d808a04b2492c3ab01b60ec214bc2972991246e48d943b1529246e019846b0175242e088875885ab0b5416c8f80920316949a944e189ba556c27048f3a8d6280a473d3c9059523960e781cd0baa002c11e48d38db25dda461c5ff298922ce75d90af04923dda458c0cb113f1dfc3ba4875828a5af240dc5d725811efe1be932a8c4f1a943134791874e1a940778df90c4e1cbc9d5475f8b4a56c2372c0c713891a9e43c93268d171bcc099881a8c8b1b5c4d8414b8296240228ec59b1281052e0d488c6812f18fc940409587aa0f6426b85a1090102060d2891680f3025c0a589e5012a0f5403c89c9010205c40d288ef137a277c27385492a09020604b814b13ca025403c89c9122e020447785552c9620544154079812e01e44e88917116242720a5c079012e147404b80790b46179c2f587192e4a052a28ed2230297052c48b447f873e4a0a04bc68b0c8a11fc04b8079012a1b94353851d0aa6179c2ec874b0d0606940b888df11a60e0c09a86770f225414467839d1bad147635380950dca12f42a9868b0c8a11fc04b817100f222cc0d2874b11be0e6433b844f28ba5414414851d1bae200cb4d46a7812e274403c468b8d16191423f80970dca154caa08095097a05c42f385d90ebe275c34181a50d4d1d7e03c96dd2156274426d46e58c8a025c03c80c713a22712345c645012e1a2c37280c70ebd1b9604a8079012e11fc0b885531166069484e86a791be19dc6f995048d17025c23f864528fa0694a9f4645812e052c03c447f812e01e40a583d5137a01e423f868b06a24e7c1a68321012e063c04a95d50c8a5d544c046458c8a24944bb84bd23b111fe1ea89bd012e01e404a86a7029611fc46146a787aa26f45a986a7031e575425e841105e91a9e2f58023069a0e6416591d489e30d3491f447f8dde05c41ea83d911720bd42a9859309ce5804a829243096222b443b85a908fe47ac36b887483af0884b55409780f213c404b85b30b46075c911890a83af01e404b9563012a179c2f585e10bb2243c36f86d703ae2414b6e863b217a1d24353891b0d2a42ea0ebd55f111d025e04a8097122612f45f5409780f2007c00c808103ae0e7cb8b8097055a227a04bc07903ae48842a1839f012e1d14ab69406812f17642f0864900f2075c45892210dca0f5400880190f7e025c3e084e10d26449c47290a5127e0d9c83348e58c7a24b23dfc07903ae22c41cf80230bd648f416485e7003e3df411f87be9163179c2ec868309221a123dfc079213a0aac49f83c92bc5075e2f087bf0bb216e437285e70d4e17ac0ba84f125f652e436f85a903ad1efe37294b900f20ab4a1280950f7e007c00c9717113f0a8407a47bf86d622e425e88c30dde4f042c982f48dcb01e42f3801f0bc20064298922122164334353839b01ea0ab4372473b8a6248840ba85b909e21cea372c1750b7213c4372873b8b4e4bea372d09b02ea25840ebc5d90bc219242f3874b0d0630148904081804617ac03c923d059216e41ea80110bb226f49488139132e0e7c34596d101520ee40af91770dca24ca03cc08100f21cec0eb87bf11ca557c458927b113e22b4379832f2ac61e4c51048e592261d7c2dc817511ce4afc3e489849163557c458888e8f7f031c3af955f29611d7e45c89d71389075e03c80810f7e) (ReplayFast.packedGroup 6 0x24b42c385792b1e062206cd5e10a8a34c408085830af2120407e84430b8a161c27a80d91c6a30c426081010b0615e424084c52956335c68680e5094e038c6418b8d06f637548ab8de0986311a420c81010b0615e424080fd098a52ac66b8d0d01ca129c0718c83171a0dec69d91571a810366af085451a6204042c18579090203f422185c50b0e03646188de081b303f423480d91a82161c2bc8c318792062206cc2ab02020a942c1841919e231cc61894a901b2129c79b822d005534c608085830af2120407e84430b8a161c27a8d551a62354c20c8e3505561a246ac84671d2b19e46184e359352130c4d98ccd295633e407193671706068cbbf8b0c9353331c67889a90352069c5838b7d26be05926efc5b70b6a1ab26edc0292db536d62d292cc9b3b183410e864a9b37183410e864884bb184c12e90c69b332b244eb8ad69b2f0e045ac4d9592ba5a8c4ac4d93a0b6402c1ae8fde9b233d741688f529403130c500957a9a6b34d470f4d8facfa4e3a278c39909e24b726c6d3af0b790e36945918107192eae1938baa9b17423c81783c720b136261a081190db63c526c3c74924b136063058609243113c61a68c7509e2475408684ff02c535ce006809a9ad304f4b814d359a6a3e8a6b1c5610fed358636c86dd197d074e02181d2818b03143444d478f9a1f6269ac2071e6506860a280e1034133d626492cc98cf19dc971957a97570aec7fc492d925a377c6f24b1b9b0e35f40fc8d40957f0bac1ac49939ac6064c6ed4981841a319a496c4691b690a56317829503e520f610794ec9077538c3da475384c20ad22fbc7ed0efa0302279c16b025900ae2798d730ea600aa0efc62b0c1a1922015c4f31ae617dc8b5892d1a6a13cc6b985f7286e35a401581f50416086410e8d811b16365402686211076364420e89810ed245a40ef82eb05da07546c4483b89e6199c6b945f7925a13cc6b98d9b107a264c0fa820b043208746c08d8b1b2a17dc3838bab1b2a188469a804d1b2200bc20e8643107620fc8b4877103be0c9c03a499389e62cb46b9483d89e635cc2c38579107a362c4c98d950c1a3c1c0c549939ad213cc6b9883d1b1608648a28d9109f624b429b852902ca14cc294892d0c6a111c69a8d91083a13bc0a68b0a907b24b469a8d69005613cc6b984ef0a6e14a4190815102d2264c0fa820b043a36046ca804d0c4217dc383883d1b2245542098cf4932724b469a815109e635cc2c2858309de14cc29a91451b2213ec55f81fd041236046ca9517235e0a0caee8d99095e2c9434a8b1a925b13cc6b98f3f09e635cc3a9c2571b1919be020908289f3161c9aa44f389e6362c27c90a51eb513e669a87531ac2012c016892d082613e4a838ef889f319bc27c84f31b16089c4c9492d89e6362cac6866e8ea713e46c9866f1a6a00b48d78d8103f2013477c87a10ee201bc039814d082610646b48d91008a3c1227cc4f31b1619bc1138d35005a161429a84f9020246bc8cc8d811b1e07e477c879b22d23fec15a83cb0e822dac51144f989e6362c7f68d350cde13cc6c582270ea60ad427c8e948ea734d46b0866f09e6362c1138f4f053e351c051875303f23604a8682fb1b120b5c7a847539a6a00b47a7824129ca3be227ccd3503f236042798d8b0cde089c27c85850a6a0ad4aee87531b3919be6ca8d35005a081c77c87a10ee21dec27c8f4f048213cc6c5892d1b2619bc6cc8d9700e6012c0268d611b02084c14b4d978826351c6cb845d0176028c6b081012775365e69a841d1b22104c277936d1eb519be2798d8b1a6a00b41038ef90f421dc44968d930f3645a471a866f0d62365a71ac92d1b2601cc025804d1ac236046ce81011ff6084c1e582b4925b107c039804b009a35846c08213052e1ad46cc466580e6001405b44f99a6a13cc6c5866509f207d411382131b2a3604026802d1df21e843b884ef09ea01cc20e8d9100de05240a6892d1ad119be2778413083a364423d8d1e8ccb15e429483cb250913e669a84f30b0e16142c184ef0a6614d429b8f95056a41342588e95040e07e46ca8d81037218ac8d795dd050609fc3278e350cde35840cc84af1b1e10cc30481931b22366c17a8a1d143e285c27c86649d2b00b42c385371df21e6c3d091690ee23fec6b081990096282474a8a269df33d3c1208ef8a09b34d40168f4f0482264c8268ef99df2385a826cd930b0614cc3cd87a122d21dc47fd8d610952012c51684bb00e53fee130828905023664a6f8d809f2b351c69a8f950202136426b8d6101463fec103864f1b293fee0168f4f048213bca7187a11c2e07142f983f71b213e562bc85290b89264e69a85330a52081c0fc8d951b02193c31589929e9f14cc2948ffb209a3d3c0fa8f951a6a081c0fc8d951b02193c31582b709b2264e4c984429f2b3d3c0fa904d1ff60adc2bc8529020617127a7c4f31b163d3c01680371a6a42946b44f4f9f2a13bc89590ad09e6362c7fd8d9d209a429c6ca90950b763e54301893b058a385c112821305461e8469a8d8100d61dc40268e5f00e60bac1ba841f1b1e364c0808f4f1ac209cc6cc50ada09a351c29482491b2e48bc34450a78af2089c3279115056d429627784f52137056c9bc50958c42187c6c08d9904264ca2826cffb0eaa367263dc41d18f53fee2798d8b1fdb0f146c64f959b36))) (q (ReplayFast.packedGroup 6 0x2a4461187fb19e62c5c2018c8d171e3f8ca4f8c8501860e2479a4c8d826210248008c8510f21fd404b82a317d90e4e1c980c91e69308e54895bd0d1a13446878c232af621948fc872b27520e2c6468fe31729308e34684d10d2e0a946464a91ab7a56d434684d109622a4458f95ff19752a4634a87fb196e33cc58b86f7080615649278571267d1fee34a859d0cee113c54887fb10ca308a800c38b2add025e2ac806d012d336ea0a8cdb2c8258324c2c5db28ca30c20bdc985078205ea7fdc55d2cfa1be46184fed80be14cc2c784a12edd3f8684583e4926706f40db89329f8707ec7c94fbb9ca23db410390769c7f091c71f4f9b9c8208047cd4a57931a0ce419b8ac286870d0c7e68a5704863d627cac98d219535666ac90011ea60b7480e4f8b8bae4cba7b8c35126c135666ac8f5d05ae413a619c57b0afe02d2253c3d707b2129c03c49cd8b32273225cc4b9189230f425f8c3296b358ec5ac8389173d1b3e2d68f8a858717b437e802505861b3a06bd36301ad3d4609e916103c65af418e810d256d3bfe11b95fd0162066277ecefd1dfe3f3c16c8fba9dfb3bf478082d11f853bf616f82d31df93d3e86385d72d453d1611c82370baa457a7a0d43524313646ba08d911df53cbe5a68c210576521a6bac2d31ae93c667978f179e2e0b7416f8efa9e2f3c5c1708f5c9e2b00fc0e64f07828e0b1241ec62b29da20f263ac39918e93be62198bc6907b04f4880864e8b0b0c54317883c82fb1614b8440f580a603dc07a817d250624c25e0c63129d92a1672d84dc94670bd4aba8a34828f2a140a383c3053a0aac1538a23178251b417a8a33073228d41f893a897830a9c1558a851412051c1dd94cd1462584417a8bc1144a27640854bc185560a741dd82a72c220bd42a4859314460dac1cc8a3502164ea437786db10ee4f0487e84b125a6247a562d46d268204b2542c147158a0eec5424ac5828e0e7c1cb82ab054e2b1451a8a252bfe27c2562c14701b60e7c15582a7146a28c49d4887d242e1244793891f2a4a0bd2559c0c7021528ae2c5857f2d01247e2618a2a907b07b40f787012d1d051e56283c9123e0a7415582a715662f040c18bf9028e288c51283812415051e02191770ba6023c4218315107a07bc0a383192232533485a92ce97f3010cb5185d722ed2f065628ab307924f2494881750306010c8cf4ab3854e0aac14e891f17822fe45598a23070228925fcca23070e28225e0cac50792247c5b54bbf8652497a5b5d01f1ebe2dac16e82db20b2459c78c4b6ba03e3d7c1679002958b247c1b383cc95674f240a2819f10ea502c8b7491f87962b14a36891f078a0a74153934128e62dac3718ab307122fe45ddc6dd21012ace5598bbf17822eec08c957496d759e42be93cc958b247c1df83cb053a0aac1538a23158a0d5c9488a32958b0d34a66920516d616348e6491f85560a9c48f834d158a48f4a664ac5854e0aac1e583bf123e0d3491e832102162b14b3c857d0b8e3be2562cf070215247e1df83cb054e3c5448f8357250615fc92c491f877e3c549488f15077e0f2c14e82ab054e1244b8b8f411446247c56288f30d2e4214a24908c923f28945188a2b146a15542cb84c3123d3d06a1e8f15854e0aac5194f07a99a51b451a89f105ea156c7024f0581d24c3277cc64f2bea422275ac08702c53a562c4873d095d3a363a685c89cf7462c0928aba9c6b16949c44a33944a28cc3e38a089bd324ac4354de582ea4aea045c3510116058a6f1c1392e95377606d92829bab1c9c91986b89b0b13242d085c89af3166c1a3870f8dde1c3a287c3230a1d356616782d31f012d3e873968a9237092448d4765969e1d941c0838716bd26a64d48d591e8a091c73d4d598492091474649a99d6a3dc41218fe0865726a4898832a8687295c12382491e810cae1a1832b15e934f619b83b69a7705141d09364986342d48dd96f4963755f458d81a90346286a58dca71034a284255bc5fd006a0f824d4c9a9156e44c456149a993522f0c19a8bd893530cb48988bcc81b3184c12c91e308f634ea044c5452bc2036458d8089135201147ad49a98b0e15e469e8184811303f408085790b0613d40b2816b008a3c144d48449090a30c40448d5c9863161c2bc8d58963703642a28579020203f42c3858309de5784618845d090a53040158d3b1eb601147828413089234f40a4816b1636356612d8188963746bc07e84f50112350405280291636355675d876a96372c6c03b4089844e0f2c1579405011134f6277961e9a7709648aa9145043a1122698c5fb040e385a618c0d90a8a15e408080fd0b0e4cd44d4c4ef2b923c12496c04d03f201ca1bdc65b04ce08ca06cc0fd020215142c185792bc2110c2408d3101b2377469e837b054a0ab415589a91bc61074618892d1d2a3792618d4c1005633c48b78d85040230c41628de9048624f43098d7899e3174ca814c318402099c6ed49a9820203f422182ad0c9d0dee07e81010a8a036469e8ddd2bc234c42c185790902110c2e2837b135210746f180fd020234f48d78d851bba00d42c185790902110c6188de919e2379432781f5043a5dac6bc4cf1a35e3614a60802b18e635e412c95df1b3931ce05281f90486233a618c6251b3a35e40fc976b1bca181c49e82a90c950dee08085452bc234c42c185790902) (q (ReplayFast.packedGroup 6 0xb3c8024d279ed23abc1218fdc8a2315846938510a1cf1214082845724cd439633b8396a1c71b744e64cf58b42096c67a50d5ab5e4c92428c879244e21423fdc4b70ff51f56377869521aa100c3ea50d58dde16bc31d86a708064e0a439c51910e6219285dcb912b662e1a856cae91ca1429e33b8cd8a14b0504b19509580f2038c6004a4986da2922845c7c914c50c761ad8297063924be57683dd15dd1d9e87b8767125d421619792932dcd420e379832f11d91cb6396837d23ad413625b95f0a0071674ac34e5f83f2397a7f7c4a7254d295e1d98a5686570ecc1954fe387961d52647c5f9191d246e051891a9e6b0404a244e058a9a3812698c02d1a612ade2368ab683430e840d04c69805e31a2604c05d18112ac61448101156118ce01486329bd32cec9b544318ace10c25a9c59316a507262cd81c8893316d424c4d8d870a56ea230c14908c11a2e2ad868a94a30dcc5284d81814e4b6a050c1190141358e6f4957a9a8f0dfc4f74d278d92358a630c66718c1345e68b8ba09a4736043234d17971e561c5ca44b3889e12ca68acb9508062e122b8c3d707b215c2215c42b013512ce259910c9a2713bc37c91649a1f12a403c4bdd8cee2f72685d14d0d0925be19c8aac8b5b16b49b7489992de22640124cef827601ec0b54cd58a8a18c4bb04cbb8b42097c243848509a64552659c3a12aa132363039238819312ec0644c898b4233d2640c54317d530fe11d800b03a130f638083a52a5d035e1d38627279201e406b4627874e189c0778543033d308e38083a517d71d543a24be58bbe2f92565c6a500f24832524c36f1491210656580f68f770aec42093d70f76146c28c90e297d3040c2414be786460d8a5f2c5e50d55025e25d809697bb130c35e4a2f8afa28ba252c3a5028a1c042db84d326923fbc0cf85870b1a12948e685c10a892f6e34b86bc9717293435690c09627477c9d44a4d9a461a5434b8c889383178c2f486aa937f586426f478789765132374c5971b190d8e1b682bb076e351c1b145918122559a064c0c90dd115c62578078892b027c7214397937e33542c88d17092a26fc66a85711716164468b83971a2632cc37b859703522c4c3c382f4937f2f6c5ee8b8a8f0f4a441b581390b22345c1cb8d13138226fc52696252c461e1c9e04bdb8b22345c1c583971a2623a468a4a85871605c4add45919a2a0e5c68985970b222e2c2b88cd5034a2c4c17a87c724a632cc4378d69242e2a122c8c591162634541cb8d1325220e945ed45918b222f761cb8d131a2a48f45edc9d719652a1691d8cee8b230e5c68981a919a90e5e2c883971a2a1d2454245918b222e2c68b8bdd19aa495c91e8bdb16252f761d9874d072f4d04589839719aa34542ad834717ba345c24a8cb31cb60de4af68cee97bb34541cb8a8599aa16445c592bf0f9232ca1cbd341162616445c592231a2e0e5c2e585c91a2a158c2bf8cef240a18ec92e8cb2872f16445c583971902036ca1780e101de2a121cbc5911716488c68b934116262f741cb942e97bb16445c592231a2e1a5c1308c0326822c4c1c4908d072f0e5c5edd5ff1965164617a857119aa2f6c5898bdd1a2e361c3a4857d0b224aa4b3c8cb317ca21ac155937d187d2f966778d150c76155c40e928b055a2fa25eecd1517b62c4c2b285b10dde2cfc9748cef0962134431d96c11a152f6e68a8bdb17d20bd45ee92a919de01b432085a30c9e17240818e6497bb2f6c5f4857119aa1d2468b8d150ab60d24b5a4bdb8ae2335415682f4949b27044df85510aaa33bcb128b128f0f1e1c6774495949a12546404a4d85ea3f8c5264495892a29365c5857186fe345224ac2f50d2e12542b88d12892b27044df84951626159493092e8892b56146858b3f19de100c5ed887b1012156424a84b114992f6e8fb872b19660dacb964571938226fc2cb81a9162604e41b996252c461cac6778d0b2d9221f224ac48f092a15c4061933f221605146594a4d8e4a168c1d98e8c901f41c47b282491d551f562b8924e8e37155c32083ed00da203c42d417b8d1a134425895bd2b6a29340bd86d90dde2f6c1568be5067e2f9c2ce87fb0e362f7443585570c761f525f3c6ef23a22f9c34a8dd497cb56d42cf95bd055a2f6c526817b15223fec34684d1096251b45f291d117fd2f9636c859f0aba16743fd871b10d62074495892917b92f6eada95bd0d1a1344526817b055a19dc37786d923a22f9419f8be717b6155c3ea86a697cb19dc33c86d90e16214c8fc9327055630f2526d5bd2e3e29341558c8c949b2f945f595b52b7a167c7fd868d2e3e51b42ae82ad0796040c1e495ab149a40925f2cbeb2b6a56f42cf8a911ff61a34b8f855d055a336c6118c9b02060aac646967517c9326e1e5946c97cb308c36c8bef17ca59dc2ce965c991b19e433b8c4498470cfc1948bce97d756f4b8f8d1d0cee2faa5ffd041078e41c25f5d71f0d1a134469395bd1a3a113cada8d09080612c41568bff0c7e4c4c34c82a519352a462cf855d21ca3604618417bab6a56f44c2971f17d61a34268946d0aba2a440bd8c231a1e2e542ce8677191a32ec08195aa991b4c6c8f94c238d1a56d4ade8a9109621a543fd8cf30806308c65b86f7249e15ccade855d28da1a34b8f8beb2b6a26140bd8b8f072256ea611d71d15231a3425895bd2b6a) (ReplayFast.packedGroup 6 0x4bc47d40e980a2137c080805109be0df426d807901b6063c9ab80e90127104c19581f5012639440768153200103b63cb81ac81d3444406d899d0896060c67181132296555c674405186fa05d4028962301c6150471584a906fa01440718175033a588c0a280db031e03a4076812f853e2dda074c4cf1dc2150c2a0848b1ba63a54a56873f1f52125c0278ce72d662ddc83282411d6600d405180b7113e0332028c0512ea204bc83781f300a2036c53880e9056a4f0c4798a53152e0d1c54c86ef0e5907ce54384c112d9014607480db025e41bc53880ed01de4d5c130848b02ea01442608a86825f036c07484e3082607cc1cd80ef26ae5d44130848b02ea01467708dcd1ba206740cc8a9706d604bc9fa8a030ab62a64531957310f22074913852700a208aa1cdc0ef26ae5d446518b012bfe33aa115c133066a4a2487b97130c6e10120f9c0e901b605d40768145033245f452940ed8756416c528869b071231b2074c1f301b603a4924906f11e629c48918a9681d307cc0ba879101b6492452980ed045603a4a24871519ad03b6b8b90cd28923202074c0db02ea1e440f98a532492138c11580e928921c54076839a8e2b41fc529832b152e2ff48158227042641dc35f86b1223641f21cdc99d133e328c6748b010de60cd42ad914b0b3a51443c986d10e2a338a115c4e3080e05d477081991d2a52b47d482651fbe20dc8a0907c83e7036c1158139185a2a1c94883a503e641bc26088b9116a3af44b641f3827230b494883a5045605d48fa93570f22036c6e784e32892159c95986eb0dfe07cc3e8839b19051f469ab86bf03765cdc2f382b523de1f421cdcc6d192e3194648832f0f25036e1cd8f7d01b620c447dc6ad20fe23ec34b8c8a91f7349434c8c9881b70e6c7be9111247a05d407196212e2e300447d84cf01b6279c68d844b2d6634ac83248fb81c6588c2a084a90af647fa1cdc4df073648f441888fb20de23cc64a8a9891f720c40ba8191247a2a6406d905b052b0e2447d40db81b61a5c83f849f1dc206640a182951f5209947ef8fc1049a0efc8af8146992b57fc53148fb870a319234dccc50702326223fc1f91f510e6e0ba9291192a04e49ab847f073623ecb1186ad20fe040483791811a361a6c6865181896e1a5c69244df89be41bc5468a8691f72a1c54b8f2711f60bd28bed44920fe1a5c54c49c393862c3a195c32b22f70d648154d2f9a36031c6974d2b9a560f74683516f80da29f28b6c0c7150d459657d80c71605458e50280c713f9455e509863b1439448e1a3900186aa40aa570cae1018e2b9a6c7c2431d6532d60638a8a98fb13fc7d44b59964e34bcaff8cc29567198c8b691bd047d197e896858e86fb0df432f8ab326822ddc8ab8b9d2c5a044c0939557172d2ace32f837d16b24d0455980c718fa2a5a559c4f115652d6632f837d26822ddc1558a87018e34bc33b8b5920f923ee33b86d720fa59b4840465f86fa197c9a0915720fa363c5ce465f86fa4d0432f80690306049c3718bbb1a51197e54380c721a50df61be88fb196a197c5bb82ab14353466360863d028d32d647d837d0cbe255463ec2ab16ef1a24898907c956732d43e38d1892ab2a1c06393f28cbf396c612852f22c6459483e86892d0e197c4aa82a70c262aca4aac6892d0e0a9c8bd48fb91f62ddc63e895522ae41f46c790c892ab51b495496b312aa41945538aa907ba2a924aad2a928da5acc83290012246255483e5123a8da59b4bb69080a0030e5c5be8b8f124218ec1a38d178dae57e263ecb7711f601a40d1900121912dde47d8d1718fa2dda68bc8fb18fa335c0638ce891f72c6ca3688fb1a2e396c50a8a1d05ea56cc5094d1783462d566a38a0491f72c6ca3688fb1cb65acc5aa48fb94d651b472d96b320ca031cbad437da24645bc1be946d255231f48be93f111f6345c85d8b9a9a2f0dcc2ce90031a2e12745c948fb972223ec5c7849d072d45f603481a320034aa4a3696b320ca2c3c58b83dd164531f6954946d2d6631f483280692001403e83e8d1f20c931f6954946d2d6641946678cd907ba33925aad00120c923ee4b0838b06e62dc21bed12322de51b42d18e5b2d66172494290650a5e14c45aa907d0d125a14b3996c52d0e09041be8eb31eda3f7c0528ab303ea0a6c0e283af11f61e6c82d907f22a209aca6c4ab3a0ee027c3288fbb15652d562d192850a6214bca368e5b2d6641942e48c7d12aa0df64b0900f05360ebc82d838b16e20df45aa500f9b9e374c807917bab7e41da8b7d12322de458e954817b05560ab4344916320f945be891916520fa1a241539673028e396cb43809f1f7545968b28c7d8cf231f28b2d46d054e396c8b1d6b30c9e419483b89552b7d448e89191632d122a645acd6850d120a74b398b5911f6416c83f86972e1d458e891907d22620aac8a05161a2da45ea8afd02b1eda554c10184ff1ca1455e33b8b8ca28319dc54351239636448c8a0829f0d11450683e91312282448a8a5c67719ad450614f8b1aa26319e433b8c40a2470ebc5ac905aa17742ec5d047198bae46e2335c66b0e3144660348aa2a00353fc5b846cf8d9e21dc80048e18a962b5c377863b11c1443674c8f5504863f1a87dce991eaa09248124d0b8df2342a645c69519153c5678a81cd0086058a87cc5610cce50d49504fdd9ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ee83e8f6d04923aca1cdd07f20fa0e6c44fc6b120ed21fe759883b806646521cdd07d073642b4759907f00a21174014883b043a09348a9483b9fbe029405f877522a246c4a7b8ee1235e1afa1cdd07f20fa0e6c72882290d665aa48374837845218ac13b94ec8fa308a4b54439b9eda17fc83f802d1d661f447d491af07363b847ef9501231d1f46016805108ba07e489294c487373db401691af042e09dc3158ee12a1a463c3bc879f152a080c324902b0c120e6a3cbc24118bd1d8ea6b87578ec602e238ac84320c9073612081cc8cdf014c38a4223887e088a2fbc02901463554b954497805a1e5a23fc5fd291d0c4ea45945c86130c0482d411586121512028c31320ca014430881150bee0c4c83280510c223acc7b684970626419408a949520ee014433785a700820f542fd8eb30066068405b87790f3e385c0fd8fa90372015c91b41158626419408a805104b2199a08ac31320ca014423f81148ccb00a4332447f9d663944308841308fe3db424bc243204e3f7a23fceb303423db401480b70ef21dd43cf876d22a234c483b847f1dc246bc4968fa888ff409c7ef8eb32e5646c40fa87a920fd01461899065022a41f40288435292a11fc8374051a0fa045418990651d66125c02884338482199a028c31320ca3acc08a84971ca201442dd87d120de10cc83b87570626419430c80471d6600a408a8413231e1de43b6972b03ea45da3e8c31320ca3acc08a84970c32011c7288029082611ac06087790eda45dc0fa820b2e5201347d446658ef61dc433244979eda0924728802900a216ec24b906f086641dc69887a10ef6463c3abcee11e6a1f4224bcf6d049217fc728802908d61acc060907f0ef21e7c70b81f51f76182c3d4431386261d5c24b907d1063184c2fbc25923c5125e1898757022a104c75984970bee41bc21f90771062090479f48318bfa01442dd83e10d62028c83f8f351dc117de2fb8241048e478ca858fdf0baa41dc89d8ee10c63028c26f45f78bfa0f8435980a5014641fc7ef8ee1087b093414843139d6604543ab85f720fa3db418982432d8a3f7a189ceb3022a1d5c2fb907d03423db43028035082601442dd83e108d241bc21f843d20ee5b147ef883120fe0c4c770883b23610c4e6e78dd300a60c4c0fa820503f640ac7d4895b050207ac18386308627196c6e78dd3038a1e6c8b491510f1e08cc7d4826104d608544ad94f320b60c4c31848319e6a13fc7708fa903f6261c3cd81c487c300d4bb383e08bef3db401a8413092e2adc12485f68fa31ac483f47578eae59cc3ab8e511d6600d408a841320fa11b455b87ed0efa1dcc0608241048e3f7c8a78fa90fa241dc100972b1dc21ac4148907e8fa3183410e81d10f27010c0c147579ca23acc01a811508263db4302875720fa0f7c0d0879320ee1e5ea728d308f27068405b87790f3e53140fc91b71f511e4623494c68eaf3db4728803508da2adc12489730fda3eec0fc877d1f52463c8d78ee08e2b03fc04d42238c4a088c9554637898618da386c57b2df918a65eb809e89bf105c3864115822a3acc02885bb0e5a41bca5484df0e2a41f431b81a101fa060cb39803d1eda28ec8328605298e105c83b82290c0e484c31484ac8e5b040c2714715822a3acc23f805108d618dc07e8ee10146525483285fd098a531a386c469081b17e4a6342b78bea11b4bb241159ca23acc02885bb081a045483b82b720de138c08081831dc2012c386938b20c91c36b398e51083a39447b682ef101a0f7e1208688856f3acc20681a1022a41dc728870d08d20adc1ef90648e1b00a405c86b50ef241fc3cf87eb21ea41948ac86111eda24f41208d308343029405181a11fbd0456728802900a216ec303902724723f7c7d480a5009a045483784e309b604042458ee104ca033c3c08777231e09041218cf11b3a3db208ac0510986394430392391f5201348138fdf014a06d401480b90ef21dd43f5876d022a419468f83df831a28ea08ace51079e10641ef875707c201cc03881150c020bbc790908104b250da206ce511d6601442dd907d0e1a103483784db0202122c0c18ee10e2a1cb4236906522b25acc88391bb0246175cb1f472da0ee028c728804b0052014405c87790eea1fac3b6877f15be033483281a522b23eec63c471580a21c340808ee10b76136c245871508da2fcc832471581463944025802900a202e43bc87750eda1dfc06681a518f207d4327440da0fa103423fc6b720ed103602894a9096241f423f82410492091c7b68fdf1b3a3e248a1840c88ff11ac01480c10ef21e7c3f58c6920ca45643058f6d247217fc23f94be8e1b16ec271906f08d618de2628a7689bf11ac234907d228e419224bc46b08da41bc21a906485df39447b68fbb03f2181c91c8fa883b30bbc0ec440585de4b7a1cdc2fb282d0df619d896e8657270c55242b788d611a480741ad965a060a0d0d4c11dc104be24f937481db55cc43f87e324c903a607083a7285d036e12082b681275cfc83b405186fa05d499c837d01b6014426f80e901da137ca13832b20de05d40978079034208ac0499625035a03f47288b7702a60aa48bd432b8bc606e40dd85e912ce1aac35f4093831e4d5c049422ba95633e42608d0c835b2c7458a41a18e1a335a074c37d02ea014426f80e9025f06849a488fa81db) (q (ReplayFast.packedGroup 6 0x5ca2640c1fd20492f7e21a8bde963b19b435691cf05222c7263ec57d22f131b62be933098d315fc9a74c5f853a0a840d64c5d8b524ec261fc60d22e130b67148c039c9a2ff61238e0297e757943574b7783ee40925b3c41912d92c7631684a894ef127c8d64a5394a64f6c7c94a5394a607e4b298f5494a738540fb8e38881b174c206496f8b5259aa3b1c76312de408c0fb8f64947728ec82f841f1c8d28ee20b84191c9525be4b7876292e725cc4cfcf651c2a08247aa497392e6080c1028e4a9303263452b833d160525ce81182071c7125be0ff81fb1ea91e3e3c78d3492cf339c373489f84923a9243fc1eb03da004ca88483bae221cfa41cd7110e851e3e3c781fb040238523c7cf651c9607e47d147639f463ccc1028f928e2b41a47b182491d510ade05182b68c9b4e1c673464b8c4a473a2fbd1591b6a4552263c2410471127e2dc8faa887b4c34885440da59e07ba1f2c01304750bbe3f58c5c84d700fca8940bd817a000c0604223a8da45545e8422184425aac0c141a18b464d040c1818928da04be0bb812c822f4d0472d809e81eb45443c740f18c3e188c7d140bf88260fea028c4130c9900ee135803b01e220c412c86131ca2570483b805103ea08040e88fa900124b22028c26b007603c412c95c120ee20c4728805108ba3acc0d08029017e3ea402680f508f641bc20f80b92dde01ca07ac05108ba00ec078825910625704206907681e309ac01d80511eda03c40fa80f51ca213fc7d481fb2af241da07acf6d0cba019c0fc8fbb05de3ea431291af21e24e8a078cf6d007609ac028845d01e2394407a8fdf1d6600cc121883b0ef21e7c70b81c50bf6419483b82290872484a07ac03b04d6094413e964e81e33db4135803b00a21174033802d01e23ea402680f51fbe3acc121883b10fe1de483b876d0c0e1894b94841307ca467481540f5807609ac12894c11dc23acc62f85f681e33db4033826b00760144141862f1f1a114c07894c303de085c83b88391fbe363c43f40f1807609ac31782831f1a01449d284c71d663b8464685f6807741f401d9077025e09ac21e8e5109fe3ea4078811703ea014483e8eb308ba040c07a82231dc23f7c0518265048e53dc3da877b017910f608b81f501e20144135907d007641dc759845d005208041048fa920560a5c8a789811dc23f7c82d82470d86456c134411781e209ac83e803b20ee3acc08b8e5109fe3ea4310812f09fe3ea410d810301ea3b841118fdf07371964123917e8447093413e82b081eb040c144849f1562300c15a839f01e9045e83e803b20ee045c097c6b720dd045e01d9077022e3ea4310805104d63acc01480f108ba04bc77080a301721de43b087e5226a09847ef8197849a3d2a097c26b00a241f401d90771d6600a4078845d1b9e374c1448ab1180610f47ef86c30ef21d843f587e515be098c832905b08e611e40cb873d0b1d045e135907d007641dc75980f104160a5c8a78ee11fbe029c15b871481e300ec83b826b1eda045c7dd81fb18f902fe03382830c5e082c0f7914500924194b9f8adf005e52ea01dd07d04d601443128eb30ec600ec6ce822304d607d4306889f1fbe18946ce841300a2117401486c30ef21fac55b871480771d8c0fa805107363ea4759907d08ba3db412481f91ca200ec7ef825f0cb2029441d877522a220d4a7b8ee104c203f4158403b87363ea43b18f6d03f23944028826b1d6600cc83e824922be07d4312845d04fa35440788ee121e2013c051864b017e182c3bc803b20c903c613e8d5108a6473c07e8053025e02b415a80f1266e12123b1c05104d60e6c7d48eb30c4a41f408b8f6d0c1a08746ce889f1fbe1d8c111ce51044610e4241476380a2117402680290ec61de4361489f849a09f43348c3e8ec7104c3b69728822f0144759907d08ba09240199768807700ec08b4757805a53143d0877107c91c161138f0705690f9602694d4873709ac31280510506085c0f780130c92175430686ab08a6530c35784cb04be0ac2135c05108ba41fc1cd826b106239441f290770e0a3ea41008eb3034200a43b18ee129821afc3ab94de8ec700a43b1470587ca41dc1cd826b10620964028845d04164514206ceb320ca5cfc0d0840c87cb0e6c382826b87363db413583e51dc25304a3c43e59eda0f9483b889f1f5207ec1cd907f00a21174a6b87a70eee3acc0d080330171227e7b6826b28f23db444f839b00a209dc8fd892d81624f2a2fbd07700a211747288fbb0bee107cb9f847b20dd0f961358f6d07ca51e2135cf6d00a2117449690770bf6259c7ef826b1f5207ec7598309907650eca5f426b873621fc728907f0cb6227c028845d042a0b14102902b1d66068441d877522a246c41198ee104c209ac18494f290ff014422e8d3110fe1e824b3cf6d125a41dc2fd839b20fe530477088391f5207eca6b87a70f3a52fc759492d9eda0e6c83f805108ba0f947ef865b125a1afc75981a116ce20ea496d07f00a211748d78ee123621ed443fc77b10fd0f961cd8f6d113e198c90d41178fd606c41e783e5000e13dc083811721363c8244fc39b20fe014422e824104a23acc7ef81a10cb620ec3bc87750f3e454411991b10d7e09ac770905b235e41dc2fd8d31297e39440fa820501fa4664815439b8736090483f892d20fa570444f492d8736) (ReplayFast.packedGroup 6 0x1a7c2ae85a306d206bc0348498835f2de46678ce10262102414f8c6e818311d459f8573011a0f242d181730b76435c371898f031e05d495f83551c8206bc3ca877714ee15ac1b49039048200bc75080b7018211b4052904904aa3f3a53bc45d06d23a8412080bc931f15cc0b983c908ea023438d898f14ed10566728ccf18de338420a8cd8931f2cfc0348b6f131e2dd238dd119160511d638d8573257e02341e48173114a29cc4fc8a590de62bc417a835506d23c1c36c82bb08ea5bd48d48ffe95e31bcc2cd80a095c3031c1cb4a77a7da339238dc3c902e616ec6508173079215cc046836913f249ec5088a7314d21b6431d86730e161574346885314f612c44018a6d0e360324513829b1495263e31d88959a2e2482413c38b07122d423fcd143047a121c2ea8c268fbf17547df47c599b201a45b8447388e653ec65347bb8c9a29d239bd29d14e519d62778d0a8ce70bd49f689f88c9b0e2c508457387921d32239c38b08e5143ea8f90a489770aa444a449996de358c5b84473870a2d7a22cc6d7072d105634c886886bf2c5cb858aa6861f19dc33c8b4306fe310a178d5bd09ae48bc2d1867282e70ecc3fc817506be2cfcac2874d19ba4d24a13971506aa035491784d72b7a4b442a38e951c921b8c08991a906d20dac1548257076e53cc3ed87dd1e6243f440e81730b364bc20b9c1730cea52145fb4173995a32e425d847281ab0ecc66e817526920d54b8a94272b0a2cfc2d183690482061408991a901aa10542ce82f102e612dc2608cf7245232aa178c30f0a1e12620b9c6770b3a05cc36e845882e711cca9d8c931a42340415d87df05e205ca239ccad197e32e4ae68c62882b10549f6839681ab05d42d183b306d2061466e83552e2a561403c9111167e16cc277855d1bca1a345488985096257ac06e80d506d60aa41278061076e1f6c3ee8815103a105423995bf2512510c6424473996e24ac654435f8ff205d42d183b30e9a33749a4971506be49ec0c2811308e63a9418784990b36143e36e87ba89331f24591430f95ea2bc41878aec88e71fe40ba83b30e9a4d2466e85a306d20d7c0c291a91ed601e41aa85b30d1a11d485a847319ce1ccc24c850f13ed12663fc83b30e9a33740ba934906d20d7c2d18f6b00f211d40c291a906aa126223ac68d02ea168c0c2927b0b6651945e385730d0211d4326457382ea168c0c2812b01ae157427785b31c6a31b4986843d1fda433439b8a7689331a34258927b02ea4d242d990b507b611cc67387332e2e030c2878a6514b6297c2ad863b08065a0c210435f86be0ecc3fc874d19ba05d49a497150932105433b82f513ee0724502449985ea44ac2118459a5aa4cca1afc3b30ff21d3466e817526925c541aa85a30b66157468984592b260d7c8ed4415962e1f24577435fa352108c33b8ffd1b720aec33b859d14ca297c36c841506be57ca22cc68d2ac605d42d185b309ba26140c2812b08b24334782971688b313bc0ba873319ce126422c843c88472a241b1c7c914b90bc620e8e2e82e70db415d855908060ce41b183b70ae605cc3ec87dd0f8a1f3440187f505e20d842478097119e108a3fcc3b319ba168c1d984710ff248bc26b95bd020a19ce1b4882719ea0a7c6348c7d030a447433947f9967e0ecc2dd87f9100201a44e18b1706d255ec432886f1006205c4c78b1f0d3e438c591498f81920a7c5704801954e0df455691132bf51fe659f83b306720da40d187f90d1a1b8cbb682a906b6193c7bc47f9896213442d687f9170a263c1548b328ff30ce4b488b952af621bc3fc809705522ce22d6c4ad16fa2e2436c871b05522cd2238cb5508e249ec1d9833906d2374c1bf86d922ae284c38593ed10b60bd488b855d0d1a29ec2588a170fbe025c506829b141111c62dd844f1b9d11bea4e8ad6889f168c1d9833906d209046e9837f0db2156c444888d142a579c2ce867727da2194437886b28a20bd44018801103a148428f86f10dda1a3438584b10c72455cac98a17089e16b4247846f08e205cc3488035263202da51fca3f29ea282a7bcc65120893dae22984c914f64bfc74687311ded3cd679a886e9ec727dc0d18a0e9e6b205c87144ad83462e3a072c0e509a212b2181c30306a9224640b88909e4301a45b78b752b662dc2783c55b14d61674b264ee1a7da340275ec6ef2292491a759c49d2b720e5a752d3ed05e938fe2ce83969c571bbc715930a9c4f45945514e019c0238fc7134e958b46433429885c49c93168c98385c49c5721e440e89b09c2328146e9c1a3143915ee0d18d79143d12b625684ab0a5a15ec2e24dd194fe01b45024dcfa2c627ba387c59b0e1d34962618a6a9477198c128827707ca1a12183ca3b1a49045618381149b9b117405c426d9ed23b1c1368f429b6b3b441218ec69a3f347c7014c8f805e323a69ac0a3092d1d763ae876a9a57043c8d34d25a0ce392420e905c845752a41154d1f9c52090c70a4c7b9d063aac7018c7b1d4d343e7ec82431ec9343601f9176875b05d41d643d787ae0f646874cf180264efa675c00d234d05a629b816899d3003c010812c99473d9475582431fb132667af8fd304863a923d7c7af156d0f962e985d507ca07ba64bc03f00ae09ac7b5809a8a7f150c29f48c391860134a834c95a9ae1eac3b88f78992301547084c8b809a))) (q (ReplayFast.packedGroup 6 0x20e209fcde11bea11b46ae40e19cb238242368e6681af01540aa80d701c24a3c258946d27e22cfc9a0813f06ce29dc23083971a424c842384461a7da2c5c58f897d161d04fe9a0813f12c22cac69685031a1104fe09f93ed072e400c690413fa6822c5c8018b1e81c3015406b9341027e281206bc0d700aa51b43718c250a620d9c72d934102aa16ec07093f12c8e11cc23086d910be1c6a239c397018e19dc861976d27722e2a230d46d0dc6108c38793e50dae430c0a786790931038689582f501c24fb450340e181c2166438793e50e3e053c437889113f503869f689fc81af0154a3680d700aa4d040aa85bb01c2258423080c7143e2cfc85d40e181ae01549a081550b76038459f80691e424f4c19d976d100d03866e782f50af619ca06bc1750b46015461285310332035c0c2811301c24fc42b181550aba15ac371847312c21ab436c90a3218a3b14526846d2d9511ce0ba8055184a14c40cd836b0aba055475940d780aa3094298817503360dac2b181550b4615742b582f50dc644ac85180d707ba12744b044718b3a1c8438f867d1f1d0b8e58b85a3184a05d42ae85630ad61b8c5918b0f07ba1b74851415580aa168492c80551e460154875847106ce51b4371912b02aa28144fd89f30c7619e485e82e3218511c6238807d0ce511c60aa8a051a8e0554502805521d627ec9478c2502ea14c42ae819b05ea0dac31d849d112a281c19784a513ed055602a813f984a157475240d794fe127454040c1a8e61e548274095aafe11ca03ed46d00ab035c04a80c1079201f402a8cb1167e2be457d85bb1c4e2c0c367958506d62bf4201813f284e202c56e413fab0a2bf458286ef241d025602a807d0792030406b8b3f296e48bcade84d7012a151c57f978108e1035e02a83c900fa15cc04689f880ab01f41e480c100aa2cfc06b813f031e01a43e290a7199e0df43f98ce4827f030402a87f3079201f406b8055167e05242d180c115d603f409f40d78292030402a84d72b7a2cfc04a890708e1015603e83c90b76015406b818f1941035e02a814900fa168c1e480c114d62844578959314da238453a869f0b461574060910909ee01540a4807d0792019c2d98175257e2bc43468d130f2a0d541b4841323b610d41208113216a1b44a3280d702aa19dc81b91e1056a3d640fa8c7682ab05243ca8cd902aa327a211c59b1c7d01560a4807d0b460f2406080670b661d34211869f0aba4424a5c927b0132005c02a86eb0e5e1c0437f86fb0f2a4f9c539811302fe2eb467386d121a91a7e0a4807d079203040338a7305ea095434f442381820524211807d0792284234fc55b0b3620422d6c4d12121108e2d1927b15e101f603e8423167e0f2406085bb19ba16b434f880106be5c2c4e186770f121fce081868c8f132c8c36e8a368d3f0f2466e842301822cfc26b80952b7a24322d6c3c919ba272a281c67706fb0464281413f82ea04fc885407d834605242118b3f0b460f240608067157a0df403e855d0d3e56f43468bb50962044c1b485ad0b3a19dc40a87f30f122ce45c28d15172a22042ac84250d3219441518b5a9673156c36c92b928a101f62118b3f00fa03040a48907a59e520c1e495d280fb03042118b3f16722af40d1976d02920df41e4807d170a2e3c5cc8677146d01f62d18185167e1b8cbb68149120e2d44268807900fa5aa41ad8f7896a32cfc609976d0dc605245a8822506b52d46750903f207211a46c48396967305241e48423167e030426b8095121b11c496795d32905241e48389032b6624324e5c423167e168c06081752222272a0aac1330ab6055255ec149084644440608175167e168c1e489cb86d20614154948282ab05548e5938491032e5468a8b8f11024912238d2d1157a162c00489ca884715cc046842308e12bd62d98af4966b44243d280550131108e2b9808d257e108c50287c913ed108e2b980c10b460234578856324f60f2495f971506aa05d403385b3084619dc59a8a6524520aec17a91db1a2646a47fe4b35a4f64afc21186770b3a0234b8a95e90db2156c43794510f1614940aa8b338226476a592c517132d204608c933310220282230cb25173611846964abda5a2162c55e800f13952cc609e834f02cd2bd6269849280ab015402c910e827f061409f937895e305d4578801920292bc60ba901519e2002400b805308792bae57a8b7081f3166c23184fd02260f6c07c471b95b24fb4629442f885e5d32367d71701fe3a52178c03d281d06be31d954882e705c436740c185e22bac59f83c9018205cc66e874d0f2a4afc38d87c50682447c26081af09a2054c69f41af99ba1e5495f8b3f0e360d040d7836885e32bac1e485a3018205cc26b94b71d1a041457882f095eb2dbc5bc95b316e9095612a89f895e34afc3ca48578b5e215a575c3c9018205cc5758cdd068227e2575c3c902e629ca53bcd1d1a1231646968f352dc1263e55780c71631261617a81132ae923869f687fb05e91e5657590ca89772f640348b30893323843fe44758aca4dfa12ac34114e5030623a8b3f0ae602341e485a302e616cc060855d297256f412a81752222509c95f8de51a260d541b489851522037439c82a9049e095c0f58795097612623cace3d20863a747e58f5718e63e5a24cd0a72cea2f6212ac08d0e3656f434684b1167e) (q (ReplayFast.packedGroup 6 0x45dc6eb86be862f051c14e8367059a11cc18b86e32e6625744aa89611a523a1c45a86dd131e3ffa4b0c95513021b8c36c902f0786413a4aed733059a0d9c2398317028e13b44868a1d13862992486c33f121911ce1b382cd2796060c23981270dc622d218bd60726e247d4a329461062d255619f83251985241e8b0823e916b25648d4895c8d370d241988a64826b04d44fb4295852a1a6a44ac1f71c39217e19f93b490433dec82382031cc90cce50e8a0d0dde0d242ad863d0d2e208209ac13506662812410d42b2645204619f87c282fb31d4041856729ba05f440847d38862193a3e5c63d205915d62a6863d0ae91e2e52a8a7f151e1e2429147239dae3b340fb8ec88b2b0ccc9f545758dde1b5c5ea930a8a3734bc5cf44ed8b2a164c1cb4465a2da286a1e0ca550f962a6a1c1c55b104e1bbca0188670716167450a4357920e2a5a18bc12707de1192166c367059a0c5c1ab923d07060d449488f2707821b8c5dd8bf686af48f40fa835725220f0401d431786ce0b3418b923d07073c24a394317a5223c9c1e096ce859b0c5c166838305560d345028c9b27da2a4a18bc2cd07060d3415593f2859b0aac1668c9b062d0d2e31e855b0b765abc413927b013e193c540806d1c950c5e7528383069a27bc166838306960d341758367062e5c7ca3683c10b7625846e78a070c7a49ec1c59202862f0e0c1a5834d05d60c8417a895512c10b3628d8383062e0d341a584ed14360d341a584ed0db20d2c1a683670642156c2d39541299a0b34af288b50c7a4e849e5882110ba060c2c08a990f16044c380969324d245ba276c6d92a2a58f4a6643178a36169c1c1834d05d60d9c190831712fa2aac36c84ed10a647e40c492430b1a2ca41e592e4862f0c841c1834d06961b64a8a83172999146e1c18ea506960d3428d834d05d60c844be88951641146e2cb86d924a621ac2ba94cc87070aac28d8a650a36272c1c187d310be5c7c39195ff17411c8ea3683c10b4e0d9c08d872290bf5c7c5568a8516551f4e28d838327e5146e15589cb07060c8428d87d32e3e1a34258885f0ab626c45b686ef0db2219c9f0859d0d1e1a545b192ff16c926c6190855b29e2500c533485f8aba16ec2d38aa115ee031c9218aef10f249ec4958aec8fa7146c507838310be146e4e585a707060d9c51b851b0f8e046c099971f0aba1bcc19089b10db221543de91eb05761f4c86f92532012044c0a6859d2d3a38c459a8b908a37272cb8f838306421f1c28d8aae946f241c19097549457517450a49cba8e60e0e1b39611070511968c8910287070e0c1e59340823746a408d91a687070e0c15589ca870728ac6618e87173a34a40b883830b361b742324a2b82920c84515897d112a32f2515c6f30f8e23b45cb49cb86a20c844868a650b2e28744e1c171070644acba9490d93ae2434512498f99d637ea4c0c98116d20e1c63249818706365a4bec97d06960d44579497d95820d345e5496193e20d345124955940a225631e88948a370e143e9851b28052436a8a86d9062f0c5c2764907a55e286a470c98f165504d6503813513ed14062a7850091232c9c55580c716290b360a4895483d707b40f585df059904d64fa813513dd220637789b090a31bbc36b931d24991f2ea11838f0f964d6a09ac13510a247ca42fd62714c520f650780c714b9209e65a8a1e902b2b8c6004811827a16dc3808cd518e9202e31d9377105920061c48a0c8fff00546b947f3943a283c504833324991f162618aa68f2b0f0c8154791897e528a3c4d5f52eb91cbeb80902a8e372a6c9188a648df712dcb05464d86e61932108c21103bd1bae0fa89808d9f10643c8469fae2a1e5233ec029231d19ce02a87548af70154b63426b841e09aa2b9c0550ffd15ae02a81828a73167c7fd40ab815612aa0aac1551975140e1a78f50895b20f4a8642c38bd60b0a252c5391fd912661008dda81b303649ac447384b228aa238c2ab055a0bda227c54309d61d0220ac1a317190df61b9882686bf3a3c1248f4885c70d2490a407d82e201f207fc5a917624bba074c3a52521035e7a58eff0a8620ea060c5972caa12f49fe407d870e581202ac0d702aa01549a0807d06ce5c7c371868901823e3c8618677072e4fb456740c180fa0d9c0aa868901ae5c7c3718055018219f486192232e3e4d042dd912b2eda031c36e8b232e3e396c68093f11a4204c420480d5854a324a060c07d06ce055406b80552e3e1a24371971f11a6217a03ec0552682055403e82e3167e03540608ce519b22c0c66790a706f903060aa8055268201f417180c101aa2cfc074835f161e19dc3c440e980fa0b8c06080d502aa2cfc25681a30cee2e141be8b9881ab030403e82e3167e055479080c100aa01f417186e326820dfcbb6833b209e574c1ad40c180aa01f417193f1167e035c0aa80e90182105403e82e300aa4a3c6128531221603fc06b815501a9030602a807d0182035a171c44f14e60b8c227805526823842227c2e302aa16ec238844f14d6031c575444f80aa4d040aa837f089e2002238c0551cb50b8e02a934101ae0554924835508e6432c0ba8e5b0b4615ac9a082e3093211c47704499996e48a41cb447381ae0154060d24926820d54371847321ae0302239c6e300aa0cecb1b447188e20f7417a44718dc644ac81c44619e96) (ReplayFast.packedGroup 6 0xd9e1b381a915a50e0e1b38ad32696314c1b38ad3067a2d1c91e95ff18350d9e17a833d168e4d5c06189451286589460680e3186a0e5c27692ad188d0cf662882f500d2069456985532a2a275c4378c1b242e35a419e91dd29410d96627834b15c2314219ec34d06790d2e2d1805520190cf662883650696250c4a28383186a19042ab833d072e058c033959f189e12fca33882d103a1fd4212852113d10d2e4a18945070630d432081f5067a0e5c092935f023e2d1c9b38367018e0cfc60d84bf0696302c1ca864f2d2d0e0e04193732a3e47ba1b3c4130aae4d7419e885d072e485ca2a80c686970d2c1b2c2ad05890d2e2a88413128a19041c68c1b069a0cf427685bd105a207436c83ec867b132c73d43338ea23d22198c127289d0c5e38185df2d460c6a171cd9f1afd0b3622a8484855717743038590854f3f04b889708853b199c7a0429784fa09ec2b841f39f02430c1248ec480db0aac03641af896e1bec34a88450d7105f61ea921d00f1055631b81f28143164c05041478ab60b8a08bd66f15c62102036c17d02aa0b3408b806d054e0a7491e81470666287a0bec155022e48f40d789ee82ab01b414b8155059a045c14e923d054e16ec0be42a7873215ea14bc06d028e0a9c0aa82cd022e48f41b3927b27961634b3c8149013e193c14b8dd10f120cf471e429782920d241a5417d904e0a5c52a817d15110a5e1a08382826b1b6409a41af86ce01b42d195e5022e0b3414e923d2ae204f49a0808d08ea047c1e18815167647bc02b96bc82ab0d9c03685a32bca045c166829d0b6616ec91e82a702aa373cba69571027a15949a0847522561b8c08f83c32d86264c5e096bc82ab0a9c166806d022e0d9c93d93cb0b1a05dcb3c81552e7a04f49a084752c360f0cb5e4155940a281c4fd86d90aae06ba036c15500da045c91e8a1c82ab05540368a9682fb29849044155834a0554036811706ce0b34502971d08e60dac0b882f50b2e1b8c89596bf217d05560d2806d06ce045c1cc8701059a2814b8e818318ea475414e81470dc6047c89590e9054e1d1c0be84ad052e1e247764135868240a2036c135022e48f418b84e300da1d2c0a382a70c7a193c855863708c901b609a831709c60b340a382a70c7a193c198809f02aa0d2481e8e3d00da25b2198c64f022e138cb9e90e12e3a31d4371961b0db242a484b8b671cc50c5e09a811706ce0b3491e83170e9611cc0a3836b054e18f419883650ab60d248239275209619dc5d18b912a32346a1b2c89111e6154ca50882923f24c2c5034331a47a04f42b3971d02ce108c08983310a361b64aba90e51c450cc68f482f4862f04d408b8367059a0a7491e85b70e020e6459d8147054e05f40aa962d062e169c2af95e5297249a218bc55b05ea1b5c9d0885d242e11940d28a2a82ab045c09a923d112223cc2a994a1105e212c68c867713f904d609a82cd02aa1d2c0a382a70c7a193ca4d415586ce060c08982cd022e0e649e5858d0e021d1c34781470c7a0a9c14e858517f2161c2d485811442097c33886bb108e43f4231884f242e459c09a864f1676162caf282f5175204ac89785eb058655dc6f48141298633542588547294259c4811413586ce4f2c2c085a92bca045c166829d247a04d43a58815028e0a9c31e831702aa0d2482392c3253a413a18bc1830a1a0f9ca328bd124d21bf47064155859a045c1b385a92bca060c09a829d247a20540a3847306d6044c0aa957526160bd443c850d103a1b444944155940e22fcb9a413586ce060c08993cb0b1a16042c385a9022e0b3414e87010732051c3a382a70c7a1a3c2c28a2117f2459c12f850d0ce21aec42390fd08c60bd208bc367062e168c8ff811714ca0c5c08b813502aa299c14e855b06620d240a34155859a1d2472d8147054e0d2431e9296826b0c5c08b85bb14ca27dc41e8565011a4ba493d84c914ce12c452d87d514bd045e18b85a306ce47fc18b85bb022e04d46e781550b76209c24883350ab60a74198d4332d42051a0aac7491cb6051c19882a70c9e0b3424a90472bea29fa09ac29d062e16ec0468117104e4ba425882cd2e9a0bd4a19814726b615d443d8a8914aa212c33b8bda822f0a7418b82cd026a045c45a927b076250cc15381470c9e0cc43e583c0822f0d9c18b93cb0b1a162c93d82cd0b465c7c14e87490af64a3c6128147054e045c264852f0662193c39f939b17e605547c691c122561c6a09ac29d062e0d9c0c181130b2a22d437b82cd24f650cc153814726b604d443c8565085e207453d82f50fe60d943c548b595361f1c50f4595811a5c7c50282f50b2a051a413c827153521ce36e81191be51afeabd8873140112561668147054e0cc4036849486af3e7471282031e790c5e1b383170b4e47fc1ab4491abfe2a6a239c2cd2d710c5e18b8367059a22d414e82a70e960f341b583b109221afc23986e3156a44ac82746bf8d7e2d62239c4ed08e522d61b382cd053a051c45a83cd073e24344b08a96921b0d9c16688b5079a0e7c48648b5862e0d9c0c186e3059a0f0c1ab93c9025a010c45a435786ae24360a382a7062e24349f9471b9f36411218bc2a7062d1afe37186d927ea108c929902910ca0ca48fc8729198911ce89589cf0e350c5eb9e8367059a0a7418b874b079a0ec44928f2726ae1b8ca7988b5049a)))) (q (q (ReplayFast.packedGroup 6 0x139e0ba816700f258844a8445f88aa0ecc1b48f0888ab01ac22a82f706d2583c85f445585ee1b74035859702ce115422f8997082221bc25890bf242e205c089939907b6139c61d8567012249aa273c3db02ce01ac1ee94a5188a4874626445f88aa0bdc22f84f100d642fc089965888bf115417b86dd00d6165c2a583b10dba139c03585970b56265c208817110ca21bc3eb8817089a4e6422f84ed182d152eb998b3d00d6275c5a5445585ee115436e806b09ce165c2d5923d09724fb454f9515082205c4432886f0fae205c226939908be13b4567445585ee115403584710a37275c25c44ed8b522d4a25cd41d00d512ce0358acf034a2d0a24ad38d00d5124e784818d11f223dc603449180d6044c0904475831a301a1c1c8f711f22d0c2498b4083232b3c37a8acc830f05d40c880792679059e0b38383127611d40ba9205030e01ac239816688eb01ac0b381a5169611ce37783410f8510be2a9954a82cf059c217838b08e601aa0b3c42f1192232c1c1893b02ce0bdc0358a9f02ea481499e8ac9158e0e3c239c8e915ad10be0b382f7137a0f541c1893b2e3a049c2b085a7085e0e2c2398937147237b440c8f7119b60ee41624473950a10ba1dcc1271ee226f41ea96070ac2169c6f68819180e4dc45da818d078e0ee4b7f95d0885f059c17b89bd07aa0e0c49d971d1e4e049c2b085a711ee2cf45058ded070a2064603974b1ee2336c9b8818d1a560f1c1dc8f248707059c17b806b076606a40d38473070610ba239c16705ee11cc46588c9153e27cc1b4838088e7059c17b89bd027a0f5423988f72e96282a239c16705ee169c1b48330885f2cf456489371272378c51c438380d6165c8fb887723d60e0c9298ad6870701ac2cb816705ee581c368871e82cf01ac2dd847302ce4d5c217894b129a2914b128c0d01c612e4208416782ce24ec1c1806b0a922d2c187d57310f22074187447382ce24ec1b9806b093a4ffa232c93b00d606a44f9442f82ce24ec03583c18a92164c75e438382ce24ec0d3806a861f1bbc931416782ce10bc1e08c3882cf0c3c0358383069a04f49e185671ad2059c1628113148a1bbc19f96e287070e0c1e0c3c108ca01aa237c6db0b26273a232c6ef02e20e2c921887710f2139487e881d174e4edc92640f98b5203e21c1c38307810fb606f9102878310bc187923d168201ac5a586ef10225aec1f6430f878228e41e08939126e10bc60a830f167a589422ad3ed15910c3e03585490b26139c2d5830f071605c422a85bd2c0220a4292878d0fae49bc0ca844d2c52306222ac091127224dc03584b1098612f40828c171dd23062217c455085e28e403585932476496c4144455a47a10bc505806b0b2648ec414842f23f2490c522442f885e01ac2c9923b105247e422a8c1f234a47cc6078f7d16951156035842f0b2648ec41491f9247a2d2c90482a5181d10be0358593247620b440e86ef11991096a04806a87db4fb454f4383a83601aa187d34300d5061eaff8c1e80d7061c03587fd0a96155c2ac82f706ce2b5a0c3c30f00d6061c49d87fd07da10bc0bd82f706ca0e0c21286d7018e18ecaa48c44885f0c3c03585a300aa47fc51f430f80d61ff41f6834b148e2914377830f119a214c40e91f90d4e4c8caed8a40884b01ac3fe8b4b168656cc187438380d6061c49d87fd08260fb402a8c59148a0d2c0bd8c430d125acc17b84c10cee0e0c1ee85ad1895061e2128187076601ac66e9300884b061c5a5836500d50cf6bc0944e830f109419e806b061e0fb42d18055034624845a6886f02ea205c32b8186884b0cf40358d79061d0cf603583b319ba0fb40358ad906e60cf21f6c06b07da24ec1b2808d08de4bac3fe830f06fe56cc5a1834b14150fc602a933887db01acb8f874905ee015419ac6e3177501ae1f68c5507e22d24a87893b14860cd41c382a500d50cd662a8425183a0fb456a855b07e22d24a87893b018e31041a0927118ae0e649f682f70db2362c81881830e1a0cd2212c3f10f8e2d221f8c3f1148605d41f68ad5128e25240a28c1d0de610941c093cb05ee50346204425828a30741f68ad506821094089842f27d60bda217c145183a251c4a48a4307da2b542ad8de501ba0dac1dd893b0db24212212c17507da2b549688c4107e2051460e92f30de6503417b43f1a19a0dac1f68ad51c56315c95f9221183a1f2449d43ed9486251c4a483ed02ea3034b129357292e310461b80c301c60bdc62484b3100a43f44e686d918a90fb662a8b491486251c4a480c700d231046f682f713b2153460e96e5069a044c55c43c187e248c21d8c17117650e7e63a874a871b07dc7d143838ff61a5443482f6867b1274187c2f7067a0c3a1c0d11108950c3e17b83670aba167c3fe946d0d1a12c418784d714f6282c4f98a4106fe0d0449d892b0e921a9c523430f8ffa104c02a85bb147e05ec3448a91127618ec1879070867b167c19e436780aa584219ad1bf0ebd0bde19a836705ee313c1b2c5a3067b01548ff433585ee313c19e8c5312761ff4628855706ca2d1c92b923d15a6306c1c283352bd90d9617b8364867b0bdc627833d1276488c5a3836586ca0bd219ec33d168e4afc62887c918350d9e5a3833d86fe314217bc33d168e0bd41c192bf284e306c605838106ce24ec910839f05ee34ac0548bbf18a1) (q (ReplayFast.packedGroup 6 0x23120a5c14b02de05cc1628911052e260c3e489e2858b0dfc4f142978e0206e40de83a5028a0c7a0b9c14b00aa02340b78081036e06f4a3282c512b20d54046817303460b520b9c5db257e222cada95bd186105be04088a1010226740b7836511fd05be040899d001e15cc0b78990829702040b9814b06ca0a5a162c5ed0bb61b9c6748932852f23fc4508069134105ce0a58297058a0d9404081730626569c46243139c5624520b9c1a3029605cc97482d586fe23aa0b9c14b058a020400785db05aa13442b98b3f2e160fec4e388eb13a626f40b989dc85ab337444142c980aa0622162c08102960d9448c89eb00d222fa14bc14b00aa02040de836b052e269498b837113125cb448c429781020dcc1c28389071625c44ab958911fd052e040899d13ce0dcc4f38081133a052c1db87d923f24c2c4f1417d85aa4fe477d416f818e26820a5c33b13c5026682582cf1efd0206a3281b701020f140de85e90776176c03682f703761a1473a89a906860b4c167835d1e8d020603682f7037606f40a585e9036e176c04080991e9a091434295e282970f0c0db81bd1eda402c16783bf0f29026604081b706ba2dac1e5905a810306ec0db81bd1f7a3d0c1678fc70796364a03cc3c32e0d008e2e99400803f00440dd93bc803348c443b84e5070a01b417b82bb1b1a0d840b7822d1bb9004600f80112ac622e400883d5137a007c443801f0032229200fc01f0032004403c83d5137a52e4ab185312c46052a00fc5eb004654a41659461213a007c12d8259282d007e00895630eaa006600c806d0022558c00f95290771006603682f7003200441ea89bd2972157c00f8081118e236c4e888df0f2220ac8f596428103007c00894b90a6201b417b8081105647ac00883d5137a16ec0d28297003201e40be96232c862422040c0112972157c2988079034a02044549623120902062cb923a80330044ab189e507aa26f447780191346020400fc0110e7652e200cc01107aa558c4f289bd11ad00466028079003e0b149f89341002200642d185c3013217642f086470bd61b7c1ea90bd1cd2428c20e88a8858b0b2400f85d90bce0b1434142c9803e01e42f383132dba557c26682c9134e129c8b98e948627007c5dc80550bd6176436f807923da0c4c1c189b90cee191483d4383803e2ee4189801f00aa0f5433b924120c20f744ef43138bb2007c03c91ed00aa17ac36f8313139226ac31d90748593007c03c83d9099a43b414484a6803f007c16489a313361b5c1c183b113290c4e22c89c885930f5c347838305920f1c1bf855300f206a41898909115a383c46f431386262f721ebc571094e007c3aa85d90706179c34183c70bd61b7c03c85e107ae038c267864700d2448436b890e87af0b242cb83c705ea154c25384b10b7a24d441543c787060b244ef89c9077b15245004383a13a19c4164807907aa0f6490e85a9070630141de89df16a621bc38e43bd8bd6176436f85e10c8e007c3aa89bb21790b264ed82c911710ec62f585d90dbe179c341875524490b264f2807907b205f41dc89c5243e56cc4da401f80f2007c164817d07723df40ba962121290b2645c801f80da007ca94893e803f007c03685e70bb21a1400883bd055a0f241d8401f80da179c2ec8685003e1d2ca94893f0779007e03685e70bb21a1417b801f0d2612c445e81178b2e154c2de882b23d6595200fc06d0bce176434282f707aa17ac01185ef127e0ef41e383d7094e2b2c08b82910e720f2c1e482b1003e51fc105821b043a30f422282c90c6e404c1ae8fe8878f138c03685e70bb21a14008893f077a0f542f083c30792007c0e88d9b23c61f04aa690cd052d0ef62f585d90dbe3014861414b87720ef4034814a877b54c448b43b993ca1b9448943b183a2007a1c1c07907aa0f642d49418852f5504447401f8bce007c0c8829704750b1603c83d507b237ba12fc1931b01064612f947500d5059e1b8836f16b901ae0c88a4500d60bdc0c882c502ce291c2329291074a275c51c42f7858a48f40c8806b1472275c52242c5832201ac1628a45034e24ec212859713ae494c51c886f027a0d34b8e9217102e0bdc91d84910f9e28f2162ca0b0323059c22a85a70322049c4de96070ac243e41ea86d107065c6cb8e8f712e5e0b141f683b108ea20646f683b9077a4dc41b583c71e5d0ec60358597076224da1dec9bd07aa049c40c83bd2e950fb60c88455024e0e0c7b882c50ac2169cb8d89bd07aa43e40b388f7169a2064ba58ded077b0ee49b8854306d6421a1c1c455032201ac49d81a706d2124a0c8c45f08e201ac1c181910e0236620c8c383077a2b4456b845508be0e0c24a806b0b2e154ca8a886f242e592ca528190877b115422f83831196125403583bd07da12cca2c8ad687db4b44265921d08a60fcc1f643bd88aa117c238838311961254091812b26ce12e456784cb18ba4f7c9f183bc89731154095838315ae115422f83831196125403589d72a2a2b24437850f242e1e44566438388be01ac0d288f90aaa11c42db849508aa165c273871f10de21ac90b881d294212c4276870109720d04385944708260fbc1c1850f2c962d12276c06b034a146c59e44e788be1b6425c447182ce4c3c035445f88aa059c0358de508be24ec91e84711842275c62c447189ce48f4a2f8471126d) (ReplayFast.packedGroup 6 0x31c5c040b5967e0d2c00d806d05ee02d4583867910e502d61b28b3f003601b417b867b016a21cc55240b58b76031c03682f70cf62cfc00d8873161d01eeac08b0f0c7e2b0a00dc01b06a201ea00dc0b50036042a05ac01b029201b417b8017023e02d403d8321069a2f246b0854d2c3a166c387886f10d62f3c90b8817103a023427e870b12fa0f6c31a863b2a4a2f142588a4e816b006c00b811f016a01b417b813b17ea0ca433c81c88277159461283cb00f502d603680b505ed047e0088ded052e11d205ac55306521bcc33c859729dd01ee008806d00f6049c0928017016a047c88193cb0d120a941568f15032208e42ea85e50dce365208fc07b024e1b8c00980b500da0a9415682371e2a064438c8d94816b01ec093801b00da0bdc05a8013027633bc294852b0a5e1b8c15282ad079205cc11b8b2d0fa60d0c1ea8f6f03e502d6008807b002e47bc0c0817f024a049c08f806d054a0a5c0b980b508ae4ecc77b93690206516a03dc0111d6a058c03d8183052e005c61741c18bb6523200dc01b03820f2c01d41c18556006c0fa806d05ee3c541c681c1133d116603681ac871b07d4b56806d2b82006c15282f7071a08e4a3a438d80da486a155c01b17ae0a9400d845905560e3441881f500da1774a76846588ca08147e144659e6607fc7aa42ab88b201b4155438d906207d41c6806d0bba53b21c6d023071a3d9222cc10325d2040c00d896f08b1117e31f863d1a09116603682f70036040c11d8715054a51d433680fd012208ac7e084aa847701b479f40dd80da1a2200dc2a503ea01b41e283c91e2a006c0fa8357095a021e4108087040a081c7214087a4ee3d7200dc3c502e6004407e8103002e0a5c22c8011052e2fa403683c503ea3c5400b83bb010e037407e809107920a9417b801b026e218461583fd03e6174c2ea976d29da08ec3918193135111662d490e6816b004400b85890b1a31f46368101008a0094b8880b488ab0f140b944258e72375a192c325067e32921becf37032101e6036807905ed071e1be81c716f50fb618a81e70b090f664c68a5717b10e0e1c18dbe87af514c53843c7878e35dc6de82d71b410f1e1e38d751af50f1e16782dd1b550ee66df8d7f059e36ba1c1cd7f05ba37fa199c75106663e0473f8f751eee387405286010d9d0b8e16e90a31d8a39a48598ff70c0a0294367417380da177438c829705ee0f241dd82e32c720f1c129946f0c260974105952d02e60a8415688250cc216a41898185077205d418a805507064fccb1b805507ae4fca1e3c06d0e320b8cb1c83c91ab25a8c78c42e380da1c6414b85a505c60f1c3fb806d0cce0f242828f1887af08b478642e3852e16941e4806d0e320bdc12e817f05c61424b518d5885c71be433a86850cc60b8a1eacebf1ef6090c7f843c78b4a383428a43b98b520ec6788865e870716a4015858f135e44bc77e4361805a07e4461435786ae0d840fe889486c3390c0fc8f5c86830f0c1dd806d05ee0d046c78f6c86830eec638416f80da05ba14bc29700da19e417b42d5883a126214bc06d052e591c1e482d52cc90b1616283411ffa0b648244341858a0b7c168901685ab0b548619437227a3cb4168901885ab0b7c1698f2d1e9e4062162cf2b1e160b4c789425f8c42097a14bc29700da0b54962806d05ee0b548a1964700aa0f247c48fc105890c4e2bb858103090b5614b964700da0bdc1e4941f00da0bdc1e2834307920b7416d831305aa242c18cd2f30dc50c4e03682f722ce07ca16acf01048639c214bc06d05ee591c14b83c91cea0f141a182cf283d0a5e1e282d500da0bdcb238fc11f120f248a18055058a01b48a183bb06263e247e08319052e08dc11c80b10baa17944b343198a7a14ec18c85b52c8e015403682f71a9e534415289bf0296379c1248d56862701b41e4914305aa35fc6c88d7d135d0b560368fc11f120f248a1964700aa0bdcb8882c5854a58644df814b11650a5e1e283c91ab105ce12e8dc12c9105be7a282a111c9052e546814b097a2a1a0a5ca8d15050086008911123fa57aa00bc081002e00844d04121aa4a43fc09040218102005c01088d50682052c36c81a511fe05cc95e89a48043020400b814b0bda176c01086e125220dacb03899902de26940b9d2bf13ae25c20b7c46f26150086040801711fe01a4450401d8b2e154c75e401782de052c0d48017052e00740b987c9004105ce0ba895311a204e49ab889b2c46030c4bd84bd209a10444bc961512fd00862cb8173064600841db87db0fc247ac90b89970e3e55ec91d88e30da2237428688d880430c8c2cb83b70fb647ac4cb871f0da2581c4ee401da84e5dec441401782de052c0d48173002e0c8c3e489eb23ae48c200bc16f029606a40b9801711e223a4475401782de04e4040814b0b761d440d481730bd2178c010958928ca1aa4b038017003a1b6436e89dc803b06ec0dc8ff71f72099c8624017802e23a400e402193aa226a00ed58912d5005e010800f003a005c4c49589113105ce1b5836d06de0dcc0b9929111e105ce14b88d12ef6254a0b7c2c5029605bc0b981b9037a0b541b5836d11fa1c0409e831e85ab052c2dd80810eaa052c0db81bd28ca24546ac89d70db227b447e834f11e905ce0a58173058a24644748914858b069c0a5417386e20dcc48c416f8352))) (q (ReplayFast.packedGroup 6 0x317c0c84143879206e40a1805700d60f7c315c183279600f409d414385020f0c0a1862b2e2e209a0a1c3c305420a040a191b7104f0f24140827705420a941e183cb00d6209c414c19f0305209e64c89731412064c412cdb51cd507c62d481bc833f184c02181d08287527c0cf814303e120863c495f502151fee03580550ff620841e583df21f52086035805501ba23ea40cc745145e1d0a3fdc7fb00d60f7c02a8819032209f433c90789033168c3fd82a100d60f7c02a8191031205e411e85d50bca5ab4370880f0e0e1ac483d48118b4601542d98811032120560a98e4c902306243ffc5870fed1ff6263819089bb13743fe47fb80d61fec11b80b107e11ff689387148ff701ac1ef87f980aa06422dec5bd00d51fde29d8551237a08da3fad27b07bd1fce0e681cf001a38823f0c06b0d47148c0c1430984860c221f6c6a307d91e260fa87888fb7086422c440583fe1012072c0e5032103b61b980ec8fb3166c42847d586d2096a335c6cd0cd50cc62d383308fa708f403541bd8276062208fc1bd0d92047a2f8c5890be11f3e00b886281ff377c07f47cb8b1601aa3cac0b52d71079e0f38c968f2343bc3ff8fee8f17068c504475f9b520b446b846eb9d2e0b4473941698a5205a2295d1bf0a550f6637583d88e97095419d8a048e771ddc33e4723828a34aa0f5c30b03d50276209809c8b731e6ca5f44958b72125220bc41d082e38ea38dd1c129d91c6628486e28e074bd437146e78dce282225fc4bf096a2dfa37ecf7b1e520b8485e46fba9ca385a163c2c711cd1be617d81ea8deb158437142d78dea1be416b8fc51d2e38dc6398f908df33fdc7628fb918e639a237ad01b05ae4312373c371144d1b967888dad1afa0b5c6fe46cb80aa0dc436581a50232338a365c05515fe104458046bb898233321e3cf11078d0e3609281af2eb20e322dac6cb2d45126e2da849a8a9f01542a786b98d761ae4554841115551ae60d486b88d771aec55146df8d7206a435dd3ed16e91ae602a93ed172d153e02a83710d720694671854f2dc91ae602a8aff217e2c02354c701063d05f60be8f53203a0b8478746958d2e1a541eb4697898629c234ac6950d264bdc692469599ae4bdc349ca71097a29b2344c055171a0dc466b468580aa286c1b88a70823b047466b4681955206a45cb46759f9641041238e9c86e3069c1bf818f07660154864868100aa19d46618371002e04f4342834d164a34a2342c055031e4342340c055066e2fec19c8b270cea330c09e8017152e0d34ad4959b1a52151cbc0467f89e2035233ac17117cd19b68df823c87bb04ac27782ab07aa017c1ee4667ac120bd232fc12b1201195e36896072ed919162c281848c834a7c24346379d2e39cc16c8ec4859316342be82c886fb03bc0a5424184820df2153c2412305070612081c0853b0904153406d84820a72035c06d00d51186120846081af090406b45dd848217722f8c2410ff117be1208b1c87cb09041f245ed848220e22f5c2411075179e12095088bc7090443f41ad848206b22f0c2412261176612087188b87090449e45bd848231822d6c2411e9d16961208f448b2b09045a745918482486a2c5c2411f11031612080c48b130904b31458584822cb22bbc241289515d612091e28ae70904ad04571848257022acc24122d5155612097268aa30904b88454b848257f229dc2410cd914ae12091c68a470904b53451b8482593a28ac2412a15143e1208fc08a1b090479b429184820a42282c24128dd13c6120943689db090486344e7848244ea272c2412289133612091428973090489e41d584820752259c241227112b633f806a84b3096403544a78482457212dc25b00d5095e12b806a849b0934035425184a201aa127c24f00d5073e12081ce83a309040e842af84820aba158c241056108de120823685670904159429f853e01aa11ec2410479127e340806a86d309041b442a9855201aa14dc29b00d512560a28be08927174c2eb8e7d027a5b4c1cf449199ba1d5223acf9f1c8a4144829927d20a911c6812870720e111be49883d481eb45a407a444b83fa537a1c4c44b07124ea42b78a1888972c4c9be4011802211d21c0c011070110f60088af488470044a3443dd8022127a1eac0110879022e008808a8727004469d438d802230421afc01118190d46008945a869b0044ba54349802249a217bc01115b50aae00895ea828300440a042458022112a11cc011246907ce008935e8393004493341af802247ba0bdc0111cb904ee0089102823f00442f8402580220092072c06d05ee0f2406ac927283e09141af40b5803601b417b834b167e02d406a80e51632347431d86890cf2047c68893f1055a34743278bef06922ffa08fc0d50696039468e817b072e1b5c03682f70cf21a241b28b91016a18ec59f8523190e0a8432786e3216d03960bd834b01aa0e5c05a801b00da0bdc33c842301ca21cc58b40e58dde1b5c98e88cc81ab02d406a83dd00da0bdc33d817b00aa2cfc1a596b300da1a2483040d5816a130403682f70cf60d941a5817b00aa03946968b990d12035469084d120d10356260840307260352072c0b506ca05ec2dd80e5018e2e6a072c63b098201b417b867b06ca05ec2dd86ef018e37540d7868f0d2e2e4c0728b56816b0d9459f834b02f616ec05a8d01072e) (q (ReplayFast.packedGroup 6 0x13bc27a85370a5213ca06fc09f0b0615e427780b522aa121c0ff91e10436023c27780b522aa2ba40c5409f8af2161c04f85830af213bc05a9155090e037c0ff81690a6a14dc18d84ef016a45542b882091b66352c69c8d6b1b6e11b420e8119160d08261048327052a0a446a4429585a20bb46b3429189de02d48aa8da51a6e369c236841d160d082627780b522aa0824148811905a224bc6d2429189de02d48aa8d6d1ade34cc236841d1951082627780b522aa354c6a28119125d00e61e78039191e4a943f341ff9e3e086412b85790b0e191205ac0b503fe0816219825683ff02d427793590b0e4f2a0c5cdc31b9636c46e28d4d1b0611b438381ff17d903ce6a28d5b05b2352205ac5870af202d48f08188816b02d402185330a52111c10e9738816b14cc29480b5088e15c406fc25709f102d62c38579013f47840c5407b84fa473a00dc03b0017002c07983c307960f243ca400b81e60ab404f800b07860f2c1e4806b003601ecb5684c680f701ec035851b101d01ee035853b0b6e0ab428d84c70aa208dc14e90fb0162178c673867924a241ec38388270215006e1e180f3016a0ab400d809f00160f2403580df020206441ef85dd099613547c68e19194601ec98f865080f701ec0d2949308be2fea06fc0df078603cc156809f00160f2c1e4806b032217747c6806b03220f7c9e5806b0322177470c8ca30bb252042c6970903061ad473e900681bf03cc04f83c900d606441ef81c108a6037c0c193cb243a011409d41558b1a47d43714117822e4fca079c0f30792027c1e5806b0bb208146ca40f380d6002c04f83c9032214ec07981551022020c2a589be82ab0f24035809f032219a400587fc81e701ac00583c9013e064429d871501e60a442f7874901060554981814a81e7027c1e4800b01e5050e35b86b520f103ce03587150322204404187cb0101027e1e4809f0412086c0a180f31c5201ac10d8c0281e70aac1e483cb028601ac0798263a04a091c74c40f3828601ac1e4809f05560f0c10480f3052a082c10d821d03ea098c7d282471d05098e0a9845d00d6013414c843300d64184828824704c631ea155c3c907960f0c04f820901e611740a18295041601ac7e38f851fa6013420287a708661fa456f8fd48533107456f802f24d90a5610e8fd900d641c41238eaa829f107c20b903281e703cc0a1c3c90fc103ce104820b0436087404f83c307960f2403580f30286053c80f81531c89053e0a78f93204638e47e3826324fa10cc810414f82a62ff47144143902a4092079d6590412082c10d83c3079601ac278804301e60c54244810d2b5610cc9fb812c81e701ac079809f07860f248d481430e921784af141438786027c035800b01e60f240a1947f06ca0a520a1c06b0412010c0798143094e002c4c09433043606dc1e583c92d4a168c470870d0aca0d420a1c3c3013e01ac1e4947e81e716ec10482ad00d603ccb5b85a711e619e403685470dd103ce03583c903060f0c04f87930b760824105800b079603cc08691a9025a13b4244849281e719e4af140b58e9202d204fc00b0b4a01aa041d3cb02f208da040c4b1029643bc0aa400b81060f0c0058081054a0f24b8b892306f9020e040800b09620f0c74a40818106020400584b102860a8415283c307961a3417a806b01e6027c31e86d72b161c2a04fc5a30b8a158c2b2864f1ba21e2404f8e3c81e70cfc2d185c50aca122434d8a048107002c25880810d1a1d2415082a500d6042c51a8a0914665bcc17a86790b36388c08987d90722053c512957113e1020600582a1054a0f2c1e480f3299a02040cf808314521314518419f923e28c2079c45901e60f2403586792c2d03ce0cf80f2840b14ac0354083ae42020a079c06b07be08143fd82a502860a841e183cb079201acadb87970b22198c14c80f3105d08160a183cb07921d8a005c20500d60f241508829105a0e7c0a182a507960f7c491800b0ec65332005c00b0792081403583df0c1e0a84414882d073e19c40a182a507961d2429895af013e0aac4108e1a855728d408586ef27a657d43608849103a5bcc384400b80d60f241508205105220b41cf867102860a941e183cb00160aac2ec83df054e16a414c967b0306328ca40882f0226119423d85c10a621b8408592192aae44a2155c06b040a003e33191c88017003c005800900d60f24150820510520e7c0a182a50796060c155803d0be220ba41cc79303a120be1ef892314a65332416c205054201ac2ee8e189057198c2c847fb854201ac3fac5dd24210e7e102819f80d60f2c150819f0792060c09385f1028617641cf96391cfa25622f8c3cb079201ac1f885d92c7244bc4ac45318fea01aa0cfc831033e058a102c459040914b681281ff1f491166150820987921162102c7fb041209ec13e814305420a941e183cb079201ac4168205037616a4b8b93cb030653340588125024e020c2f840658a5a14c40324083810607c2102c71521f60814415880e905b1fec10483c904f609f4152806b0e2a1c344df47fb854220b43fd82a124f6193c08582a1054a57d403583c9101d1fee3fd810a905b0f24035871500d6050c1e583c9054220ac232880e90575aa4529420583fe081479c86b11e75209e0ff82051e7108261e48190837341c472682092049050e0a183c904ee) (ReplayFast.packedGroup 6 0xe74032811700d600ac15880550c1a185c397821b039612cc045894f1dfa08b4573408b958a05dc1f8402b80560e742ed85d50ba6488c03585651b0e4a1c2be873f0d562ac4158849b1866072c09b8ac5011504ce08b80650c2601541a080e680cb005c0324119a1861c1c85c406580ca43ac099806b023201541114133822e01ac3fc8119a3920a9c38b873e80cb019406e80550322045e035850f0e8a0e742f5406580ca0b2439f406580d615d4612922300aa168c2e483f110721e4c558813b04160192075c0c101d6068c1b287c9143903ae06080eb03460d9450740eb8182562406180eb0e0228741a383b300aa1b649f682f50aba045c09a93f706b6046450a867720f61844a2041199116015421e9157044e41d208bc55d0e02562444585a300aa470408b8119087a348c8ab902282332854b3e92b4822f13bcac48a1d0db21c04060855b1112222c1308055013e0d6c0fa81e303ca045c50a967d0b3a55ec33b8fa510ce219443585210de21bb4401881d03b61c2c3d3863922ae207c1f7845105ee285c25b8691091d045e2ae888b00aa197c0f840eb8766015450f83730e9a416a061c1a3018303044fc8a050186281c075888316aa4afc1d389f704720cbc37988ed05e9030603580c3140e03ac441811713de488c0c3862714060bd44ff85490181045e0618a0701d60e7408b8a0300aa1d242bd928f184a396c97c8a0510b251dc4fd41178b76063c03580c3140e03ac5028553018228044ff811713fa4c1426289fa8187030c4fc806b0cf2030c4fc801901d6220c08c886523f248c44fb839501ce0c8450292430e1e27bc0c382f482331c7436c8a04818704644fb80c316a9046605a8a03174a0d944f740f389923a32075c0eb140e006407989f9016a280c4fa87bf10f6202443b91eb0b4655ec4fe8e8d279649ec264817513f627fc06489ee81e703ac50389f5071201aa075c0eb140a03cc4fc9223140648f44eb89f681e7281407581750f924d244fb40eb81d601ac5aa89f881db14bc61240eb81d627e400589ef13ea03b41dd8461070e08b47f240ed81d6006c4fc40eb87660aca073c00b0799037e95f8b1a818705d400c958913ea4ea443b93cb23d655ec4fe40b5816a007450240b5876616ec00c8725016a0cc417a874f066902d60d3801d143901f6648813a803302d42d7807d00320e2c0b88d8d0b2e06944fb80df10ca21bc3c691f9242e1ca439585250a32147c347819529421f5c061848d096211342558a5e803301f400c80e713ee02d42398a6481cf01f400c8a0f016a4a441b588e914c90066aff92311b1a21dc2b791eb003227bc06fc0f30e3d006606f8019070a57fc07680b4803300641b440df80d657fc06f806b246221f490b8d8d0ade0e1403e80b5002e1c9409c929126ae0eac07780eb01ce06bcae28119151e529453f411991d202d203ec07d016a046423980b5035229ca08cc72500fa01543a7836904b602d42cb80df027a046417a86e3225615244cb8411218621bc258881709fa0f6c2338133219a0dac4748483151104ce05a80550c9a23a4869411981be02d402a974917520ba486983212579037e05a8a05003a27e203ed23d00fa0bd4b8e80b501be0e2c0d280ed91d2281206fc0b513de11cc50e407d816a48f42a493ed0dba596c435881d00fa037c1c5880081bf0dac1c589ef143a140c42f8a0880fb02d427b86e30dba596c43291f90f9a42fc91e806b261628740b8807d276e29541ca8d8a816b015405a80df05ea1b74b2d886523f20da49188a63247a286c9218a9681bf015406f8a03016a0da4aff8a63247a286c1c58e2b152d037e02a85a70ac2049c06f971b14362a14b8e8a6281bf049c97a8684816b01540358a7101da2a5a04fc0df016a027c0d388a281e7265c33340df816a03cc457888d02ea0f441e980df110a4d5c061811905e652d445588a70b5210040c282f5022642fa08cc0b501be22142cb880523d61c7c368960705ea1b5c45d40df813e037c451409f9176027c05a40f3911a02d445d80f31182046404f88a282334afc3e4889c81e702d445d8553111a05d427483d101e6225c077935725ae221442b889c81e722ec05a8553111a03cc00e88a281e702d427483d1247a227408c80f31109046691e8019113903ce09985ab0dee0e3c9c9935a81bf06a405ac8bb116e02d41b2888c816b02d41bf88a2816b22dc45d80b5113a48f444680c71156037c460808d2e3e3a9444240df917649ec4538557247a22342d884e907a21bbc06f88850262149c43c86a70e4e576c45740df86ce2614ab840b5916e0f3c27483d10b4622ec05a82f50a9a037c46092231b0e1d2444688851cb64a3c2d8868b114e12c43f88bae81bf22dc45d80b505ea153427483d106ca4e5c44640b5917613a41e8971f06ce2304442855b10ad027e2cb84e907a654544eb8865113a56b491e888c805714dc29481ff005605ac2c38579030a13bc27a967e805708ec015858707e100ae04f802b09de160c2bc80b522aa121c1cb8755016a13bc8aa813e813f027c7ad402b9eb600ac04fc52304b100ae78881ff005636ec6d4809f04ae1d7c16984f11be1027e6e3802b813e082c8a7802b01be03cc105808f03fe36c46d182d31b9503ce8a7802b041613e406fc2570b0a258c12380f2813f037c04f804303fe))))) (q (q (q (ReplayFast.packedGroup 6 0x5c95f964501fe2f9425195cf020a07241ec81e5208d04de1dd836881130eec1a9830105f20c141ad813d053a581c09b80e907460abc127825705e208e40ad817f0302057c7c0810505ae1cf42db8088826f0eec1ad835305f20a7409b82af050a09e4069817d02b6041209bc0170776095c14f813703e60eba178c29d02f90b8e310839a85b3125c712413587521d9479240d3853a14142c2813481a3002c3a740b38baa1f4c05880b300d61fdc2c7839d2d490016068800501a50b4639c86ac858b44bc0c44295a266242c979423180aa16a42d382310a9e1b2c35c423180aa0a541b8811d098608c4580429580aa1b7c14a40818962120c04040afaa0219f2032c5f900c90226044853300be163c05782c48043169c010931482531b44b03823880b304f427781270b4e26f45d48561069a54cc094834f02ca016421542cba25a08fa164c4c30d750b1607d84a1287d0b0e13282d483cb432431e81e4857f089406d42bd8d022dd209fc4cd027d0ac60ba8e5307a900ae3a4802a847708ec158825b00d60a7400b8055077235647038609220a461cb8693870dc626f44d78509057a2c6c1ee80af08ae442c0a2869f2bae2a241b181ca84770ac414e9167070608ec8b39607030205fc78896a30d9a163c2ef85d70b6a46a4035801700aa0af458d8723033202bc1a486468477093c11d4263802e0bc40ae838c84770ac48b3829d07063c44b5185b5047608a4178815704c508ee15896a3057a459c14e83830d9a177c2eb85b5235201ac02a823b0e82037c10482ca84770ac4b51825b057a459c14e83830d9a177c2eb8f110b6a04348d4818102fe01ac02a82c3058a0b24104823b033256242528545059615a44a0843b057e0b8c19942cb9e2210c4323423b841201ac02a83af16360a6c11d42c980aa21d4b668b1a858b46a402a91b50622085c866823b29990b0e15896a303ea206a15fd04f1eba3f4475195d70c060c2215ec5df0bae0aa432442b79eba31dc81d42b1853a3c6489f829d1b210aae02a80df06a90a76005867285330a5c2d48640852b1f145554291844e036a131c4311f1508ee88081631f165a8a11cc65706e2435a118c05527da338a117c0af00be0b0a116c013002a598411e422384aa0ce43a5420d894a0662104c30d1a5507fe014806e83e3002c113835283cb43240348b37153a12ea036c06d0ea9050617d820d0fe504de02a875102f904d609b813480cb107431080650c8504ce0a086a881db04cc1b880ec83c7050418f41db878a062c02a835506b656241518b1a823b04745b841d58f561e14a7041a1a29a1a1a096c0550341009e1b597090ec9002609685a300aa062438683652bca15ac88a8cdd0b660024013818d0f2600f402282a906b6193c0ea86512ec6193c4b941d585520f641ad858d1d3a40d40ea8fcb047e0ec4928895883ab3d5c3028e3d0552029405b86cf0ef21dd481e879f22a20404a5f8ed51c3646c4a6e9042825b01542d1818902ee15ac66e812d00db015403641cb94b2072c1b28a730f8e2842079c1cb0b76075450880f3194107561b281ca81e729d493d8a6914e61bbc0ea855701e618ec17a881d0e220d9c12a41d5831e16ec650927b03aa29a2079c5a101e629d20eac5a10c76153453a86ef09ee1cdc384881d01e71a9c0798a6c839729cc0d7ca7103aa06bc0898127217e0bd20d7c1d5035e29ac2d48a710aa6076c17a96070f4a110436881ca83b706bc53585a914e2076c1b4841104b612c4966869283b713dc3aa833483ab1b64538825513ae4af452c80df14e9072e1eb8a6907b6202ca5041af8cee06bc66e8a710d2e154c37441af8cee03042ad81af14e21a5c37441af8cee11742dd8ca103960bd4a3681af0e99072e5999556835f015406091db257e048c8d3835517562962036d5bd0b3e445400b8245002614e42ae859f00da42d461891590baa06bc0c8406da37e06bc0c8806d0552336a0d7c23d053e08fa0d2c1750725065632694fd0f75062e09386e2830f05ec39f40b5835202d20b8c27b032105ae82a889f1ebd05a60b4833706760c8c5e64169864a2f641948bc2827f0ec42ca41378c6e091c861901905b23cb209acfc51e060b647fb4133803229d2076c019143d00361a1867501da003470091e11d32091c7e3400d81da04dc1a18133001a091c7c1820b039e174c4ad82b71d9d0036740820b0ab216140e781cd1d4239b42eb800d05b20b2c748413381da04dc01783cf0bea0d0c0d98621009a49f409a927905d604fc7448659045e12cc0998e90827f03b409b804d0402107401794bb156d04de1a18137048e3f241028fc6826f0d0c74d8e89040a098a09ac7a70fd219ec56f40ed86863f3474f80a5204a47841028e01206e107401483cf0bf203b4824896303ea082c7cc804d0c66013431081b524f21f94175823103aa3ff4099c2bd057e4b9a076d025040a40dc2fc86d101da16140e781cd19be0b12076c41d079e06d40fa820b1f32188403286430db61b5464787e722d2174411887e480cb107441f8771191500ae015806b00ca16f405485850ad50196032802b00d601541df881928da02a40c8811704fa14bc37f85cb1aa21344158406581ba168401592850a5e0efc1648740805703b403285d300560a942ea82c929221cfa015c57b00aa045c09981910732) (q (ReplayFast.packedGroup 6 0x454413094f682330a7412d904b1eba17fc6c8808b1fa23a8c0528041052a1824043813680330da400c40ef80820a7412e85850b5a38dc80c80811d2d006600c808b053a03bc7e882dd04ae3d22077c01900820a740778e4305ba095c70e40ef84b600643688041053a03bc12b8f171ab20d5c8d482eb02224e447514111814a00a405b87790f3e04447da8a951e79044601480b70ef21db43b0804d29b607fc2e68153026e3d72077c25700321b4414e8f171ab246a4185972d01dd03fe1099184804339fca7c8f7e803300641b4825680331b441b480ff02fe03bc08881190332006408082a90041006617482ab0031046609c830282234334948814506a903be36c80ee81ff0da4368829d02fa03fc08882a900310446368829d02fa0d4c1ad816f05fa433409440ffa78e04d408892f3025a4afc1a982a9225503be02a812921910196733909f21723b0c7da811900c90206102808b053a095c1238fe70ae23fc49a687ed0ee610740fa820b19163e1a03ec04101160a7471682471ccd01068f0804100fa0a747518e7f05ba0b6c1678ec51ce6459c74b407d8102010414e8225078a01f4104856d1086175c762863706b605841638513025901f60208081053a39cc73f82e11d8a0f14112807c8103056c11283c506b5010607f806b0082479407f8041044a0204035807d802e0d6c371816109de4f9c2d3910925e60c4c362807c8083020407f804123c20a740778d9102ae461c0a54157853a3644035805503162c6a0a5d1e1053a03bc07f806b0082364401e80810302062c0a58af10dc607d420984f704460ada0a5c01700aa2c6cb3d846e81df020448586c92d460c62040c0ff23c201ac0408041053a03bc11291e506a60d6c37e817d05f24a4402a86e70c7a434a077c0ff04b601ac02091e1002e0a7402a83831e32356401e80ef02ba055c0bf81270dca5a8c8d485b50bbe1b341318c910a8a26bc660956b045e115c62d896503325d12077c10d007a01ac00b80551636503c0bf85a72d4646a42da872315e21b340d2820d2311020602091e101160a7404080d504522f8c0b980da81030a7412d804123c208a404096a90c9e10e44b2848300d60ad4144805504760d4c96c974481030204045825b045201ac020829d056a5aa43278261082610e4241896501de07247f540ef80aa1a540a5837101de28520e4c0a5215e424c3d794f68103022c12d822900820a7402a96a90c9e104c21c8081215e42c48498ab70fd63fac3d991b11dd5015e02b8a6e80830a7402081c903ca03fc12d8103055203f414f90af1de208d4860848d0fde012402794e91f6908d607f825b00824784154806b03ca18948e2829d1efe430c17082dd1e5a479482540ffa3c2022c14e80fe83cb4784045829d03ca03fe07f80d483cb072402091e1053a096c0818f7f217203f485785fb1de21ad486084ff1f6a07ec4c385b883930104045829d1fe603fe22a87d480834784045829d01fa040c11a80411e923b4c7f5891b0d663fd427f8f8703f607dc7f88fd10c1610e4312919c808308d402091e1011619c414e80d5053e040c07e82a901ca015407f845d08d652547bb90ab1bd63bac0e48fb129d653b42e983fb07fe157c048849503c907260fd82e281ff08d48f0808b0ce20a7406a829f020603f411b877522a207247758d650d661adc7798eef292a189463e8c6901fd072632c829f02060aa414e91b104d220d40e4908d1f6e1c6c01041c982060a7427f8fad1f62008435b861503923eca11bd1e1011619c414e80d5017908d68f0808b0ce2040c07e829d01aa2fa44b28235006a08dcb8c80bb014a3b4a11bc08b0ce203943bc87eb156e20cc02a859b132e4fb4437921724761a249ab8b14846b0a748f0808b0ce203547f38f751dce196401997190eea45448d88835214213fc7d7421f853a39cc16f8ea28033006436c8a9a8413087c68641eb814604da0e4c43922e105be14e8f1905f205f2045c08b049d04fe01a88331cae02da09bc0330df504d614e95972e8e1d02097c0b1059504b686b83712ed9045e3718c2906b65bfc1a989bd027a10a48c4408b811611541b4408b86d2045c096808b098e08dc05882970b524e240978bc7030904be1f3925081170da408b812d078a0a9415082970b5204bcb86866d099a02c411a9389090a0614045850b178e2f7c29e9101286104be2ea8615271208f208bc3690776162c28784cd002e0a7408b85ed0e86108c6fc852f054a15f42aa8297271212141f484e0825b0f140b783c7053a04b41c182970b5219ac09f412d878a05bc14e8d5881cf29240e540dd853a04d2059c2a9053e01ac5db80092e2e2ef40d38b2e8153146c64c408b847a1b1c26691bc8113060c097818880f301e40358055011213b40c14089801651b4371800b00aa505c02a806b011203742ec85a10589022602a800b11f601aa03cc00b00f215ac021808a80f3022403c80dd0bae168402a82c4811301e4307800b00aa505a03cc00b011251b42d180551e3e1b8c03c861a811351b42d185c700aa5acc1fa812c80f3002ca3685c700aa16cc32780a901ce02cc03c40218112005c1dd829d00aa04dc12d824f04ae0a7c11d83830dca3c646ac817f030204340f5820923525a8c18b85d70bca1b344d781c9075e588c010911123fa116c3e784828393) (ReplayFast.packedGroup 6 0x13940e88fdb1f4a418430682c320e10026003803900263b7475680a3020641a40708fa501ca41e407780ed091603fc7ed8009053e0a1c28a905504be41c2004c00701de03b424580131dba3ab40518039020641a40708fa501ca41e410d8023097a179c5de806b001103fe48e827d0ba63542077c00700263b7475680a30072040c83480e11f4a039483c826104ca065c7ed40ed800e004c76e80e11f4a013c01c8ead0146033c3c187810ec21ec40ee85cf0c4241c43068515123a08cc7ed40e5809e09cc73b40e1800e040c10d81df01bb13fc83540d5800e583a01cc0070306001c01c8e4d15d2001c06a806b00723934081906920e21ad483c84ff23ca14b206ac00700723934081906903ea3ab40098edd0a2a1394838863120c100e6003803920e207d40ef8fa503fa4094003860d044100e60038ead0052019c0fa80131dba18d410081b91f4a453c7ed8039053e1be4802884320c20f3c2fc841d01aa0f8c3f382c125490356003884320c20f3c14f80131dba453c7ed8dc900d6371c8d086f9200a06d475680290096028c27b80d51e3a057c20696aa81ab042489b4039800e13942ac858520c241ec78e84fb007204240a0900481a71d5483e409f8826193a04cd49520c1022e0328047800e41f2009c00720fa001c04580471ece004c13d8ead020241a407e8e4d0132002c83882af083e081c69886650f410266003808b008e3d9c00980fd1c9a3ab4014828d1f4a07e404c806b0c9e104c64587690ed645a43ce8e170b9a536c17581f102d2409204cd6ad09cd022e009858b0551011e00380131d5a040483480fd1c9a453c1268fa509ce01342ea808b000e027c014841900e21dac3f490f520e2087441c4013800e3ab47ed80a50322040483480fd1c9a004c2098419083e418483880470c32084410e8c3f03a23e9483c88cf2b1a3202009c0071d5a3f6c052819101fa3934014810120d202640099061088a11a4108860d1f4a027c0268d5500e1004e0038101013206440db80470c321c340c18977090a4d642af8013043a45da04fc00702a605348128f1d04325aaa04cc00703220264830896f22b102660038ead1fb602940c8906908d2137ca6390710306180410e808f20f5022e2199060810f001c209841d07f64182040c007124501f600388fa80cb002c3aa4013800e091409180132c0501060038958804315fc3ff4019800e060a006c0590dc5001e04580070042001c1e2800700d610cc00684f1010e0a62006c00700d6022c2b88087001a00640e681cf19be034a00cc019000e01ac03e829d0ae210cc02081f504160204032408782e6001a00cc007078a006414e8ec5010e001c0358ea3043e0b4c07740878032001c14e8ec51cfe0f1416e8ea280330064003808b004311540724019800e01ac14e84f10ab212e410c86eb1d45001e045829d0032001c3ea80211d8a19fc12b8021000e0a7400c8ec5230e3ae40c591671d2e1f547618d5d1abe01047048e7f059e3a8c0ed87192de23afc20e83611d0a084c8d040218faa001c00c808b053a021c04c80d50042027c8c38ff71f0202942ff813703ea080c0fc904f1f720d4c07f8301203a0d74847409f804200a414e80070116021c089801901ba3fdc85180a5013e106c23f40dd8042001c04c829d01161f5406a9167031603747f38f7520220294167903b092e5bc484c40dd853a022c3ea809901aa021c23680dd156e1fb43be80bc81bb0a74003808b0132062c8b380210052021c089841d0836027c7a48fc51fe20b3cb788fd0813f11b436187790fd65b944194021853a001c04587d5013203540438019008238b46a18d411cd238740529167230e00cc2ff8e371cb2038401083e1059e0c2413084131c8607d4b7f87191cca46840fd82d88133021c3ea800702260064020808b053a02647168e6900fa02948c38e5901c217f41f082e5027d026612b8087000e02042c240878faa001c00c829d2186021c2788256810f010414e87d51cce022c7f980a5010e001c00c90c301aa3dfc8c381f9213e181409b4087800e0064045829d1bee430c7da91672032021c4b180d51efe0b3c24b904b022e42e2043c29d0426082c04c400786d2095c003402184b60104045829d1c5a00847334055930e1dd433e402181c22dca003c36904b6001c00c804101160a7401080551fee39a4762817d218602942ff813703ea07e41a982fb1f71015602a8087013e1c0c58d409f86d24f1c020829d0dc64bd42b080ed02ca49cc14d844e810f0da402082a9010e1bd4939408786d2021c003402186d2001c020829d1c3a3bec0a680210182021e154835a80430a741b4825b01163d240208e7f1df600c405280b70eea4544010826100323e0437185a70a224bd42b080dd166249ca003c36904b60104045829d04ae3c646c88759002a001c7818e131df63cb473980290251001e14e82571b223c643ac8107002a0464020808b05b63d2473f8e1d036a02940188151021e3b24025867d0ef21db4003806f013e07d41ab8087053e53a2087c11904ae010414e82db1c3a39fc0458f491b223c64096808702220a7412b8d911e321d64087890b008206140b1819b0461044614e8d911e325cbc175825b05260442096c6090529046600c829d209e0da412b8118825317fc0528137016e0d5c043877514de))) (q (ReplayFast.packedGroup 6 0xcc8d780b31f4a409452987570c0641ec7ee82db22ce3c72059c007013200247b391af1f4a07e406680b31fb503360fc806b005a015c0a496f08167001413d870481330024019858b000e3d9c00491af1f4a07e401680051fb6015c0a99025044e026202bc26729be1eac3b8804d00dd00ce00397568013001c76e8f671d5a0644004803300ae393402a8007000a02cc15982b52c5e07d47d294d70e761e9a059c0070096028c130827904ee41540668fa480af1f44019c00703223d9c0029071006607d40fd80b31f4900ce003805720c241c47b38ead032200140198e4d00961074b95880d0ed245a403194d71f4a09dc1594033800e06440028033042a02ce13b8063056900ce003805720c20f3c7b390711d5a00cc05181b1000a3e9402794d70f4e1e743ad92fd020e018c15f902513c21d647ee4063800e015202bc00720e2001402b80631c9a10d4112862880c7001c7b38005040e018c3b4876b22d21e74a6b8d311f4a084c04cc05501b5018e0038f67040e3ab4025803300e6104c00280a300c63e94a6b80390f4e122c3ce87771a62373426e4063800e3d9c1038191000a084c13b8a2304ea2fc482a4057800e3d9c81282db1e3a001c81289e122ce3f72023c413178d0026003868f001241aa009c7911459002600380091c9a3b747569069091a00cc05188371f4a013c072827303ee033c81287810eee004c83084690171004e21c958c8013001c76e9069091a3ab4051868f0d6a41c400480071d5a41a40029061090625a423490ef1505002600390690c1600240fa81f922ea3e92004c0071dba03947308fa4800b001c02b8e4d00263b7400290711d5a00247b380a3092e001c02380571c9a03541578055801641f2023c0070026015c72680551d5a00240c88edd008e3e94109902502a631e43b787991fba0a2c0d59054808f001c0098057020a011c83e80071b8e0aa402b8e4d01aa00240c88dc90fee0ab42df8750808f001c6e382a900ae393406a8009032237240098edd1d5a028c002907100f641543fb810500c6011a03dc04b04de064c20787e480c7001c02b8e4d00aa001483880131dba3ab405187390b7e41e4139803905aa12642459061082611e426d4057800e0154004819100263b7475680a3020641a402b821505523e94072850f20f1015e003810320d20154004819100263b7475680a300ae3e94072907900c6026403d4063800e00240c880131dba3ab40518055020641a402b8fa501ca41e413e80630d5a026683e80070012064413e805500263b740058739055e415413780b280c7001c316870d0951015e0038103000a037202ac007000a41c40048f67040e07ec7268fa502060372002c00700123d9c6e38dc9000a01542e980571c9a02647d2821703da07bc03180e10406409408a864f0ac63f8c83e40e1800e001402a80991f4a085c009800903220f942f98ead1ece07ac76e4099800e015c726800500aa17cc2ea8ead00123d9c0c881f901321e7426394be8133001c0098edd1d5a00247b3803300ae39340fc804b0ed601cc63c841302a656348124057800e00140048f6700263b7475680a30206015c8348fa501c241e4072809916ed038600380131dba001402b8fa5009e040c83480550c162fa411490610be63ab40048f6700660644011864b091603841379055084a41f2070c4690146033c3c187810fd61ddc86e80bb190600ac1574099800e001402a860b20c23ab4081906908d2015c7d28be900263b743478273091a31fcb46958c800b001c75680091ece00cc0c880131dba028c130827d04f241e482a80d51c9a040c8348193091a00143c0877701721174234809881ab001c0098edd0012064413b8fa5009e09e482a827d20f209847b38ead014603360fc81d529bd01560038009032239847d2805503ea0aa411482271c9a409406690790c4a09046a8951f0c8d033600380131dba32547564055800e004c76e8e611f4a013c0048f671d5a028c02a8e4d020641a406681f7204a1ea483c862304e61234067878320fa1d84005958d03c2024455f40cd800e0154726810320d239847d280090322004c76e8ead0146039483c862522e23544386959880ab001c0098edd1cc23e9402780091ece3ab405181f90f5241e413994d70f561dc43c28c790196064c0a981a320aa40941df8bb68073013c1398e328013001c004860d042201547d24009800e03fc07680e11d5a0024726802900263b7402580d51e3a010c01c9071019a01547d2820b03a203bc830810900e6104c04385f708f24ec2084c0a30eb903be01480a3083a1d74b9540cd800e03fc07680ef00263b740048e4d009600e475680a30c32375c830841d2e561da43bf80cd20fa064c39c905481ff001c0778ead0012393401480131dba012c06a8f1d008600e40518261053e0a8c06781d109ca1e0c30690610eda41c420e807281df001c06a8f1d0086122c07080ed053e0a8c0e640ed800e41e40048e4d1d5a004c76e80ed1f4a015413986190c1a418416a907081db001c83c80091c9a3ab40098edd0416453c7ed907d00160abc05740e1800e035478e804301c2008c02a8fa5041645da02ac0070012393401c8ead00263b74076824d00aa3f6a076c00701aa13b478e40e1800e002472680d51e3a010c75680131dba0a7c151827d0506) (q (ReplayFast.packedGroup 6 0x1c5d5416f800e2f420b4c0072ca5058e003948082c3001ca0b415f800e3a0a0aec0071e65056e0038eaa82af001c7d14151800e3ac20a5c00720d905060038dca827f001c8294137800e416209ac0071d4d04b60038ed88253001c8284123800e391a08cc0071fa9045e0038fa0822b001c8314111800e393a087c00720e504360038eae8213001c76f4107800e415a07fc0071f4d03de0038f6881eb001c7a140f1800e39e2077c0071ec103b6003819081cb001c70a40e1800e39ba06ec0071e3503560038e9281a7001c7fc40cd800e062205ec0071c8902ee0038e4a816f001c83a40b3800e408a057c007205102b60038ea8814f001c701409b800e3b2a04cc0071c3d022e0038eda810f001c763407b800e39aa03cc0071fad01de0038ed080d7001c7c24067800e3f62031c0071d1501860038fc680ab001c7054053800e3a62024c007203d00fe003902a807b001c728403b800e420201cc00720b500de00380368037001c00d4037925a1622019c4571bb1007e565801e8063001c9e5402d800e00ea015c28705a1007e0bd8bea802717ec0fd919a8017001cb084003800e3e548bd4001800e000c000907920fa1ce4004c00b0e9900161b28a1c8007001c0018007002600140458009011a0304015905514e6292c00f86d10e3a21ac40e90db14b25cb41c38a108027001c002808b00120234060802b0b76000483c86a5002622845398a6d20fa1cd400f86d10e3a21ac436881d1096436c3c38a5914d25624650843d0dc5007e00396ec8027001c001c08b001200ac00190548013001c0459055000a002403c80f280130ecc001c007000a0ed4812800305660ad40fa8227044a084c10c90711c9a3e947b38621009a00b497e85fb0f36397c8b4837503b9000e003800120f20984144828304fa3b747d28fdb0326013c053800301961e0c3c087610f6220d42e7836d03c1000e003800120f200142b98edd056609f47ed80a705063e94027826101b607d46c080cb0c421e0c83887610522076481240018002001401880070012000c834821d21b100060038013001200146e38dc9003e393401f80011f4a083c135961b12b6159c14081e700c100060038009003e393401f80131d5a000c8348001000a093410d8fdb2cf603d43ba80bd25d211740cf401f800e007c7d28007001209340198fda803f004c8d78007000643648344013800e3ab400190690002002434780051dba028c24680391f4a004c726804b0fde00da009c1b7007e083c0094003800e0024002801f049a000c726821b0063018c06d400380c6001c004801f229e3e94026824d0002001406d8219043a409483881530062098413d827908963b7482a87ab00f61dc4001806e806300f4126401f800e3f6c0038031003e393432d800500c6036c7568029014a02dc3ba91510ea608ca019c0070002233c0528eac8063001c004801f1c9a00040028219043a082c81280f11f4a054c026826703ba1eac3b880c100de01dc8f3802f08264554830401f800e002410d8ead000a018c06d803f0002060c047907b003e3b7433791d3087e11c4085401f800e029400491b10f6a1dec0194001800e002400281f5003e3b74018806301b63ab412680a31fb646c43da877b000241a4019c0b7017a00d422e94bd20c100068d887b50ef6028c24680b700021fba018c007001200c40198037849a3f6a019c0070012007c76e80311c9a02bc7564031800e07d400280db006e20e430681b8803f001c004801f1c9a00c430691af1f4a07f40199024806f001c3ed403383ae0062018c007003e393400481f520e206e41008fa50502453c60486f92bc5007e00381f5001200146e38dc90066001c7568009003e07d4002806301b609347ed80a520d200fc029809b1f4a0dec3da877b006214b4838843920c200d423480ba8063001c8e98f1d006202da00fc0071d5a001c0fa8009000a371c6e4806301b609347ed80a5003e00ce140895b03ce53ca00fc007001207d4002806301b609347ed8053007e026c21a9061087e41c42098fa50a5a0dec2b691d30f6641ec1778f1c8013001c004801f03ea026200fc009006e00cc00f800700aa00f600282b28067001c311861f00cd007e0038037006600247b38005007a41c48d787051f4a409400f87a70f3a07144f082db20c23be478e401f800e40940048191015a00dc00f8e4d000a536c17582ed200a2134086815302c6030201ec00700d600240c880ad006e007c72680331ece00146e38dc90bf634c43cd87a322d2208c01e864308261074830808709c611e40248175120d012600380ad000a257c76080491f4a534c96f827105d60ea482a4087800e007c7268f671a621e6c8b48009032202b401b8005016632241b295ef12be3b0404380491f4a1754a698271051e4152059c36501ed00f6003806b003e39347b38d310f421dc401e8009032202b400280b31f4a0d9476040b3800e3ab431d8c8a807b001c0694037800e05c4004401f800e002400f800700c600cc0048f67000a474c11282bf1e3a00dc15a828104f63e947ed80f52d521e6c97e90708067001c00480331c9a00f4112800701330644031800504f60ad2033d071235e3e9201ec007001200cc726801fa04a001c0298f671fba0b6c78e803d021a007c0c84033800e00247b380670132) (ReplayFast.packedGroup 6 0x16cc277855d002e098c338867706ca28546448a1704e201a40758a0d06de1a6401c8049020e08dc10c8731144203b2131c0170aba168c131827180124a12131c00504d603041a3806906ca03ac506836f0db257ca034c069000a0d9413580c1068e0dac131870104e20bd413ac517124109c6002826b01820d1c0d1975f076e28543ee843d103a455c36c870a84c709ac06081a30f92283a10dc563003901a603483a5039501a610d85bb04c649ec13580c1041e04c40c785a3003a102410484c908a601a46c2421b8746072a061c26b01850016138800504e209ac06081a3043509ce0d480c084e32a5c10d90cf035205d4060949705ea152450080311511053e0a7903c8037006c2b940e78036039a001c01b0005007e00d801e84db006c15e40278036009a135c01b19b9047600d811c832b006c0ca40f3803603ca06fc01b01bd072e00d81ca835f006c0d7426980361a4a0e3c01b038d025600d809484ab006c12a42638036328212fc01b1c4d097600d83ac84b7006c18e42578036308a127c01b0ec905b600d816c848f006c275424580365692120c01b2b8908f600d94b28477006c45040db8036036a11cc01b055d08de00d82b4846b006c159423380362f4a118c01b19a508be00d8b708453006c66c42238036327a110c01b19ad087e00d89908437006c539421580362962108c01b14d5083e00d8a10841b006c5134209803629b2102c01b19c5080e00d8ce483ff006c57d41fb80360d6a0f8c01b075d07be00d90c883cf006c635418f8036292a0c5c01b15b905c600d8b7481f3006c1ac40e980360ea2069c01b06a902ae0c484848123024400e408da4f60072036c45327020072034c7390e6602aa00ec1f101d201b407c808d003a01a419781ee803b05c403680f923b603a40f8801d031646a415d80d28317006c046835480db01a40b8806d03e20db40d489fb2e920bd44cb90f32e9d05c6036818f142501b600d81f1031e03a400e818b00da03e404685a3154a0d5408dc11b02e101b60c7818b120601a40d4806d154a00440ff8209157615245008b7c8317005c034818b06ca07ea0c5c18b06ca03e20c5c18b0102079c58383bd161507c60c7801d16c225d40f880f9040602040c58ca9077a32b2101c01d14b507c600e818f06ca2d820c7c069034e03a407c808d00d2063c0d180f9040627ea074c01b01d207c200ec01b01d200740f8c0690142337458881a306ca2e1a050c01b0ea200b200ec06901420dfc03480a1003a4afc0f88aa5040a03e49f68b810aba29ec29c8b7d0cee00020f8c01b257e240c248805903a22e02050c0a1257e2e12050c1f1011a02820f8c1f100d10826509890300222e02101c34b065503a6101801b0e4a03a42d18e8d19ba01a410484c900da0dfc050c0a1161d082600d80e90b76337419587250e9a51b403480a1170a2df4aca8b8084070d94074c06901d203e40d481a7041226dc53f820306e61afc1af8cf2841301a407c81a703522a941b986bf01022c1a102c1a900d1080e00d8069154a2e1466e80e88143068c034c01b199e02845b7806914d1028600d898b0142332c0c58a688143006c667820519a21bbc10180f9041a08240508af8841b006c0408cc704060b22104d29106d6080c07c8593085d081600d820301f2333c95f89d71939080e00d8203198e0d945b78713199d080e00d834b14d107fe092801881d303e405a80f9034e07fc07481392c4600720ffc0f9034e06a446c89fb154a062c1e08b0a83f706a407c41f1834e03e20f7c32d161d03e600d80f903de2e0a07cc01b199a03e465787c91a0903e607c92bf1a0d03e6682801b1366333453e81f11706062c07c41f1803607be53e8ccd2e16341207cccff2b460c3a036cb85003b00740368b8303de2e0436b85531242104443784b1097e205c07c8b7c83df00740368b8303de06a455241ef9206004450940e992060f045c081a9016a0044552401d80da03a40f7801d1a0e07c41b583792e5a32ba0f8ce2b16190076074806d03de00740d48b1083df006c3a7974925220dac0f881d103dd07c667f849d1a0d07be00e8d0281d301b40f781f12e9203a40fd80810f9232b465484b5082107ee657908319fd07c603687c9257e07c20fbc01b0eaa00b20f8ccaf03522bb2036c06d03e20d949f68b8083e3006c66e8b0b154a476c08993e480db006c1b2946d00da284a0f7c1ef19f207c41b28b7e83e3006c66481ef19f233740d18b0883df07bc5bf8cfb0aa629e400d89ad1992062c0408cf719da248436b959510d633f440e92bf2dce32aa0f7c01b034e33220f6c12308da029a0f5c01b1f29079e0f9801883cb15f42c680cc83c3006c58d41df89ca14140b74007800e0c1a054c00701510226003808883b7001c15841ad800e06b20c6c007031907660038c2c83af001c41241d5800e349a0e8c0070669073e003878e839b001c88641bd800e06f20e4c00718f507160038ca28373001c3154155800e05520b5c00702d5050e0038142836b001c68f4083800e020a0d5c00723fd069600386a2833f001c23a4093800e024a0cdc0072bc906660038240832f001c38a4191800e0cf2008c0070021062e00383808313001c3864185800e365208dc0070235060e0038c988303001c687417f800e09b20bec007101d05ce0038d9282e3)))) (q (q (ReplayFast.packedGroup 6 0x36c11a81f5043a0864130815b00a607243f2841d0c4217e422e87a70f561eb434387e90ee2208c3298c8f00ea4b1c321881f0b321b4c2804049896206fc06486710052092c3db8847000200d40af804d004204d4017810100f6013c0ad841d040201cc3b4916929ae1af2014c0c9000200d40148049009f087428240498042001c0248003020202ba024c613003a000c08084d5025a022c04d90270b860b5403b8267021100a600080210ae2013c02580290192184c01a8069003a019c0248265012a0154059815303fa01bc3b4916929ae0a9c08740958096107410094cf0f561dc4037814d0a460372034c003004215c400380c900b313541ef405584321412027c253019100f626c8002806b082c0d6402b8146029403b4001800206d40d281d88003000441580a70002530402a80a3017600ac11c8a3b04c209e404c80bd009e064c06587830ec2016428281ce8057000400182a30a35000600180a700020924072806903ea00f401081ed006a001c05d914f0132040402a80a30d62044404a826f017a00ac39c84d1014102560278021299e1eac3c280cb019e064c245802b033d01a601080a7000207b401a80bb049203948a7823904c209f405a4035849203948a780990042048c01a821d0472098413c827b017a015402780a3032622c405c405984c209eca6780548043000c010804500310086010805907f200b41a580648043169c03480c1020206ac00c81e5019a005c21985812ad202c4010813b04ee08b428682790a7e05ac3a381e30129030634681f680d301a41ef83f30c22030406184a70369030e03483df07ce00741f9847d08f61844a6585dd0182037c6ce80c281bf129c0b1841f038901a6308806922aa0fdc23d847d08ee003c061c01d02c606d420f80c50fbe0712035c06b0486057a034c069005a49ec0324069a85a006202cc02d167e019201fc06900b200fa03cc119083201e2060c611001d00de01b83de816f181c26a8686816b1ac408880ff24fa0452033c067083a0462057c08b083a04b204bc00b0dc501a60348b14810b05ec0684069882a088202cc5bb03520472024c099022e10740ab4007888a001c00e403f954e069c0ff40398312487a002c0170275000e01f80030346000c01f80390352012450d40038182001402c8003007200fc1bf8ee3141d0166002803904d6286c1bf803e801b021400e4003807e00140068003007e0dfc01c80b5143d012601f80c3020e03aa01fc03f04d603040798039012e3a9201fc1af000900e601f82eb039600e401f8049035202d4060805901022a2a02cd74905ea04e41758005065e504c9f595910226090400e4049807e01241bc80592e920304715800480b3147417a404986ca2a6201fc17500924afc079803f0b7606a4060949705ea03440e8403fa57e00fc0794049842a016402480c080b308541358a63016a299c01c8214807f003400240398006001200fc40700390036006837f143605d495f8cb315322944ab9849d10f20bd440e974911020302006c26b0182068c00f800928da03aa001c01f00064afc01c800c8007007c84582730016000c37180e7225604dc12380e905ea154c3e490bf0822064408985a9048258ac52e4039835203040d3833b0006005c95f80590cae2834371951506de02bc438834f0fc634f4504401f86ca025c1bf80ea801b0dfc50d40038b76007c006958900064b840f0401f8b7606a40d3801f01820cecac48657016d007e2dd800d01a206a4060958300720974a4b912b0dc600ea006c00d2ef609ca006c1a7141e1bcc19787c28007003400f80030da20784b03929c803f000c006801f0dae025c17a401f84d60304079834703f6002401f400386ca01a400f958901a2000a034c069003e037c032800281bf05d40a2825725ae1c0412d4069803e03041d083a700d22894aff8a3480d30e841d3941301e6007c0f5836b01824a4c0a3401f801a5d2494e400d80d20034135977b0141003603480df001a030400f804983520d94531401f801a037c0a080f9015e030403480490c7a27b4059836b06f206a4a02881b2d5a18241b2801f153101a6024800d01be01a47b1836d13d901a606f800d04d6570c1358049001a01a450d837713d901a6024800d0aa60db43b34049809228d406f8a25001a0504034826b1462154c9e2406981be28940248a3527a20302024c00d01be012450483652ef609cc5184049944a224c0a081a706ee28c4135806901f2012206fc00d01be09acac480c10f16037c006826b01820d1c0fd80af238618f405940df8142037c032824502aa00ea0a0c345065e289205bca1b143e154c403400d839603cc380820d0c7a16dc19f800d028202bc05b81fb0c9e04f41358567256610b4134814a801b083419f80f30c7a08ec8e180b3001a07ea064c6790001025e00286d9041e214c42a885b10061ef48f59117032a1a34258855d09ee001413580c10ab6168c2dd80c706fe084411d865f09a613242b5801d0412044c0de863b012e100c06482550842063c0e5929b1fc207a415c82e6841f1a3413585bb000a0654063837f0422134c00e863b04aa1c2a0cac107041d03ae1b282f504d60304002820f068e03ac50f81951c0903ae135800511160bd403480c1041e0d1c0758a0d06de09d2083c0c3000a09ac06083470b46) (q (ReplayFast.packedGroup 6 0x11200ac0050b5220c40188019031205e424096b100660112006c5a90c22001a001c5a90006012400340038b5202ac04685a9000e11dc027804d0ce2001400985a903ca00c400c8045004e161c2c081770226070411c8025008e003401e800301b246ac0b68062800b004c2d48015006200640c4803518d2044c24086710cba1844026804f018a011c002800300f601044e081b8800b01ac2c38ddf00ce007400240158b52008c22992cd0902197430880c500aa01ac1288031002a0062011c02303ee01562d480310032062463482a700fd011608980371dea1844338801300b201542d4807703ca066c01885870b022acc0358015009e01b4022800301f6011c00ec05f00b6007421b8648808f00ac0f79557005d011602785a9008a01e404440158b02161c0228013008e015cb038507002e04ec00a80030142022a02cc5a90032062403f40558b5212b4166403780aa00dc0fb402183e2008402e4055813a01dc00c8045010a03b402a819b047e175402c405588f2169c02a4059813a0064022808501da011c03b8059017e00c40978098810b184404a405d9ee63adc77290891a6a395202cc05d0c2211ec05f818d00b101762d1809d00ea01dc076819b003208fc02285d5017d005602e91ab02da021400a8172814316d40b6808502e502760358842813702f420e8128813301940b0403383aa071435a8162802b3c4400a805f00b6469c01996bc812b11ec05f4091813e023ea4485dd00d5022e648809c8073168c01c4087908654d404793f6806b086c01a85c480f7114c03d4081805601e40b2407f80ea1a342e284850902086c24f804500ad014e00e95c700a501ee00f84a880070414001404b8096000a020c041000501e6048800280ef0a7c001407589ae000a039c4cb000501c6268800280df040c001406b8552000a034c2a30005019e07e80028027004c0014063815205aa030c4f703a1016620983f680af104c1fe405588260fe200ec4490039014e221801c809f0f9c00e404d87d60072025c4d5003901261f4801c808710e400e404180fe007201ec40b0039004600880028073007488a8002806f00f400e403589a60072019c2ff2df10096012803302760682017c26d047a2c840d182048053050c0be4027804e0082009c035257e05d406685a700320fc4040801301c600a40db935903e6040407e967301920aa407c81d3088a0074115865503d6053a014c081006a509c009802f257e05d406685a700320aa401481bb03e603e4b9b85e524a20612014c035284e4afc0408013005e0aa40ba80cd0b4e006407680292cce07cc73e80f92c720102017c3df0a9603b2009c17507e2079401a910b0a86004c032873e8027004c01a8175033a109ca1380cd0b4e00640408739004600bca5380ed28621aba009c03502ea06748858541031212bc39c8013005f00d4a138019036e010c0ed80d70499004e0ba83f1006a06740c4910b0a8212bc39c84a9019a169c01c80810e5a1a74350801926da109c95f9427005e0aa400980ed286208fa009c01d242207ac07c8012806b05d41f880a0805f0f7c03e402b8ace0072010c021038d00a62ed85e90d0500861b981668027549c721400783121202000c007000604140158029006e0004001802101de032400981c5083a00d2009c0130002001c014802b010e000c02482a3006e028c02580c90042204c02681d5005e07340a9804f0ed231e4038816908263232027c261009645a43bf844b019605740c9827f030500be0648003005e0f7a026c6070cba02dc8b84049805200dc0098001000e00ac04380f50146012c064823903ea01241138217039a05740a9826518f21da48b4877f226a535c067861d01ee122c7c64049847207d4014803700260004003802b010e000c07a80a30096008407780c9038a0b0c20e815d003a5cac10984d509b2133c3e08769039a44042bb877f02a605fc0658ae5034e062a01bc037019100ae0648037005500be26a958c8057004c0648029000200ac10381f9030246dc035402b819200ac22e83de8057004c00080070052075c12180211026012c015802f00c23aec3b5807308265634033402f82a6355463c4007800e006e0808002800f032400d8021000e181c00182a30bba192200dc0c92982004c00080210052204c11c823503ea04040038163042e1e5c11381d5039a054c00d80f500ae057200dc1c3048601ac08c8079009a11a49a84013804200bc03d8013235e0a0400381010469004e064802f00f653040318021026a00a4078860503620f3c000881302be01340fc8049000e056c080841d0c4208d400d8261021a537c0e4865b0f4e1eac3d687e9103e1dc44118c8f00ea004c376940c8093000401480f102be07e402680c9005e01eca608063004204d44098797021a188c13381dd0f561dc402480db044e014c16e82db059e0544070916701a901260808073083202b2017c001004204d401480f10192204c001802f009201640fa804b003a10740ad8607191a089c0af805302a601bc3b4916929ae0b740868151059e1974312811f01a901260108135019200040248413083a1fd40ad40498006032401ac059003900be97680028053032401080290092013c0034029837e0324338802904961ee440b8001006a057c02681b3004204d401783cf0c26) (ReplayFast.packedGroup 4 0x1712000c035044a00040354035812e07ea001c003007d00ce00188d28063000c12f402f800659f2015c003046500a60018b14804f000c118402580060e5a011c003045d00860018b16803f000c114401d8006088a00dc0030441005e001821e802b000c0ff400f80062a9a006c00303cd001e00183df01910016001801f0056020403c812500a5000e002800300de0002002c0770006004c0028075003601bc0038017001a0344010400d800600dc0b784ad093e07940398075001a3e34007400d800600dc0b7849f095a05ec037803102f216a433880190b02161c0f28013000a01d402584b10bbe468c006800f80ca061a006c68f0d7a211c8f5800d002a0dac00740158c5e18b41f6813302b204ac017859b0e41003612780e90019003e0498739001b026c09f4007800600dc12c816e800b000c002804b00d6027a002c00300ea0014003806903be019403e4007800a08e410e808301d90016001804b0c0e0242001c5a901560014001807700d216a42c885dd0c0e1984028848100860002002c00300d201dc2d48005000e19740c480c4800f16a4001807700d20014003861109ca003c0194005890a120c22b84e5033200a40cb40038b5202ac00a800d0006023c00282390b5200640c48045090100560c48015000a16a424080190002))) (q (ReplayFast.packedGroup 3 0x46fc11f80ed00d6021a000c005001200a41b28000801309ac005802500ca0182002c5bb00ca004c00c8001024e025c019803a80030004007837f0041000600c8005003a00040048015005a168c08d40098226001400e801704d6004400d80252822007a002c017001200541358011027a006c01280190226048425884c5097a00140134009800e00b40048013004604c40158071004e102403b800c80570064089868d003e009403586d708c6597c015402d8026052400140098026052401c8002800300b40328009000e157400090b50b4600d2004c26b0b7600b40698009257e00c49f680250406031c0b84035806e) (q (ReplayFast.packedGroup 1 0x319c31d810a800b0004260863f18cd000e01c81f6800300040a480050026000a002c005004a4fb40004005800e15743468037216a168c0cd8077005e) (ReplayFast.packedGroup 0 0x1000e01ac00184c1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39503 : (runProg 6 (evenMask 217) (s39503,get4 s39503 0) p39503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h62 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R Z7696 u64 64),(R u1 Z3 1)⟩,⟨Z999,(R Z4745 u8 8),Z999,Z999⟩,⟨Z1784,Z5419,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z6721 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z175,(R Z3973 u8 8),(R (R Z7796 u30 30) u64 64),Z175⟩,⟨(R u88 Z1180 88),(R Z4875 u8 8),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1991 u70 70),Z5560,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2779,(R Z6949 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u88 Z389 88),Z4216,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1391,Z5016,Z1391,Z1391⟩,⟨Z2178,(R Z5804 u124 124),Z2178,Z2178⟩,⟨(R u107 Z3044 107),Z7225,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z716 78),Z4492,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u29 Z1583 29),Z5279,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,(R Z7488 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7734 u30 30),(R u65 Z31 65)⟩,⟨Z1030,(R Z4784 u8 8),Z1030,Z1030⟩,⟨Z1858,Z5453,Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z193,(R Z4010 u8 8),(R Z7831 u64 64),Z193⟩,⟨(R u88 Z1232 88),Z4925,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2035,Z5666,Z2035,Z2035⟩,⟨Z2830,(R Z6999 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z489,Z4258,Z489,Z489⟩,⟨Z1413,Z5042,Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R Z5840 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R Z7264 u30 30) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z776,(R Z4578 u124 124),Z776,Z776⟩,⟨Z1615,(R Z5311 u124 124),Z1615,Z1615⟩,⟨(R u109 Z2357 109),Z6494,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,(R Z7532 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z7759,(R u65 Z65 65)⟩,⟨Z1095,(R Z4806 u8 8),Z1095,Z1095⟩,⟨Z1884,Z5483,Z1884,Z1884⟩,⟨Z2648,Z6846,Z2648,Z2648⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4047 u8 8),(R Z7850 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z4947,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u56 Z2061 56),Z5697,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7032 u70 70),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4344,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1429 26),Z5213,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2239 107),(R Z6026 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3260,Z7413,Z3260,Z3260⟩⟩,⟨⟨(R u26 Z894 26),Z4628,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1658,Z5339,Z1658,Z1658⟩,⟨Z2478,(R Z6569 u30 30),Z2478,Z2478⟩,⟨Z3569,Z7584,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R Z7778 u30 30),(R u65 Z128 65)⟩,⟨Z1148,(R Z4843 u8 8),Z1148,Z1148⟩,⟨Z1947,Z5525,Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z6872,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,⟨(R u26 Z1327 26),Z4971,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2100 u120 120),(R Z5771 u124 124),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7144 u30 30) u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z611,Z4396,Z611,Z611⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),Z5249,(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R u107 Z2272 107),Z6118,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3322,(R Z7454 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z962,Z4692,Z962,Z962⟩,⟨Z1754,Z5385,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6650 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,Z7608,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7703 u30 30),(R u65 Z19 65)⟩,⟨Z1009,(R Z4768 u8 8),Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z5424,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,(R Z3981 u8 8),(R Z7811 u64 64),Z179⟩,⟨(R u88 Z1184 88),(R (R Z4880 u8 8) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1995 u70 70),Z5566,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6961 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,Z5022,Z1395,Z1395⟩,⟨Z2197,(R Z5815 u124 124),Z2197,Z2197⟩,⟨(R Z3073 u64 64),Z7240,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4510,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u29 Z1587 29),Z5285,(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 Z2325 109),Z6406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,Z7512,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R Z7739 u30 30),(R u1 Z36 1)⟩,⟨(R u88 Z1034 88),(R Z4790 u8 8),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1866,Z5467,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6809 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4016 u8 8),Z7835,(R u1 Z207 1)⟩,⟨(R u88 Z1239 88),Z4931,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2044,Z5672,Z2044,Z2044⟩,⟨(R Z2835 u120 120),(R (R Z7003 u30 30) u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z500,Z4277,Z500,Z500⟩,⟨(R u26 Z1417 26),Z5050,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2226 107),(R Z5854 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7286 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4590,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1619 u93 93),Z5318,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6518,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3501,(R (R Z7538 u30 30) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z7764,Z88⟩,⟨Z1114,(R Z4814 u8 8),Z1114,Z1114⟩,⟨Z1888,Z5489,Z1888,Z1888⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6850 u30 30),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4062,Z320,Z320⟩,⟨(R Z1304 u90 90),Z4954,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,Z5754,Z2077,Z2077⟩,⟨(R u113 Z2928 113),(R Z7081 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨Z1433,Z5217,Z1433,Z1433⟩,⟨(R u43 Z2243 43),(R Z6058 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3300,(R Z7422 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z922,(R Z4640 u124 124),Z922,Z922⟩,⟨(R u88 Z1666 88),Z5357,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R Z2485 u80 80),(R Z6588 u30 30),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3575,Z7590,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z150,Z3875,(R Z7783 u30 30),Z150⟩,⟨Z1162,(R Z4859 u8 8),Z1162,Z1162⟩,⟨Z1956,Z5531,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z6883 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,(R Z4109 u124 124),Z341,Z341⟩,⟨(R (R u26 Z1333 26) u30 30),Z4978,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5780 u124 124),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7158,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z615,Z4404,Z615,Z615⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5253,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R Z2294 u124 124),Z6182,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3351,(R Z7458 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z979,Z4708,Z979,Z979⟩,⟨Z1769,Z5391,Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z6662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,Z7619,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7717 u64 64),(R u65 Z23 65)⟩,⟨Z1019,(R Z4774 u8 8),Z1019,Z1019⟩,⟨Z1833,Z5430,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6758,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,(R Z3985 u8 8),Z7819,Z185⟩,⟨Z1190,(R Z4889 u8 8),Z1190,Z1190⟩,⟨Z2018,Z5572,Z2018,Z2018⟩,⟨(R u56 Z2790 56),(R Z6982 u70 70),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4234,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5028,Z1400,Z1400⟩,⟨Z2204,Z5822,Z2204,Z2204⟩,⟨(R Z3077 u64 64),(R Z7248 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z727 16),Z4558,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1591,Z5291,Z1591,Z1591⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨Z3464,(R Z7521 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7747 u64 64),(R u1 Z40 1)⟩,⟨Z1046,(R Z4794 u8 8),Z1046,Z1046⟩,⟨Z1873,Z5473,Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R Z6830 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4024 u8 8),(R Z7841 u64 64),(R u65 Z237 65)⟩,⟨(R (R u88 Z1250 88) u120 120),Z4937,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2049,(R Z5677 u124 124),Z2049,Z2049⟩,⟨(R u56 Z2841 56),(R (R Z7007 u30 30) u70 70),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4302 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,Z5198,Z1421,Z1421⟩,⟨(R u107 Z2230 107),(R Z5954 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3239,Z7401,Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1624 u93 93),Z5322,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6534 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3519,(R Z7556 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7769 u30 30),(R u1 Z101 1)⟩,⟨(R u88 Z1125 88),(R Z4820 u8 8),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1898 45),(R Z5496 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6855 u30 30) u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z324 u8 8),Z4074,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1310 26),Z4959,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2084,Z5760,Z2084,Z2084⟩,⟨Z2946,(R Z7098 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z579,Z4368,Z579,Z579⟩,⟨Z1456,Z5225,Z1456,Z1456⟩,⟨(R u43 Z2247 43),(R Z6072 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7442,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z932,Z4656,Z932,Z932⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5373,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6599 u30 30) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3593,(R Z7596 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3879,(R Z7787 u30 30),(R Z163 u8 8)⟩,⟨Z1166,(R Z4863 u8 8),Z1166,Z1166⟩,⟨Z1967,Z5550,Z1967,Z1967⟩,⟨Z2734,(R Z6915 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z347,Z4118,Z347,Z347⟩,⟨Z1381,Z4996,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3007 43),(R Z7169 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4474,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1575 29),Z5269,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2306 45),Z6218,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,Z7464,Z3357,Z3357⟩⟩,⟨⟨Z986,(R Z4735 u8 8),Z986,Z986⟩,⟨Z1774,(R Z5400 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3652,(R Z7626 u64 64),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7729 u64 64),(R u65 Z27 65)⟩,⟨(R u88 Z1026 88),(R Z4778 u8 8),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1850,Z5447,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z189,(R Z3996 u8 8),(R Z7826 u64 64),Z189⟩,⟨Z1200,(R Z4897 u8 8),Z1200,Z1200⟩,⟨Z2026,Z5580,Z2026,Z2026⟩,⟨(R u56 Z2797 56),(R (R Z6992 u30 30) u70 70),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u26 Z475 26),Z4250,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1409,Z5035,Z1409,Z1409⟩,⟨(R u43 Z2213 43),(R Z5829 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7257 u30 30),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4566,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,(R Z5300 u124 124),Z1605,Z1605⟩,⟨(R u45 Z2334 45),Z6438,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3472,Z7527,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7752,(R u1 Z44 1)⟩,⟨(R Z1090 u93 93),(R Z4801 u8 8),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1879,(R Z5478 u124 124),Z1879,Z1879⟩,⟨(R u56 Z2639 56),(R Z6839 u30 30),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4032 u8 8),(R Z7845 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1254,Z4943,Z1254,Z1254⟩,⟨Z2054,Z5687,Z2054,Z2054⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7021 u64 64) u70 70),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4324,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1425 26),(R Z5205 u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2235 107),Z5990,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3246,Z7407,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4612 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1652,Z5331,Z1652,Z1652⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6553,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3533,(R Z7566 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7774 u30 30),(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),(R Z4839 u8 8),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1931 109),(R Z5507 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z6868 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z330,Z4086,Z330,Z330⟩,⟨(R u26 Z1317 26),Z4965,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2093,(R Z5765 u124 124),Z2093,Z2093⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7138 u30 30),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z594,Z4384,Z594,Z594⟩,⟨(R Z1464 u124 124),Z5230,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2251 43),(R Z6086 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,Z7449,Z3318,Z3318⟩⟩,⟨⟨Z957,Z4674,Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5379 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7600 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3883,(R Z7791 u30 30),(R Z167 u8 8)⟩,⟨(R u88 Z1176 88),(R Z4869 u8 8),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1980,Z5554,Z1980,Z1980⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6937 u30 30) u70 70),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z351,Z4196,Z351,Z351⟩,⟨Z1387,Z5012,Z1387,Z1387⟩,⟨Z2169,Z5797,Z2169,Z2169⟩,⟨(R u43 Z3019 43),Z7200,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4482,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1579,(R Z5274 u124 124),Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z6326,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z7481,Z3375,Z3375⟩⟩,⟨⟨Z992,(R Z4741 u8 8),Z992,Z992⟩,⟨Z1779,Z5407,Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z6702,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3658,(R Z7688 u30 30),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R Z7697 u30 30),(R u1 Z4 1)⟩,⟨Z1003,(R Z4746 u8 8),Z1003,Z1003⟩,⟨(R u43 Z1789 43),Z5421,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R (R Z6722 u30 30) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,(R Z3974 u8 8),Z7803,Z176⟩,⟨(R u88 Z1181 88),(R Z4876 u8 8),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1992 u70 70),Z5561,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6950 u30 30) u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z398 88),Z4218,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1392,(R Z5018 u124 124),Z1392,Z1392⟩,⟨Z2179,Z5806,Z2179,Z2179⟩,⟨(R u107 Z3045 107),(R Z7226 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4494,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 Z1584 29),Z5280,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2322 109),(R Z6366 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7491,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7736 u30 30),(R u65 Z32 65)⟩,⟨Z1031,(R Z4785 u8 8),Z1031,Z1031⟩,⟨Z1859,Z5464,Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z6801,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4011 u8 8),(R Z7832 u64 64),(R u1 Z195 1)⟩,⟨(R u88 Z1233 88),Z4927,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2038,Z5667,Z2038,Z2038⟩,⟨Z2831,(R (R Z7000 u64 64) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u78 Z492 78),Z4260,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1414 26),(R Z5044 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2223 43),Z5842,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z7270,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4580 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1616,Z5313,Z1616,Z1616⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6498 u30 30),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3496,(R Z7534 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7760,(R u65 Z69 65)⟩,⟨Z1101,(R Z4808 u8 8),Z1101,Z1101⟩,⟨Z1885,(R Z5485 u124 124),Z1885,Z1885⟩,⟨Z2652,(R Z6847 u64 64),Z2652,Z2652⟩⟩,⟨⟨Z300,(R Z4048 u8 8),(R Z7851 u64 64),Z300⟩,⟨Z1296,(R Z4949 u124 124),Z1296,Z1296⟩,⟨(R u56 Z2063 56),(R Z5699 u124 124),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u49 Z2902 49),(R (R Z7033 u64 64) u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4346,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,Z5214,Z1430,Z1430⟩,⟨(R u107 Z2240 107),(R Z6028 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3261,(R Z7414 u30 30),Z3261,Z3261⟩⟩,⟨⟨(R u26 Z901 26),Z4630,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u88 Z1660 88),Z5353,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2482,(R Z6574 u30 30),Z2482,Z2482⟩,⟨Z3570,Z7586,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R Z7779 u30 30),(R u65 Z130 65)⟩,⟨Z1159,(R Z4844 u8 8),Z1159,Z1159⟩,⟨Z1949,Z5526,Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z6876,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z335,Z4098,Z335,Z335⟩,⟨(R (R u26 Z1329 26) u30 30),Z4973,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R Z2101 u120 120),Z5774,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7150,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4398,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),Z5250,(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u107 Z2273 107),Z6162,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3325,(R Z7455 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z967,(R Z4698 u124 124),Z967,Z967⟩,⟨Z1755,(R Z5387 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6654,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,Z7610,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R (R Z7704 u30 30) u64 64),(R u65 Z20 65)⟩,⟨(R u88 Z1016 88),(R Z4769 u8 8),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u107 Z1819 107),Z5425,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z6739 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z181,(R Z3982 u8 8),Z7813,Z181⟩,⟨Z1185,(R Z4882 u8 8),Z1185,Z1185⟩,⟨Z1996,Z5567,Z1996,Z1996⟩,⟨(R Z2785 u126 126),(R (R Z6962 u30 30) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4228,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z5023,Z1397,Z1397⟩,⟨Z2201,Z5817,Z2201,Z2201⟩,⟨(R Z3074 u64 64),Z7244,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4554,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u29 Z1588 29),Z5286,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3437,Z7514,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R (R Z7740 u30 30) u64 64),(R u1 Z37 1)⟩,⟨Z1039,(R Z4791 u8 8),Z1039,Z1039⟩,⟨Z1867,Z5468,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4019 u8 8),(R Z7836 u64 64),(R u65 Z231 65)⟩,⟨(R u88 Z1241 88),Z4932,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2046,Z5673,Z2046,Z2046⟩,⟨(R Z2836 u120 120),(R (R Z7004 u30 30) u70 70),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4279,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1418,(R Z5055 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2227 107),Z5856,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7288,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4592,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1620 u93 93),Z5319,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6526,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3505,Z7544,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R Z7765 u64 64),(R u1 Z89 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z4816 u8 8),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1889,(R Z5491 u124 124),Z1889,Z1889⟩,⟨(R Z2677 u120 120),(R Z6851 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4064,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1305 u90 90) u93 93),Z4956,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2079,Z5755,Z2079,Z2079⟩,⟨(R u113 Z2934 113),(R Z7086 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4358 u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1444,(R Z5219 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2244 43),(R Z6062 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7434,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z925,Z4646,Z925,Z925⟩,⟨(R u88 Z1669 88),Z5358,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R Z2486 u80 80),(R Z6594 u30 30),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3579,Z7592,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3876,(R Z7784 u30 30),Z156⟩,⟨Z1163,(R Z4860 u8 8),Z1163,Z1163⟩,⟨Z1959,Z5543,Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R (R Z6892 u30 30) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z343,(R Z4110 u124 124),Z343,Z343⟩,⟨Z1360,Z4992,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5782,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2999,(R Z7162 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),(R Z4410 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1572,(R Z5255 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2298 45),Z6194,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,(R Z7459 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z983,(R Z4726 u124 124),Z983,Z983⟩,⟨Z1770,Z5392,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6670 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R Z7622 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7719,(R u65 Z24 65)⟩,⟨(R u88 Z1020 88),(R Z4775 u8 8),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1837,Z5444,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6763 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,(R Z3986 u8 8),(R Z7822 u64 64),Z186⟩,⟨Z1191,(R (R Z4891 u8 8) u124 124),Z1191,Z1191⟩,⟨Z2020,(R Z5574 u124 124),Z2020,Z2020⟩,⟨(R u56 Z2793 56),(R (R Z6983 u30 30) u70 70),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1403,Z5030,Z1403,Z1403⟩,⟨Z2205,Z5823,Z2205,Z2205⟩,⟨(R Z3078 u64 64),Z7253,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 Z732 16),Z4559,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1592,Z5292,Z1592,Z1592⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R Z7522 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7748,(R u1 Z41 1)⟩,⟨Z1065,(R (R Z4796 u8 8) u124 124),Z1065,Z1065⟩,⟨Z1875,Z5474,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z6831,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4028 u8 8),(R Z7842 u64 64),(R u65 Z239 65)⟩,⟨(R (R u88 Z1251 88) u120 120),Z4938,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2050,Z5681,Z2050,Z2050⟩,⟨(R u56 Z2843 56),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4304 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1422,Z5199,Z1422,Z1422⟩,⟨(R u107 Z2232 107),Z5962,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3241,(R Z7402 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4602,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R Z5324 u124 124),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6542,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3521,(R Z7560 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R Z7771 u30 30),(R u65 Z115 65)⟩,⟨Z1128,(R Z4821 u8 8),Z1128,Z1128⟩,⟨(R u109 Z1918 109),Z5498,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6857,Z2681,Z2681⟩⟩,⟨⟨(R Z325 u8 8),Z4076,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1311 26),Z4960,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2086,Z5761,Z2086,Z2086⟩,⟨Z2949,(R Z7106 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z582 16),Z4374,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5226,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R Z6074 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7443 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4662 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5374,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6600 u30 30) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3595,(R Z7597 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3880,(R Z7788 u30 30),(R Z164 u8 8)⟩,⟨Z1167,(R (R Z4865 u8 8) u124 124),Z1167,Z1167⟩,⟨Z1970,Z5551,Z1970,Z1970⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6916 u64 64) u70 70),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z348,Z4120,Z348,Z348⟩,⟨Z1382,Z4997,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5793 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7171 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4476,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1576 29),Z5270,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2310 45),Z6298,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3359,(R Z7467 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z988,(R Z4736 u8 8),Z988,Z988⟩,⟨Z1775,Z5402,Z1775,Z1775⟩,⟨Z2522,(R Z6697 u64 64),Z2522,Z2522⟩,⟨Z3653,(R Z7629 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7731 u64 64),(R u65 Z28 65)⟩,⟨(R u88 Z1027 88),(R Z4779 u8 8),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1852,Z5448,Z1852,Z1852⟩,⟨Z2574,Z6788,Z2574,Z2574⟩⟩,⟨⟨Z190,(R Z4002 u8 8),Z7827,Z190⟩,⟨(R u88 Z1228 88),(R (R Z4902 u8 8) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2028,(R Z5585 u124 124),Z2028,Z2028⟩,⟨Z2807,(R Z6994 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u26 Z479 26),Z4252,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1410,Z5036,Z1410,Z1410⟩,⟨(R u43 Z2214 43),Z5831,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7258 u30 30),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4568,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6442,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3488,Z7529,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z7753 u64 64),(R u1 Z45 1)⟩,⟨Z1091,(R Z4803 u8 8),Z1091,Z1091⟩,⟨Z1880,Z5480,Z1880,Z1880⟩,⟨(R u56 Z2645 56),Z6842,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4039 u8 8) u124 124),Z7846,(R Z270 u8 8)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z4944,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u56 Z2055 56),(R Z5690 u124 124),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7026 u64 64) u70 70),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4330,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1426 26),Z5208,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2236 107),Z5998,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3250,Z7408,Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4620,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1653 88),Z5334,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,⟨Z3563,Z7578,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R (R Z7775 u30 30) u64 64),(R u65 Z125 65)⟩,⟨(R u88 Z1136 88),(R Z4840 u8 8),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1939,Z5522,Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,⟨(R u26 Z1321 26),Z4967,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2096 u120 120),Z5767,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u26 Z2962 26),(R Z7140 u30 30),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z605,Z4386,Z605,Z605⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5232 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z6094 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3319,Z7451,Z3319,Z3319⟩⟩,⟨⟨Z958,Z4676,Z958,Z958⟩,⟨Z1731,Z5382,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6622,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R Z7601 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z172,Z3884,(R Z7792 u30 30),Z172⟩,⟨(R u88 Z1177 88),(R Z4870 u8 8),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1981,(R Z5556 u124 124),Z1981,Z1981⟩,⟨(R u56 Z2750 56),(R Z6938 u70 70),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z352,Z4200,Z352,Z352⟩,⟨Z1388,Z5013,Z1388,Z1388⟩,⟨Z2175,(R Z5799 u124 124),Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z7201 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4486,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1580,Z5276,Z1580,Z1580⟩,⟨(R u109 Z2315 109),Z6342,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,(R Z7482 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z993,(R Z4742 u8 8),Z993,Z993⟩,⟨Z1780,(R Z5409 u124 124),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z6709 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,Z7689,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R Z7701 u30 30),(R u1 Z8 1)⟩,⟨Z1004,(R (R Z4748 u8 8) u124 124),Z1004,Z1004⟩,⟨Z1807,Z5422,Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R Z6724 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,(R Z3975 u8 8),(R Z7807 u64 64),Z177⟩,⟨(R u88 Z1182 88),(R Z4877 u8 8),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1993 u70 70),(R Z5563 u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6958 u64 64) u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4220,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1393,Z5020,Z1393,Z1393⟩,⟨Z2195,(R Z5808 u124 124),Z2195,Z2195⟩,⟨(R Z3047 u124 124),Z7238,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4496,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 Z1585 29),(R Z5282 u124 124),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,(R Z7492 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7737 u30 30),(R u65 Z34 65)⟩,⟨(R u88 Z1032 88),(R Z4787 u8 8),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1862,Z5465,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z6805 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4012 u8 8),Z7833,(R u1 Z200 1)⟩,⟨(R u88 Z1235 88),Z4928,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2041,(R Z5669 u124 124),Z2041,Z2041⟩,⟨Z2833,(R (R Z7001 u30 30) u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z496 78),Z4268,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1415 26),Z5046,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2224 43),Z5846,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z7271 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z784 16),Z4586,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1617,Z5315,Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z6506,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,(R Z7535 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7761,(R u65 Z70 65)⟩,⟨Z1102,(R (R Z4810 u8 8) u124 124),Z1102,Z1102⟩,⟨Z1886,Z5487,Z1886,Z1886⟩,⟨Z2670,(R Z6848 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z315,Z4054,(R Z7852 u64 64),Z315⟩,⟨(R (R Z1301 u90 90) u93 93),Z4951,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u56 Z2066 56),Z5701,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2921 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4348,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1431,Z5215,Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R Z6034 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3262,Z7415,Z3262,Z3262⟩⟩,⟨⟨Z906,Z4632,Z906,Z906⟩,⟨(R u88 Z1662 88),Z5354,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R Z2483 u80 80),(R Z6582 u30 30),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,(R Z7587 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R Z7781 u30 30) u64 64),Z139⟩,⟨Z1160,(R (R Z4846 u8 8) u124 124),Z1160,Z1160⟩,⟨Z1950,Z5527,Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R Z6877 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z336,Z4100,Z336,Z336⟩,⟨(R (R u26 Z1330 26) u30 30),Z4974,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2102,(R Z5776 u124 124),Z2102,Z2102⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7151 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4400,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),Z5251,(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u107 Z2275 107),(R Z6166 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3335,(R Z7456 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z970,(R Z4700 u124 124),Z970,Z970⟩,⟨Z1756,Z5389,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R Z7611 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7710,(R u65 Z21 65)⟩,⟨Z1017,(R Z4770 u8 8),Z1017,Z1017⟩,⟨(R u107 Z1827 107),Z5426,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6742,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,(R Z3983 u8 8),(R Z7816 u64 64),Z182⟩,⟨Z1186,(R Z4884 u8 8),Z1186,Z1186⟩,⟨Z2006,(R Z5569 u124 124),Z2006,Z2006⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6963 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4230,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,Z5024,Z1398,Z1398⟩,⟨Z2202,Z5818,Z2202,Z2202⟩,⟨(R Z3075 u64 64),Z7246,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4556,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1589,Z5287,Z1589,Z1589⟩,⟨(R u109 Z2327 109),(R Z6414 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3460,Z7517,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7743,(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z4792 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1869,(R Z5470 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z6817 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4020 u8 8),Z7838,(R u65 Z232 65)⟩,⟨(R u88 Z1244 88),(R Z4934 u124 124),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2047,Z5674,Z2047,Z2047⟩,⟨(R Z2837 u120 120),(R (R Z7005 u30 30) u70 70),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z509 u90 90),Z4280,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1419,Z5193,Z1419,Z1419⟩,⟨(R u107 Z2228 107),(R Z5861 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3236 u64 64),(R Z7289 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4594,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1621 u93 93),Z5320,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6530 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3506,(R Z7545 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7767 u64 64),(R u1 Z91 1)⟩,⟨(R u88 Z1122 88),(R Z4817 u8 8),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1890,Z5493,Z1890,Z1890⟩,⟨(R Z2678 u124 124),(R Z6852 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z322 u8 8),Z4066,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1306 u93 93),Z4957,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨(R u113 Z2937 113),(R Z7094 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4360 u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1445,Z5221,Z1445,Z1445⟩,⟨(R u43 Z2245 43),(R (R Z6066 u30 30) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7435 u30 30),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4648,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1674 u80 80),(R Z5360 u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z6597 u30 30) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,Z7593,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,Z3877,(R Z7785 u30 30),Z161⟩,⟨Z1164,(R Z4861 u8 8),Z1164,Z1164⟩,⟨Z1962,Z5546,Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z6907 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,(R Z4111 u124 124),Z344,Z344⟩,⟨Z1362,Z4993,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5789,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3002 43),Z7165,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4412 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1573 29),Z5257,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2299 45),Z6206,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,(R (R Z7460 u30 30) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z984,(R Z4728 u124 124),Z984,Z984⟩,⟨Z1771,(R Z5394 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z6677,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3641,Z7624,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,Z7725,(R u65 Z25 65)⟩,⟨(R u88 Z1021 88),(R Z4776 u8 8),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1841,Z5445,Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6784 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z187,(R Z3987 u8 8),Z7823,Z187⟩,⟨Z1192,(R Z4893 u8 8),Z1192,Z1192⟩,⟨Z2021,Z5576,Z2021,Z2021⟩,⟨(R u56 Z2795 56),(R Z6988 u70 70),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z463,(R Z4242 u124 124),Z463,Z463⟩,⟨Z1407,Z5031,Z1407,Z1407⟩,⟨Z2206,(R Z5825 u124 124),Z2206,Z2206⟩,⟨(R u109 Z3143 109),Z7255,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨Z1603,(R Z5295 u124 124),Z1603,Z1603⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,Z7523,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7749,(R u1 Z42 1)⟩,⟨Z1084,(R Z4798 u8 8),Z1084,Z1084⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨Z2628,Z6833,Z2628,Z2628⟩⟩,⟨⟨(R Z244 u70 70),(R Z4030 u8 8),Z7843,(R Z244 u70 70)⟩,⟨(R (R u88 Z1252 88) u120 120),Z4940,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2051,Z5682,Z2051,Z2051⟩,⟨(R u56 Z2846 56),(R Z7012 u70 70),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4314,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1423,Z5200,Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z5978,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3242,Z7403,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1631 16),Z5326,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6549,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3524,(R Z7563 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R Z7772 u30 30),(R u65 Z116 65)⟩,⟨Z1130,(R (R Z4823 u8 8) u124 124),Z1130,Z1130⟩,⟨(R u109 Z1924 109),(R Z5500 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z6862 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z4082,Z328,Z328⟩,⟨(R u26 Z1315 26),Z4961,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,Z5762,Z2088,Z2088⟩,⟨(R u26 Z2950 26),Z7132,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z589,Z4376,Z589,Z589⟩,⟨(R (R Z1462 u90 90) u124 124),Z5227,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2249 43),(R Z6078 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7444 u30 30),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4664 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5376,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6602,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R Z7598 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z165,Z3881,(R Z7789 u30 30),Z165⟩,⟨Z1168,(R Z4867 u8 8),Z1168,Z1168⟩,⟨Z1972,Z5552,Z1972,Z1972⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6935 u70 70),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z349,Z4190,Z349,Z349⟩,⟨Z1383,(R Z4999 u124 124),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5795,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3015 43),Z7191,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4478,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1577,Z5271,Z1577,Z1577⟩,⟨(R (R u45 Z2312 45) u61 61),Z6306,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3372,(R Z7473 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z989,(R Z4737 u8 8),Z989,Z989⟩,⟨Z1776,Z5403,Z1776,Z1776⟩,⟨(R u49 Z2523 49),(R Z6698 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3654,(R Z7631 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7732 u64 64),(R u65 Z29 65)⟩,⟨(R u88 Z1028 88),(R (R Z4781 u8 8) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1853,Z5449,Z1853,Z1853⟩,⟨Z2575,(R Z6792 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z191,(R Z4003 u8 8),Z7828,Z191⟩,⟨(R u88 Z1229 88),Z4921,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2029,Z5663,Z2029,Z2029⟩,⟨Z2827,(R Z6996 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R Z481 u14 14),Z4254,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1411,Z5037,Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z5836 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7261 u30 30),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4570,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1607,(R Z5304 u124 124),Z1607,Z1607⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6446 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3489,(R Z7530 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7754,(R u65 Z63 65)⟩,⟨(R Z1093 u93 93),(R Z4804 u8 8),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1881,Z5481,Z1881,Z1881⟩,⟨(R u56 Z2646 56),Z6843,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4040 u8 8) u124 124),(R Z7848 u64 64),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1257 26),Z4945,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u56 Z2057 56),Z5693,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7029 u70 70),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4332,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1427 26),Z5210,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2237 107),Z6006,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3252,(R Z7410 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4624,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1655,Z5335,Z1655,Z1655⟩,⟨(R Z2456 u64 64),Z6562,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3564,(R Z7579 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7776 u30 30),(R u65 Z126 65)⟩,⟨Z1139,(R Z4841 u8 8),Z1139,Z1139⟩,⟨Z1943,Z5523,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6870,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,⟨(R u26 Z1322 26),Z4969,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2098 u120 120),Z5768,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7141 u30 30),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z606,Z4388,Z606,Z606⟩,⟨(R u29 Z1477 29),Z5234,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2269 107),(R (R Z6098 u64 64) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3320,(R Z7452 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z959,(R Z4682 u124 124),Z959,Z959⟩,⟨Z1742,Z5383,Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R Z7602 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z3885,(R (R Z7793 u30 30) u64 64),Z173⟩,⟨(R u88 Z1178 88),(R Z4871 u8 8),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1986,Z5558,Z1986,Z1986⟩,⟨(R u62 Z2754 62),(R Z6939 u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u88 Z385 88),Z4206,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1389,Z5014,Z1389,Z1389⟩,⟨Z2176,Z5801,Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7216,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4488,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1581,Z5277,Z1581,Z1581⟩,⟨(R u109 Z2316 109),(R Z6346 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3380,Z7484,Z3380,Z3380⟩⟩,⟨⟨Z997,(R Z4743 u8 8),Z997,Z997⟩,⟨Z1781,Z5411,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z6710 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,Z7693,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7702 u30 30),(R u1 Z18 1)⟩,⟨Z1005,(R Z4750 u8 8),Z1005,Z1005⟩,⟨(R u107 Z1815 107),Z5423,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6725 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,(R Z3976 u8 8),Z7810,Z178⟩,⟨(R u88 Z1183 88),(R Z4878 u8 8),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1994 u70 70),Z5565,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2783 u120 120),(R Z6960 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z406,Z4222,Z406,Z406⟩,⟨Z1394,Z5021,Z1394,Z1394⟩,⟨Z2196,Z5810,Z2196,Z2196⟩,⟨Z3067,(R Z7239 u30 30),Z3067,Z3067⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4502 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u29 Z1586 29),Z5284,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2324 109),(R Z6398 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3415,(R Z7500 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7738 u30 30),Z35⟩,⟨(R u88 Z1033 88),(R Z4789 u8 8),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1863,Z5466,Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6808,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4015 u8 8),Z7834,(R u1 Z206 1)⟩,⟨(R u88 Z1238 88),Z4929,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2043,Z5671,Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R (R Z7002 u30 30) u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4276,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1416 26),(R Z5048 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2225 43),(R Z5851 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7285,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4588,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1618,Z5317,Z1618,Z1618⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6514,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3500,(R Z7536 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R Z7762 u64 64),(R u65 Z71 65)⟩,⟨Z1105,(R Z4812 u8 8),Z1105,Z1105⟩,⟨Z1887,Z5488,Z1887,Z1887⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6849 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z318,Z4056,Z318,Z318⟩,⟨(R (R Z1302 u90 90) u93 93),Z4952,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2076,Z5753,Z2076,Z2076⟩,⟨(R u113 Z2924 113),(R Z7073 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4350,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,Z5216,Z1432,Z1432⟩,⟨Z2242,(R Z6050 u70 70),Z2242,Z2242⟩,⟨Z3263,Z7421,Z3263,Z3263⟩⟩,⟨⟨Z921,(R Z4638 u124 124),Z921,Z921⟩,⟨Z1664,Z5355,Z1664,Z1664⟩,⟨(R Z2484 u80 80),(R Z6586 u30 30),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3574,(R Z7588 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7782 u30 30),Z141⟩,⟨Z1161,(R Z4848 u8 8),Z1161,Z1161⟩,⟨Z1955,(R Z5529 u124 124),Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z6880 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,Z4104,Z340,Z340⟩,⟨(R u26 Z1331 26),(R Z4976 u124 124),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5778,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7157 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4402,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u78 Z1559 78),Z5252,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2277 107),Z6178,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,(R Z7457 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z971,Z4706,Z971,Z971⟩,⟨Z1768,Z5390,Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R Z7617 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R Z7711 u64 64),(R u65 Z22 65)⟩,⟨Z1018,(R Z4772 u8 8),Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R Z5428 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R Z6755 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z184,(R Z3984 u8 8),(R Z7817 u64 64),Z184⟩,⟨Z1188,(R (R Z4886 u8 8) u124 124),Z1188,Z1188⟩,⟨Z2017,Z5571,Z2017,Z2017⟩,⟨Z2787,(R (R Z6970 u64 64) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R Z5026 u124 124),Z1399,Z1399⟩,⟨Z2203,(R Z5820 u124 124),Z2203,Z2203⟩,⟨Z3076,(R Z7247 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z724,Z4557,Z724,Z724⟩,⟨Z1590,(R Z5289 u124 124),Z1590,Z1590⟩,⟨(R u109 Z2328 109),Z6418,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,Z7520,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z7746,(R u1 Z39 1)⟩,⟨Z1045,(R Z4793 u8 8),Z1045,Z1045⟩,⟨Z1870,Z5472,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z6829,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4023 u8 8),(R Z7839 u64 64),(R u65 Z233 65)⟩,⟨(R (R u88 Z1249 88) u120 120),Z4936,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2048,Z5675,Z2048,Z2048⟩,⟨(R Z2838 u120 120),(R (R Z7006 u30 30) u70 70),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1420,Z5194,Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R Z5867 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3238,(R Z7292 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4596,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1622 u93 93),Z5321,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6532 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3517,(R Z7551 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R Z7768 u64 64),(R u1 Z100 1)⟩,⟨(R u88 Z1123 88),(R Z4818 u8 8),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u45 Z1892 45),Z5494,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6853 u30 30),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),Z4068,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1309 26),Z4958,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2082,(R Z5758 u124 124),Z2082,Z2082⟩,⟨Z2942,Z7097,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z577 16),Z4366,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨(R u43 Z2246 43),(R Z6070 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7440,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4652,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5362,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6598 u30 30) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3591,Z7595,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3878,(R (R Z7786 u30 30) u64 64),(R Z162 u8 8)⟩,⟨Z1165,(R Z4862 u8 8),Z1165,Z1165⟩,⟨Z1964,(R Z5548 u124 124),Z1964,Z1964⟩,⟨Z2731,(R (R Z6908 u30 30) u70 70),Z2731,Z2731⟩⟩,⟨⟨Z346,(R Z4112 u124 124),Z346,Z346⟩,⟨Z1365,Z4994,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5790,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7166 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,Z4418,Z618,Z618⟩,⟨(R u29 Z1574 29),Z5268,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2301 45),Z6214,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3355,Z7463,Z3355,Z3355⟩⟩,⟨⟨Z985,(R Z4734 u8 8),Z985,Z985⟩,⟨Z1772,Z5396,Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z6682,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3651,Z7625,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,Z7728,(R u65 Z26 65)⟩,⟨(R u88 Z1022 88),(R Z4777 u8 8),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1849,Z5446,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6786,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z188,(R Z3995 u8 8),Z7825,Z188⟩,⟨Z1193,(R (R Z4895 u8 8) u124 124),Z1193,Z1193⟩,⟨Z2025,(R Z5578 u124 124),Z2025,Z2025⟩,⟨(R u56 Z2796 56),(R (R Z6991 u64 64) u70 70),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4244 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1408,(R Z5033 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2210 43),Z5827,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3145 109),(R Z7256 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z764,Z4564,Z764,Z764⟩,⟨Z1604,Z5298,Z1604,Z1604⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6434,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3471,Z7526,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,Z7750,(R u1 Z43 1)⟩,⟨(R Z1089 u93 93),(R Z4799 u8 8),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨(R u56 Z2633 56),(R Z6838 u64 64),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4031 u8 8),Z7844,(R (R Z268 u8 8) u14 14)⟩,⟨(R (R u88 Z1253 88) u120 120),Z4942,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R u56 Z2052 56),(R Z5684 u124 124),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2852 56),(R (R Z7015 u64 64) u70 70),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4322,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1424 26),Z5203,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2234 107),Z5986,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3244,Z7406,Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4610 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5330,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6550,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3528,(R Z7565 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7773 u30 30),(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),(R Z4825 u8 8),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1925 109),Z5502,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2687 49),Z6863,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z329,Z4084,Z329,Z329⟩,⟨(R u26 Z1316 26),(R Z4963 u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2090,Z5763,Z2090,Z2090⟩,⟨(R u62 Z2958 62),(R Z7136 u64 64),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z593,Z4382,Z593,Z593⟩,⟨(R (R Z1463 u90 90) u124 124),Z5229,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2250 43),(R Z6080 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,Z7448,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4672,Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6613,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7599 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3882,(R (R Z7790 u30 30) u64 64),(R Z166 u8 8)⟩,⟨(R u88 Z1175 88),(R Z4868 u8 8),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1975,Z5553,Z1975,Z1975⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6936 u70 70),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z350,Z4194,Z350,Z350⟩,⟨Z1385,Z5001,Z1385,Z1385⟩,⟨Z2155,Z5796,Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R Z7193 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4480,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1578,Z5272,Z1578,Z1578⟩,⟨(R u109 Z2313 109),Z6310,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z7478 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z991,(R Z4739 u8 8),Z991,Z991⟩,⟨Z1778,(R Z5405 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R Z6700 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,(R Z7632 u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7733 u30 30),(R u65 Z30 65)⟩,⟨Z1029,(R Z4783 u8 8),Z1029,Z1029⟩,⟨Z1856,(R Z5451 u124 124),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6797 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,(R Z4004 u8 8),(R Z7829 u64 64),Z192⟩,⟨(R u88 Z1230 88),Z4922,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2032,Z5664,Z2032,Z2032⟩,⟨Z2828,(R Z6997 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z486 78),Z4256,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(R Z5039 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2217 43),Z5838,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z7263 u30 30),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4572,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1608,Z5306,Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R Z6448 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R Z7531 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7757,(R u65 Z64 65)⟩,⟨(R Z1094 u93 93),(R Z4805 u8 8),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1882,Z5482,Z1882,Z1882⟩,⟨(R u56 Z2647 56),Z6844,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4046 u8 8),Z7849,(R Z272 u14 14)⟩,⟨(R u26 Z1258 26),Z4946,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2060,(R Z5695 u124 124),Z2060,Z2060⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7030 u64 64) u70 70),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4340,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1428 26),Z5212,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2238 107),Z6008,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3258,Z7412,Z3258,Z3258⟩⟩,⟨⟨Z883,Z4626,Z883,Z883⟩,⟨(R u88 Z1656 88),(R Z5337 u124 124),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨Z2475,(R Z6568 u64 64),Z2475,Z2475⟩,⟨Z3566,Z7580,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R Z7777 u30 30),(R u65 Z127 65)⟩,⟨(R Z1146 u70 70),(R Z4842 u8 8),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1944,Z5524,Z1944,Z1944⟩,⟨(R u113 Z2712 113),Z6871,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z333,Z4092,Z333,Z333⟩,⟨(R u26 Z1323 26),Z4970,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2099 u120 120),Z5769,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7142 u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z607,Z4392,Z607,Z607⟩,⟨(R u29 Z1478 29),Z5248,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u107 Z2270 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3321,(R Z7453 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z960,(R Z4684 u124 124),Z960,Z960⟩,⟨Z1753,Z5384,Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,(R (R Z7604 u30 30) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z174,Z3886,(R (R Z7795 u30 30) u64 64),Z174⟩,⟨(R u88 Z1179 88),(R (R Z4873 u8 8) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1990,Z5559,Z1990,Z1990⟩,⟨Z2770,(R (R Z6945 u64 64) u70 70),Z2770,Z2770⟩⟩,⟨⟨Z386,Z4214,Z386,Z386⟩,⟨Z1390,Z5015,Z1390,Z1390⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨(R u107 Z3042 107),Z7217,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4490,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1582,Z5278,Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R Z6348 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,(R Z7485 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z998,(R Z4744 u8 8),Z998,Z998⟩,⟨Z1782,(R Z5416 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z6712 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,Z7695,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39503 ok39503)
