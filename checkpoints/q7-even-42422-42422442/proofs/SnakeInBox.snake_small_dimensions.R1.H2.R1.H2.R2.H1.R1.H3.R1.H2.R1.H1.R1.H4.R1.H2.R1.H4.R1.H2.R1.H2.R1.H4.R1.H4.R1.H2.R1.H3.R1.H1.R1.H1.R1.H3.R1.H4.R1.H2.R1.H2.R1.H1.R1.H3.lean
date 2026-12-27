import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s38739 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326259) (lf 90119) (lf 90119)) (node (lf 1044928033423917192) (lf 116559775957036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630279) (lf 1071979317867429924) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 8560136008302017871892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110510650499207) (lf 3342691) (lf 110510650499207) (lf 110510650499207)) (node (lf 532521) (lf 8265006123018195828766) (lf 532521) (lf 532521)) (node (lf 131956429406408) (lf 1062977070374420584) (lf 131956429406408) (lf 131956429406408)) (node (lf 140203907735783) (lf 1099009161700474990) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520417976457) (lf 13423108168) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857885867424759956) (lf 9150666041026793046100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950553) (lf 720654015100207116) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 8560090984400371990570) (lf 8523817079) (lf 8523817079))) (node (node (lf 123158188531870) (lf 86871082516496) (lf 123158188531870) (lf 123158188531870)) (node (lf 68723570810925) (lf 950357387439915022) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 134153170223166) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 113262583201856) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460469257547055112) (lf 14966636582) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8855486620552901755048) (lf 846766900637040676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9150539916047970631720) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 6051162634893771505672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171752) (lf 9002776810074652622884) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5704687637) (lf 16107044931) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 1004396184519131144) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 765699906978791436) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 9003074050948594499626) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414891845003001860) (lf 7084261372214724771856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 116009215361044) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 101164599672846) (lf 7315726437) (lf 7315726437)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 131955220676686) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053955576127045770) (lf 950363987328352312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 11141382182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94567664820362) (lf 3383707) (lf 94567664820362) (lf 94567664820362)) (node (lf 64324987412501) (lf 9372062976718496792620) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 828750301493657608) (lf 680007) (lf 680007)) (node (lf 66528306159701) (lf 8707709969688055742500) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 153937533927444) (lf 1144021518340046878) (lf 153937533927444) (lf 153937533927444)) (node (lf 136901614280873) (lf 950337596096102412) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402717) (lf 8781388846397831544844) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 129754318340146) (lf 2056315) (lf 2056315))) (node (node (lf 127004935774343) (lf 7379562399781945344016) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 116009483894820) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 801728704534691860) (lf 15906676901) (lf 15906676901)) (lf 3293453))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 352271) (lf 138555109113976) (lf 352271) (lf 352271)) (node (lf 13893165199) (lf 14161510460) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399416036) (lf 12349341752) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 927820697673220230) (lf 10603487262) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702859460787) (lf 8855392024062220468288) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 6789149491433807593480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028053) (lf 8707664934791293583398) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88521357582479) (lf 1116998268757737507) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819259563) (lf 950367282910494732) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 6789203536828359393292) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 104466221613116) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 1728672) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 8707610881700160389140) (lf 16040911015) (lf 16040911015)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 950357389050527782) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 8707718968091217477652) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (node (lf 925761) (lf 9150666011339979096094) (lf 925761) (lf 925761)) (node (lf 1080987069697294480) (lf 15570985064) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140203773452495) (lf 6789149506826970382372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 720655664502898824) (lf 13825065027) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228325427) (lf 950336496316022792) (lf 4228325427) (lf 4228325427)) (node (lf 761931) (lf 78074720927756) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 8707691958588081111082) (lf 8523800679) (lf 8523800679))) (node (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 1423205656064065580) (lf 950362884998135822) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1876131) (lf 130851279847436) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 129755526299716) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 4094009381) (lf 136352327729216) (lf 4094009381) (lf 4094009381)) (node (lf 13490512009) (lf 14966669354) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 1071946882005975076) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 9371954888128416448552) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 8707493781512778776584) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175177961) (lf 8560090981101837107236) (lf 16175177961) (lf 16175177961))) (node (node (lf 98966046916740) (lf 16643981379) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120705081) (lf 950363984107126792) (lf 8120705081) (lf 8120705081)) (node (lf 2056415) (lf 1062937482385784844) (lf 2056415) (lf 2056415)) (node (lf 13872496542763149099064) (lf 134151828045866) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125905692598437) (lf 7084306408210998558736) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 950357387842568212) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 8781505941087655018510) (lf 7852630117) (lf 7852630117)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 123159530176596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495254454881517580) (lf 1062972119954849848) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 8389533805) (lf 882798996190953514) (lf 8389533805) (lf 8389533805))) (node (node (lf 17043571204103) (lf 3506559) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638464533) (lf 9298023803242437673012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 1098966279136378888) (lf 1827033) (lf 1827033)) (node (lf 66528306045013) (lf 104464611000356) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080595987) (lf 1080971124227833896) (lf 2080595987) (lf 2080595987)) (node (lf 136352328261812) (lf 122606285062156) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305045) (lf 7231871351402665394188) (lf 15101305045) (lf 15101305045)) (node (lf 8523833459) (lf 9002857885863061717048) (lf 8523833459) (lf 8523833459))) (node (node (lf 126455045701766) (lf 9298275985030361579536) (lf 126455045701766) (lf 126455045701766)) (node (lf 1441187619047702584) (lf 116010423418930) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 1044923084413141012) (lf 1892455) (lf 1892455)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 909351) (lf 7822176178857304195102) (lf 909351) (lf 909351)) (node (lf 131405532684431) (lf 1071972722542493758) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598572) (lf 1098981673909780540) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 9372026958916594040896) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901717) (lf 7010528434717234380808) (lf 8120901717) (lf 8120901717)) (node (lf 136905641074869) (lf 8560136018197622521894) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 12013887643) (lf 1071972719187050508) (lf 12013887643) (lf 12013887643)) (node (lf 193520556818520) (lf 6936804511016068513804) (lf 193520556818520) (lf 193520556818520)) (node (lf 114852565098911132447113276) (lf 127555966140476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 1004393987374891044) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 93468420816916) (lf 1908841) (lf 1908841)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 113261777895476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503777927) (lf 950367284655325222) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899561) (lf 9003074038853966594068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362444817) (lf 7822284270745919422504) (lf 4362444817) (lf 4362444817)) (node (lf 1745107) (lf 1099008065611399276) (lf 1745107) (lf 1745107)) (node (lf 1144046262788374734) (lf 91270471270436) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (node (lf 7986372647) (lf 1004380791356112904) (lf 7986372647) (lf 7986372647)) (node (lf 680011) (lf 6567707499954620760076) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 8707709972986590625834) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351843) (lf 123154966773776) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1044957718626762766) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1071944681774759950) (lf 1990891) (lf 1990891)) (node (lf 115457101795695841518534718) (lf 134155988795496) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 4630618117) (lf 4630618117)) (node (lf 7315365933) (lf 116561655005256) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 950367285460631602) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 801732003874881574) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020038157) (lf 3187075) (lf 3020038157) (lf 3020038157)) (node (lf 31339638579237) (lf 9297969755648862617644) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 6051171642093026263048) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 6936804524210208047140) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 16912449603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 1062965519663857672) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 6272631652368769122316) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 101167015591986) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229502117) (lf 9371702673355143708688) (lf 125906229502117) (lf 125906229502117)) (node (lf 1040447) (lf 950367283447365652) (lf 1040447) (lf 1040447)) (node (lf 7852564517) (lf 107761669537806) (lf 7852564517) (lf 7852564517)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 139652204838996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 14966784056) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 11409817642) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080497671) (lf 878294295977984016) (lf 2080497671) (lf 2080497671)) (node (lf 64325524299813) (lf 9150666023434607001652) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 6936714436824497684488) (lf 1728711) (lf 1728711)) (node (lf 112434528969722038816768052) (lf 127554355527716) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302683) (lf 954870335466537012) (lf 1302683) (lf 1302683)) (node (lf 12819341491) (lf 1004393985764278284) (lf 12819341491) (lf 12819341491)) (node (lf 794719) (lf 6789167508031340363788) (lf 794719) (lf 794719)) (node (lf 2072827) (lf 107764488110136) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241189) (lf 105563719991326) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171361) (lf 116011094507580) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927751) (lf 6272631656766815633428) (lf 7449927751) (lf 7449927751)) (lf 3473689))) (node (node (node (lf 4899020807) (lf 3440993) (lf 4899020807) (lf 4899020807)) (node (lf 2886000655) (lf 7379472335485979164702) (lf 2886000655) (lf 2886000655)) (node (lf 13893181585) (lf 14966833214) (lf 13893181585) (lf 13893181585)) (node (lf 69826572574799) (lf 1044942876427747396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957193) (lf 13087637548) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025317) (lf 9298167929425630068808) (lf 134702591025317) (lf 134702591025317)) (node (lf 794713) (lf 101164197019656) (lf 794713) (lf 794713)) (node (lf 134705544077493) (lf 104464745218086) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843072142) (lf 1135023667417153620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004373065187482) (lf 14161117196) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 843877) (lf 7231970430594467725324) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 134153036005436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377215173) (lf 1004406082002976804) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 9002812830075578630164) (lf 66527500509225) (lf 66527500509225)) (lf 3244331)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 136351522422836) (lf 3020251149) (lf 3020251149)) (node (lf 40136939708425) (lf 1071972720931880998) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 747687708834709540) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 7583834153) (lf 8265042157312772997160) (lf 7583834153) (lf 7583834153)) (node (lf 1744981) (lf 15973638254) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 7010528450110397169700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759832100902) (lf 950349690455752712) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 614427) (lf 9002677717688710758412) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 104465013653546) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 139647641436176) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 1071979316391034894) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990819) (lf 90169483231246) (lf 1990819) (lf 1990819)) (lf 1148555359906676926))) (node (node (node (lf 9463472261) (lf 3490121) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 138551887888456) (lf 59926403915789) (lf 59926403915789)) (node (lf 647243) (lf 1098994319501459506) (lf 647243) (lf 647243)) (node (lf 16846282987) (lf 1044926383753330726) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538661834773) (lf 9150512896649229615148) (lf 33538661834773) (lf 33538661834773)) (node (lf 9002984002601856041108) (lf 738678308946083848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 9002839860469435924516) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871553228934) (lf 17046683715) (lf 86871553228934) (lf 86871553228934)) (node (lf 8120705081) (lf 1098994316682887176) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956932425629850) (lf 7010501415318493364236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521802424) (lf 104465550524466) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8412526037914533249156) (lf 9371720687753653223440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 1071972719723921428) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 130851414065166) (lf 15638241477) (lf 15638241477)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 139653010145376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 1062965523153518652) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091621) (lf 1098976176351641650) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740197) (lf 7822347334334842257472) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023647) (lf 8781388844198808289288) (lf 2023647) (lf 2023647)) (node (lf 136905641320629) (lf 134151425392676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1288081172555055118) (lf 900827140743299136) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12685041819) (lf 950362884863918092) (lf 12685041819) (lf 12685041819)) (node (lf 1843423) (lf 8560054939110678544396) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 129754720993336) (lf 2056435) (lf 2056435))) (node (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624272032) (lf 129757338665068) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257863) (lf 8560027921910960783380) (lf 15638257863) (lf 15638257863)) (lf 3408159))) (node (node (node (lf 4899086345) (lf 3539297) (lf 4899086345) (lf 4899086345)) (node (lf 368681) (lf 9371720695450234617886) (lf 368681) (lf 368681)) (node (lf 16175079625) (lf 1071972722945146948) (lf 16175079625) (lf 16175079625)) (node (lf 8523735143) (lf 1099005863165591656) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 13087703092) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460757) (lf 9298167932724164952142) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272277) (lf 127552476479496) (lf 15101272277) (lf 15101272277)) (node (lf 9150688575524852891828) (lf 129753513033766) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 123708011454623) (lf 1117024662070427760) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 950349690858405902) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 103363488743436) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 8781713133058793504830) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 128104447385737) (lf 98967589650476) (lf 128104447385737) (lf 128104447385737)) (node (lf 954873085387358340) (lf 1044957720103157796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487591464) (lf 8707691946493453205524) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3162419))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 8560118005452542083208) (lf 123156845821996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302198343) (lf 14161313828) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915977) (lf 8707709960891962720276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 335889) (lf 9298059819944828796958) (lf 335889) (lf 335889)) (node (lf 123159128375440) (lf 1071984268823871592) (lf 123159128375440) (lf 123159128375440)) (node (lf 132507192058063) (lf 15973220462) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 13423370312) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 9298239993616737894484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885001) (lf 6051171644292049518604) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 8707664936990316838954) (lf 991351) (lf 991351))) (node (node (lf 1008911880453079184) (lf 92368640737296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1423172670715232300) (lf 1004400582968360974) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1925349) (lf 127552744914956) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 9003056050843736145988) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 116561118134336) (lf 33538124898317) (lf 33538124898317)) (node (lf 12101532535098123534344) (lf 1062972119015325738) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150634525732254580904) (lf 882795697656070180) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 11289920812058490978322) (lf 9298113868637915480104) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 121510599237829) (lf 6272523563778688778248) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107241) (lf 93469494558756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645083369476) (lf 16107724912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120639541) (lf 950357387037261832) (lf 8120639541) (lf 8120639541)) (node (lf 1810635) (lf 846764700271607820) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 129753781469226) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88255274414894044026257412) (lf 8855148803294062952464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532543) (lf 122606285127700) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 8560136005003482988558) (lf 7852597349) (lf 7852597349)) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 136353267253326) (lf 103915460059277) (lf 103915460059277)) (node (lf 7315431437) (lf 950367285863284792) (lf 7315431437) (lf 7315431437)) (node (lf 1941613) (lf 801734202898137130) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 3408255) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538930286629) (lf 7822284277342989189172) (lf 33538930286629) (lf 33538930286629)) (node (lf 974919) (lf 846764700003172360) (lf 974919) (lf 974919)) (node (lf 68727329415221) (lf 9002857874867945439268) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1261056277933621256) (lf 810740302842593320) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 136902151184553) (lf 1004380791624548364) (lf 136902151184553) (lf 136902151184553)) (node (lf 761941) (lf 9002749775282748817420) (lf 761941) (lf 761941)) (node (lf 8523849851) (lf 130853829984306) (lf 8523849851) (lf 8523849851))) (node (node (lf 92370185240710) (lf 9298023783451228373008) (lf 92370185240710) (lf 92370185240710)) (node (lf 4362592317) (lf 122606553661476) (lf 4362592317) (lf 4362592317)) (node (lf 16443547845) (lf 828750302298963988) (lf 16443547845) (lf 16443547845)) (lf 3522833))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 909355) (lf 139654620758136) (lf 909355) (lf 909355)) (node (lf 16040714383) (lf 14966816828) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167084) (lf 882808891795603516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 927828394321764490) (lf 10940039198) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 99517816152213) (lf 9150539929242110165056) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 7010510420318724866056) (lf 1777753) (lf 1777753)) (node (lf 139104933028021) (lf 97867675353126) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014166282391) (lf 1116998268757762112) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819259547) (lf 1044951121422778380) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457348696) (lf 8707664920497642422284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347516) (lf 8707746011679214305340) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825541129) (lf 94569274638376) (lf 3825541129) (lf 3825541129)) (node (lf 1614019) (lf 1310815) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 10994736873683535806474) (lf 139649520484396) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490512007) (lf 950360687585460262) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 104463537258516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 756683911430455428) (lf 3342697) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 925713) (lf 9150359772062875484200) (lf 925713) (lf 925713)) (node (lf 131956429357200) (lf 15571083368) (lf 131956429357200) (lf 131956429357200)) (node (lf 9372026984762366017742) (lf 6936723459416915230756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812111379) (lf 13826023502) (lf 1812111379) (lf 1812111379)) (node (lf 3825623079) (lf 1004379691844468744) (lf 3825623079) (lf 3825623079)) (node (lf 1007709) (lf 720657313635139596) (lf 1007709) (lf 1007709)) (node (lf 1040503) (lf 101166478721066) (lf 1040503) (lf 1040503))) (node (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 950363984509779982) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 130855037943876) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 138551351017536) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147913) (lf 950360688390766642) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1098968479770247204) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 1089970077883973778) (lf 9298239969427482083368) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134705007206597) (lf 9002641686692668473352) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 8707664933691781955620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 116558232961156) (lf 16644595832) (lf 116558232961156) (lf 116558232961156)) (node (lf 466985) (lf 950367282642059272) (lf 466985) (lf 466985)) (node (lf 1826971) (lf 1098966279404814348) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 6936804531906789441586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517145063557) (lf 8855193839290336739344) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 950360686377500692) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 9002866869972572291086) (lf 7315693637) (lf 7315693637)) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 131955623329876) (lf 130304812884133) (lf 130304812884133)) (node (lf 1495254456089526284) (lf 1071972722139840568) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 68727060930605) (lf 1044928582776586282) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080514063) (lf 3539327) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864357) (lf 9150485879449511854132) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 10738532360) (lf 1777863) (lf 1777863)) (node (lf 66528305913909) (lf 8560172045895129923620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080595979) (lf 810742501865848876) (lf 2080595979) (lf 2080595979)) (node (lf 136351858458792) (lf 950349690724188172) (lf 136351858458792) (lf 136351858458792)) (node (lf 16980386013) (lf 8781397853597086302220) (lf 16980386013) (lf 16980386013)) (node (lf 17114833147) (lf 103366441533496) (lf 17114833147) (lf 17114833147))) (node (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 106115691421881) (lf 122607493185586) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449944167) (lf 1062937482922655764) (lf 7449944167) (lf 7449944167)) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516111) (lf 8264898036627138740254) (lf 516111) (lf 516111)) (node (lf 8781650092016033906830) (lf 1071979319612260414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399366828) (lf 12617777212) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9346855575561) (lf 11543085091) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447573) (lf 9298276011418640646208) (lf 103916265447573) (lf 103916265447573)) (node (lf 729173) (lf 93467615510536) (lf 729173) (lf 729173)) (node (lf 139104664461525) (lf 103365233573926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191075032088930599054) (lf 1135017070347386952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845791403) (lf 1071979316256817164) (lf 16845791403) (lf 16845791403)) (node (lf 15101304993) (lf 8707691942095406694412) (lf 15101304993) (lf 15101304993)) (node (lf 14020088509751603462204) (lf 9003074060844199149628) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 5704851525) (lf 1004396186398179364) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642313) (lf 6789203541226405904404) (lf 66528037642313) (lf 66528037642313)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1044951123167608870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 129752305074196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812294115631238) (lf 3375473) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583834157) (lf 9150449844055423057960) (lf 7583834157) (lf 7583834157)) (node (lf 1728707) (lf 1099008066416705644) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341966) (lf 6567806592340562624548) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 1396149973103820838) (lf 950340894362599432) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1007699) (lf 6789068428839538032652) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 8781496949281563050026) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 131951059927056) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 1062965520066510862) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 10738581518) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 130857722298476) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 123158724870216) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 1044951123972915250) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 828753601639153702) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020005381) (lf 3219847) (lf 3020005381) (lf 3020005381)) (node (lf 31339638579221) (lf 8855337969871575646252) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406084) (lf 8781289765007005958152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 7010591500505180471332) (lf 16846332147) (lf 16846332147))) (node (node (lf 116560313360516) (lf 16913031292) (lf 116560313360516) (lf 116560313360516)) (node (lf 66524816023605) (lf 1062972116733624328) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 6567779557548658819084) (lf 2056395) (lf 2056395)) (node (lf 136905641107641) (lf 9002857882564526833714) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6641602578041397330052) (lf 7600833256674315042832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 1044951121959649300) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 8781695092272004923406) (lf 6778560549) (lf 6778560549)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 131956428636256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 950363987596787772) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 828760198708920370) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301854223) (lf 878300893047848976) (lf 5301854223) (lf 5301854223)) (node (lf 64325524299797) (lf 9298239976024551850036) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 7231862342004387381256) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 9003074047650059616292) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 12819341483) (lf 1004396184787566604) (lf 12819341483) (lf 12819341483)) (node (lf 778319) (lf 6936741460621285212172) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 8781695115361749106744) (lf 17114816755) (lf 17114816755))) (node (node (lf 3825541159) (lf 109961766567966) (lf 3825541159) (lf 3825541159)) (node (lf 869299194305118368) (lf 122608164274236) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927719) (lf 6567779561946705330196) (lf 7449927719) (lf 7449927719)) (lf 3490073))) (node (node (node (lf 1140924421) (lf 3473761) (lf 1140924421) (lf 1140924421)) (node (lf 7449436199) (lf 7600833264370896437278) (lf 7449436199) (lf 7449436199)) (node (lf 16175079631) (lf 1044951125180874820) (lf 16175079631) (lf 16175079631)) (node (lf 8523751535) (lf 13154648132) (lf 8523751535) (lf 8523751535))) (node (node (lf 1224988445433233416) (lf 12080021539) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025301) (lf 8265096221399022469198) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901705) (lf 103363220307976) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513108) (lf 8560172046994641551398) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004373065121946) (lf 14966423564) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 876645) (lf 8560136003903971360780) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 8560172060188781084734) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128104447402121) (lf 136350717116456) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 950363985986175012) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820840) (lf 97866467393556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260715)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (node (lf 57729259986953) (lf 1071979318001647654) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 765702107344224292) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 7583637521) (lf 9371846801737359360040) (lf 7583637521) (lf 7583637521)) (node (lf 64327135043605) (lf 15973736558) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 7231889378995314442276) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1004392885984198664) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 81373255860236) (lf 1007643) (lf 1007643)) (node (lf 66528440295481) (lf 107763548586026) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88253503491431971867082756) (lf 6198817656675055681552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472877) (lf 1098994317085540366) (lf 139101174472877) (lf 139101174472877)) (node (lf 1597603) (lf 91268994875406) (lf 1597603) (lf 1597603)) (lf 1148553160883421374))) (node (node (node (lf 10000343173) (lf 3539273) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 139651399532616) (lf 59927477723149) (lf 59927477723149)) (node (lf 876619) (lf 14161428530) (lf 876619) (lf 876619)) (node (lf 16040943819) (lf 1062940782262845478) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524299827) (lf 8265096202707324796972) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 747685508200841224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 101166076067876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825377289) (lf 17047249022) (lf 3825377289) (lf 3825377289)) (node (lf 8120639529) (lf 9127485448) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 8781695112063214223410) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8412526040113556504708) (lf 9150395787665754980368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117023) (lf 1098994317488193556) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 738678309751390228) (lf 15638241445) (lf 15638241445)) (lf 3195149))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 136355548954736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339913230) (lf 1062972120223285308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057823917) (lf 11946688562) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955787) (lf 1080971122617221136) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740181) (lf 8855365002464456196160) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023623) (lf 90169080578056) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 9002776811174164250662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1288081174635470874) (lf 954870336271843392) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 16845873331) (lf 1004406080392364044) (lf 16845873331) (lf 16845873331)) (node (lf 1827023) (lf 8707628891700623392780) (lf 1827023) (lf 1827023)) (node (lf 2056427) (lf 130854232637496) (lf 2056427) (lf 2056427))) (node (node (lf 3825541157) (lf 131951999451166) (lf 3825541157) (lf 3825541157)) (node (lf 106115490054304) (lf 130856044986478) (lf 106115490054304) (lf 106115490054304)) (node (lf 15638257831) (lf 8707601874500905631764) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 4899282953) (lf 3162467) (lf 4899282953) (lf 4899282953)) (node (lf 532525) (lf 7379562407478526738462) (lf 532525) (lf 532525)) (node (lf 15101141137) (lf 1098994320709419076) (lf 15101141137) (lf 15101141137)) (node (lf 8523735119) (lf 15570567272) (lf 8523735119) (lf 8523735119))) (node (node (lf 88520417992841) (lf 12885426211) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 9371954909019137376334) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 129751499767816) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 9003083055948826001446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123708011454609) (lf 1144046259834699888) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221977645) (lf 950350790370050062) (lf 35738221977645) (lf 35738221977645)) (node (lf 876611) (lf 8707718963693170966540) (lf 876611) (lf 876611)) (node (lf 1139548161054703836) (lf 9003074061943710777406) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 128105521160329) (lf 105564659515436) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026930679425286276) (lf 1062965521542905892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 9002839851673342902292) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227955))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279962468488) (lf 131952938975276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217785703672605851654) (lf 14966620196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 9002857866071852417044) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (node (lf 925737) (lf 8855364983772758523934) (lf 925737) (lf 925737)) (node (lf 131955221397648) (lf 1071984269629177960) (lf 131955221397648) (lf 131955221397648)) (node (lf 140203907735759) (lf 16375873652) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715085) (lf 13825064995) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 9372026976508780085344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454554312) (lf 6124958620587021942796) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8523800691) (lf 97867943788586) (lf 8523800691) (lf 8523800691))) (node (node (lf 1008911880453079184) (lf 94567664025616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11658900736126696718380) (lf 950360685974847502) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1990885) (lf 9003074034455920082956) (lf 1990885) (lf 1990885)) (node (lf 1139544861982818492) (lf 127556503011396) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 123158187999296) (lf 59927477723179) (lf 59927477723179)) (node (lf 12101532535098123517960) (lf 1071979318270083114) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150666052579047833768) (lf 1044925284241702948) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 9371900844932887904296) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 6567671468958578475016) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194349) (lf 6789203550022498926628) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 950360685572194312) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 882793497290637324) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 9003083058147849257002) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99517413531813) (lf 9150296708473952649232) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 950349691261059092) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 103363622961166) (lf 7047258181) (lf 7047258181)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884139) (lf 138552290541646) (lf 130304812884139) (lf 130304812884139)) (node (lf 1495254456089526340) (lf 1044951124375568440) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 8389501035) (lf 828755800662409258) (lf 8389501035) (lf 8389501035))) (node (node (lf 94567664820356) (lf 3441023) (lf 94567664820356) (lf 94567664820356)) (node (lf 33538930286613) (lf 8265006135112823734324) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856315781190) (lf 1044923083607834632) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 68727597867093) (lf 103365099356196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153937533927432) (lf 900827139132686376) (lf 153937533927432) (lf 153937533927432)) (node (lf 105565532881064) (lf 950340894631034892) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369941) (lf 90169349013516) (lf 8389369941) (lf 8389369941)) (node (lf 8389615731) (lf 134152364916786) (lf 8389615731) (lf 8389615731))) (node (node (lf 126455112851618) (lf 9150539902853831098384) (lf 126455112851618) (lf 126455112851618)) (node (lf 4362592313) (lf 122606687879206) (lf 4362592313) (lf 4362592313)) (node (lf 16443547813) (lf 846764700808478740) (lf 16443547813) (lf 16443547813)) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 516135) (lf 139654889193596) (lf 516135) (lf 516135)) (node (lf 113813078204559) (lf 950367286265937982) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152620) (lf 1044938478381236284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394321764486) (lf 13087522846) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702322573477) (lf 9298113881832055013440) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 8560036922513145774088) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205973) (lf 8560118003799113007142) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105014166282383) (lf 1135014321366990912) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819194011) (lf 1062965519932293132) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457348696) (lf 9002812825677532119052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 107764756545596) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7046897705) (lf 98967321215016) (lf 7046897705) (lf 7046897705)) (node (lf 1630403) (lf 1826976) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 6936741465019331723284) (lf 15503777959) (lf 15503777959)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 15503843527) (lf 950362886608748582) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 107762072190996) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900799099506311300) (lf 3178861) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020234769) (lf 7084360464600666636328) (lf 3020234769) (lf 3020234769)) (node (lf 696403) (lf 1071986467847127148) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 8560036937906308562980) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422724115) (lf 14227767331) (lf 3422724115) (lf 3422724115)) (node (lf 4228325415) (lf 639585919447449608) (lf 4228325415) (lf 4228325415)) (node (lf 761883) (lf 6051198665889813790732) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 7231970447087142141994) (lf 16712130803) (lf 16712130803))) (node (node (lf 352291) (lf 113259361976336) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 1004407180038225934) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 81373390077966) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 129757942218856) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 7315234853) (lf 139650862661696) (lf 7315234853) (lf 7315234853)) (node (lf 14564270277) (lf 950362887414054962) (lf 14564270277) (lf 14564270277)) (node (lf 7315742763) (lf 11007164452) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 76974940848136) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 9002812838871671652388) (lf 1990771) (lf 1990771))) (node (node (lf 116560313360530) (lf 16912449571) (lf 116560313360530) (lf 116560313360530)) (node (lf 8120639529) (lf 1044951121154342920) (lf 8120639529) (lf 8120639529)) (node (lf 1728715) (lf 10738565132) (lf 1728715) (lf 1728715)) (node (lf 136905775554745) (lf 8707691962986127622194) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229469349) (lf 9150341744470226436112) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956063) (lf 950362885400789012) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 104463134605326) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3490127) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 136353669906516) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285399777292) (lf 1098994319904112696) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194605) (lf 1062942981286101034) (lf 7584194605) (lf 7584194605))) (node (node (lf 43432789811215) (lf 10939924496) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 8855392017465150701620) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641)) (node (lf 68727329300533) (lf 8781532974780047196196) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671579283) (lf 1116987273641484332) (lf 10671579283) (lf 10671579283)) (node (lf 136352328261800) (lf 1004392886252634124) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353237) (lf 91268860657676) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 8781505964177399201848) (lf 16980599027) (lf 16980599027))) (node (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 106115691421857) (lf 116010826072120) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274567) (lf 1098966279941685268) (lf 7047274567) (lf 7047274567)) (lf 3408153))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 909375) (lf 9297915704756752678942) (lf 909375) (lf 909375)) (node (lf 15101190345) (lf 12751364158) (lf 15101190345) (lf 15101190345)) (node (lf 1957999) (lf 1044939577892864062) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 11544059948) (lf 1140973581) (lf 1140973581)) (node (lf 134702859493557) (lf 9298086864632337252424) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 8560090965708674318344) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 8781505954281794551846) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140627843104918) (lf 1144024269602144328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295240175770) (lf 1098994316951322636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272225) (lf 9002839847275296391180) (lf 15101272225) (lf 15101272225)) (node (lf 139105067245805) (lf 129754989428796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (node (lf 6778593349) (lf 950360687451242532) (lf 6778593349) (lf 6778593349)) (node (lf 66528037642281) (lf 6936777493816350752788) (lf 66528037642281) (lf 66528037642281)) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 123157382692916) (lf 3020251173) (lf 3020251173)) (node (lf 1646665) (lf 1044957720237375526) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 130851816718356) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 900812294115631236) (lf 3441009) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583670289) (lf 9298023796645367906344) (lf 7583670289) (lf 7583670289)) (node (lf 1990867) (lf 15839420524) (lf 1990867) (lf 1990867)) (node (lf 1144045712696983758) (lf 6789167521225479897124) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759832100914) (lf 116009215262728) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 679963) (lf 6936642381429482881036) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 9002857878166480322602) (lf 17114783975) (lf 17114783975))) (node (node (lf 1400995) (lf 136349106503696) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 1062972117136277518) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 6272631653468280750094) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 134156257230956) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 131954818023496) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012041) (lf 1062965522482430002) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 846768000148668454) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864371) (lf 9150485875051465343020) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117540287063797563540) (lf 78074452492296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 8560118002699601379364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 17046683683) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 1071972718918615048) (lf 8120639541) (lf 8120639541)) (node (lf 1663131) (lf 6789140486433576091660) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 103366038880306) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412526040113757855906) (lf 8855211853688846254096) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 1062965520469164052) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 127552879132686) (lf 15906709733) (lf 15906709733)) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 136354475212896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339946054) (lf 950367286131720252) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057873069) (lf 846774597218435122) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 9372026952319524274228) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 8560027915313891016712) (lf 1728663) (lf 1728663)) (node (lf 139104933028083) (lf 129753378816036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 1116999922052169780) (lf 1269899) (lf 1269899)) (node (lf 12819341467) (lf 950357387305697292) (lf 12819341467) (lf 12819341467)) (node (lf 1040479) (lf 7010528436916257636364) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 127555697705016) (lf 17114816747) (lf 17114816747))) (node (node (lf 2751782921) (lf 113260301500446) (lf 2751782921) (lf 2751782921)) (node (lf 106115624304824) (lf 116011631378500) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 6789140490831622602772) (lf 16040927463) (lf 16040927463)) (lf 3522841))) (node (node (node (lf 4899020805) (lf 3490145) (lf 4899020805) (lf 4899020805)) (node (lf 7449436175) (lf 8855211861385427648542) (lf 7449436175) (lf 7449436175)) (node (lf 15101190289) (lf 1062965523690389572) (lf 15101190289) (lf 15101190289)) (node (lf 7584211023) (lf 1062977066146562152) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 9298113889528636407886) (lf 103915996881045) (lf 103915996881045)) (node (lf 729161) (lf 104462731952136) (lf 729161) (lf 729161)) (node (lf 9298276040563618513076) (lf 127554489745446) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 106113677910161) (lf 1080987068958376032) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126003272882405530) (lf 950340894765252622) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 942181) (lf 8707709956493916209164) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 8781532989073698357310) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377182341) (lf 950367284521107492) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807456308923179341512744) (lf 6936804515414115024916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 139650057355316) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 1098994318696153126) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 801730904363253796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 7583834129) (lf 9371873823335123632168) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632900) (lf 16376291444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 8560054952304818077732) (lf 7584211049) (lf 7584211049))) (node (node (lf 5704425491) (lf 16107044899) (lf 5704425491) (lf 5704425491)) (node (lf 4362543157) (lf 950350789967396872) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 738678309214519308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 8781695107665167712298) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044227608610) (lf 6346391609265000529936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905971885) (lf 14161133582) (lf 139100905971885) (lf 139100905971885)) (node (lf 8929278100447367282850) (lf 6936741461720796839950) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9408965512754617893054))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 116562057658446) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 14966734898) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1071947981517602854) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174300680324) (lf 3506557) (lf 79174300680324) (lf 79174300680324)) (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 765699906710355976) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 7231970443788607258660) (lf 2007157) (lf 2007157))) (node (node (lf 153935386148872) (lf 900827138461597726) (lf 153935386148872) (lf 153935386148872)) (node (lf 106115288703145) (lf 14161084424) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 8560027917512914272268) (lf 6510321749) (lf 6510321749)) (node (lf 1121531562716496056) (lf 127555295051826) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 9932791828) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 747685509006147604) (lf 16443613413) (lf 16443613413)) (lf 3244301))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 352295) (lf 138554572243056) (lf 352295) (lf 352295)) (node (lf 13893197967) (lf 1071972722408276028) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091565) (lf 1044936279357980728) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 711647915559436422) (lf 1116999919636250640) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025331) (lf 9298086860234290741312) (lf 134702591025331) (lf 134702591025331)) (node (lf 1630359) (lf 6272640657369000624136) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 93469628776486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1288081174635470862) (lf 1008913531800387648) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12684976283) (lf 950363984375562252) (lf 12684976283) (lf 12684976283)) (node (lf 2089183) (lf 9002776796880513089548) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 134152767569976) (lf 2072701) (lf 2072701))) (node (node (lf 2751766537) (lf 136350046027806) (lf 2751766537) (lf 2751766537)) (node (lf 565315) (lf 134154579869812) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 9002749779680795328532) (lf 16577847527) (lf 16577847527)) (lf 3473695))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 368657) (lf 7600923336363444011038) (lf 368657) (lf 368657)) (node (lf 16174882961) (lf 14161576004) (lf 16174882961) (lf 16174882961)) (node (lf 140203907735787) (lf 1071986464424575084) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731956873) (lf 12886237248) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 9150593983432754987092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885013) (lf 130851011411976) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040562678857908) (lf 130853024677926) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105563922088080) (lf 1135043458626453624) (lf 105563922088080) (lf 105563922088080)) (node (lf 68723839311925) (lf 1004393985898496014) (lf 68723839311925) (lf 68723839311925)) (node (lf 942147) (lf 104463000387596) (lf 942147) (lf 942147)) (node (lf 1139548161054703804) (lf 129755123646526) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 828755251310133384) (lf 109962706092076) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670170696942895236) (lf 1062972118612672548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 101165002326036) (lf 136905372803303) (lf 136905372803303)) (lf 3277107))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 1044936279962452104) (lf 136350985551916) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13893181639) (lf 1004396186532397094) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 103364025614356) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261111941) (lf 3228009) (lf 110512261111941) (lf 110512261111941)) (node (lf 532497) (lf 9298113863140357341214) (lf 532497) (lf 532497)) (node (lf 131956429406352) (lf 1099005866588143720) (lf 131956429406352) (lf 131956429406352)) (node (lf 140203773485263) (lf 6272640672762163413028) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805715081) (lf 13825761358) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424645268) (lf 9298276037806919712880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 8781289767206029213708) (lf 761939) (lf 761939)) (node (lf 974963) (lf 8560118005998136262698) (lf 974963) (lf 974963))) (node (node (lf 123158188531856) (lf 98965710602256) (lf 123158188531856) (lf 123158188531856)) (node (lf 1423205656265465900) (lf 1004403881503293454) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 8781713136357328388164) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 131954281152576) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512069) (lf 14161362986) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 1062939682751217700) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 9298167911833444024360) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 7231754255613330292744) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194345) (lf 6936777502612443775012) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136283269) (lf 16644333688) (lf 117110136283269) (lf 117110136283269)) (node (lf 532537) (lf 950362884595482632) (lf 532537) (lf 532537)) (node (lf 1810587) (lf 1044923083876270092) (lf 1810587) (lf 1810587)) (node (lf 13872496543862660726840) (lf 130853293113386) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 95119098552453) (lf 9371657637358869921808) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 950350790772703252) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 8707718964792682594318) (lf 7047258149) (lf 7047258149)) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 139651802185806) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495245658788495372) (lf 1062965522885083192) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584194661) (lf 846770199171924010) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 9150449850652492824628) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777875) (lf 1062937482117349384) (lf 1777875) (lf 1777875)) (node (lf 68727597867061) (lf 8560145024297365651492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 1269787) (lf 1269787)) (node (lf 1116998273120764072) (lf 116009215295500) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1024093) (lf 6936723446222775697420) (lf 1024093) (lf 1024093)) (node (lf 8389615723) (lf 8707709980683172020280) (lf 8389615723) (lf 8389615723))) (node (node (lf 1035920284480454790) (lf 9298239956233342550032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575929) (lf 122606956314666) (lf 4362575929) (lf 4362575929)) (node (lf 15369543845) (lf 882793497827508244) (lf 15369543845) (lf 15369543845)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 319503) (lf 7600815249972386922526) (lf 319503) (lf 319503)) (node (lf 131405532717199) (lf 1062965523287736382) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399415980) (lf 1062952876890751036) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 927828394254614662) (lf 11275624488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 9298167925027583557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 91268592222216) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205941) (lf 101166210285606) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 105014032031895) (lf 1144021520621748288) (lf 105014032031895) (lf 105014032031895)) (node (lf 16845889707) (lf 1062972117002059788) (lf 16845889707) (lf 16845889707)) (node (lf 1585320401457348696) (lf 97865930522636) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 8781695117560772362300) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7046766601) (lf 105564391079976) (lf 7046766601) (lf 7046766601)) (node (lf 1663171) (lf 950350791846445092) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8707628896098669903892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 109963242962996) (lf 15772000427) (lf 15772000427)) (node (lf 13893165191) (lf 950363986120392742) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 127553281785876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454313395251101828) (lf 3260781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583670313) (lf 7379562412976084877352) (lf 7583670313) (lf 7583670313)) (node (lf 679955) (lf 1071986468652433516) (lf 679955) (lf 679955)) (node (lf 1080995317913796814) (lf 9002758795676143108132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 4228276263) (lf 950337595827666952) (lf 4228276263) (lf 4228276263)) (node (lf 778315) (lf 6272559594774731063308) (lf 778315) (lf 778315)) (node (lf 17114800375) (lf 8560136020396645777450) (lf 17114800375) (lf 17114800375))) (node (node (lf 417827) (lf 116557896908816) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 950367283044712462) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 747685508603494414) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 130857453863016) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 4094009357) (lf 113263120072776) (lf 4094009357) (lf 4094009357)) (node (lf 15638012101) (lf 950363986925699122) (lf 15638012101) (lf 15638012101)) (node (lf 7449960491) (lf 765703206855852070) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 9150395803058917769260) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 720654014831771656) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 97867541135396) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 991289) (lf 1044957718224109576) (lf 991289) (lf 991289)) (node (lf 2056403) (lf 6125057699778824273932) (lf 2056403) (lf 2056403)) (node (lf 136905641238745) (lf 9002839868166017318962) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413499013) (lf 9297915697060171284496) (lf 99517413499013) (lf 99517413499013)) (node (lf 516127) (lf 950363984912433172) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 8781532962685419290638) (lf 7852564549) (lf 7852564549)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 138552693194836) (lf 130304812884109) (lf 130304812884109)) (node (lf 1495254456089477132) (lf 14161477688) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8389500973) (lf 1098971778305130538) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 33538661720085) (lf 9371900851529957670964) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 6272631650169745866760) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 107763145932836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579275) (lf 1144008874291871788) (lf 10671579275) (lf 10671579275)) (node (lf 1116998273120764072) (lf 950350790235832332) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 138553499295956) (lf 6567806579146423091212) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599019) (lf 104465953177656) (lf 16980599019) (lf 16980599019))) (node (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389089) (lf 103364831109180) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274535) (lf 10738630676) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 1140924423) (lf 3408225) (lf 1140924423) (lf 1140924423)) (node (lf 909327) (lf 9371702681051725103134) (lf 909327) (lf 909327)) (node (lf 16174932169) (lf 14161526846) (lf 16174932169) (lf 16174932169)) (node (lf 69826572574827) (lf 12751994942) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140973577) (lf 11543273516) (lf 1140973577) (lf 1140973577)) (node (lf 101716973625493) (lf 8265096218100487585864) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 8560117987306438590472) (lf 8120967257) (lf 8120967257)) (node (lf 139104664330421) (lf 9002866883166711824422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140627843104910) (lf 1117009268907638868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004373065187498) (lf 9395920908) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1013431976714764448) (lf 101164465455116) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245757) (lf 130854501072956) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 950362886474530852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 8707664924895688933396) (lf 62129453998121) (lf 62129453998121)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 4094009387) (lf 131953475846196) (lf 4094009387) (lf 4094009387)) (node (lf 57729259987013) (lf 1062965521677123622) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 134150351650836) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 4362412049) (lf 7600959370658021179432) (lf 4362412049) (lf 4362412049)) (node (lf 1728659) (lf 1099009165123027054) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 6936741473815424745508) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759429398566) (lf 122606285029384) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1007691) (lf 8707529812508821061644) (lf 1007691) (lf 1007691)) (node (lf 1144050661371822310) (lf 103365502009386) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1466531) (lf 138548129792016) (lf 1466531) (lf 1466531)) (node (lf 106115557138605) (lf 1071972719321268238) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990851) (lf 8781388847497343172622) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 134156391448686) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 136352864600136) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 1062972119552196658) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 882796797167697958) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661834789) (lf 8855364991469339918380) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406036) (lf 81372987424776) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 8707691955289546227748) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 17046986878) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 1071979315988381704) (lf 4362543145) (lf 4362543145)) (node (lf 2056347) (lf 6936714439023520940044) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933496) (lf 8707718984583891894322) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412490009117514285188) (lf 9150359758868735950864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 1062972117538930708) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 129751902421006) (lf 16443580645) (lf 16443580645)) (lf 3293449))) (node (node (node (lf 4764852231) (lf 3473749) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 138553498501216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322848423038629232654) (lf 1044951124644003900) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127639725) (lf 1044932980823097394) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365063) (lf 900827137522073616) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447603) (lf 8855337980866691924032) (lf 103916265447603) (lf 103916265447603)) (node (lf 1827015) (lf 8707601867903835865096) (lf 1827015) (lf 1827015)) (node (lf 136905641320661) (lf 130852890460196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302559) (lf 1135014320561684532) (lf 1302559) (lf 1302559)) (node (lf 12685041835) (lf 950360685840629772) (lf 12685041835) (lf 12685041835)) (node (lf 778271) (lf 7231889365801174908940) (lf 778271) (lf 778271)) (node (lf 2089211) (lf 9003074058645175894072) (lf 2089211) (lf 2089211))) (node (node (lf 7046766631) (lf 116558836432926) (lf 7046766631) (lf 7046766631)) (node (lf 106115624304800) (lf 129756533358700) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577798375) (lf 6936714443421567451156) (lf 16577798375) (lf 16577798375)) (lf 3359007))) (node (node (node (lf 2751602697) (lf 3514795) (lf 2751602697) (lf 2751602697)) (node (lf 7449403407) (lf 9150359766565317345310) (lf 7449403407) (lf 7449403407)) (node (lf 16174932113) (lf 1062972120760156228) (lf 16174932113) (lf 16174932113)) (node (lf 8523735147) (lf 1071984265401319528) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520417992845) (lf 12080144436) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702859460773) (lf 8855446074954330406990) (lf 134702859460773) (lf 134702859460773)) (node (lf 991321) (lf 107761266884616) (lf 991321) (lf 991321)) (node (lf 9298276040563618382004) (lf 9003074048749571244070) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 123705863954577) (lf 1144037463741677664) (lf 123705863954577) (lf 123705863954577)) (node (lf 1126004372394033306) (lf 116009215311886) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 876647) (lf 9002857861673805905932) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 127556100358206) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276696404162) (lf 1044951123033391140) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751456828358694338600) (lf 8560117993903508357140) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260721)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532535098123534404) (lf 14161330214) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150666052579048063144) (lf 828752502127525924) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835160998084624) (lf 8855392010868080934952) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 102762089264516544363790356) (lf 720652915320127496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194665) (lf 8707628904894762926116) (lf 7584194665) (lf 7584194665))) (node (node (lf 5704425477) (lf 16107462768) (lf 5704425477) (lf 5704425477)) (node (lf 3825639465) (lf 1004393985495842824) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 747685508469276684) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 127554758180906) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274378863047984037892) (lf 6641539514444890226704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671898681516) (lf 14966439950) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 93468018163726) (lf 1876069) (lf 1876069)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 123159127523406) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 950362887816708152) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 1098969579281874982) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 9372026947921477763116) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 801728703729385480) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 8560136017098110894116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153937533632520) (lf 1135014319085289502) (lf 153937533632520) (lf 153937533632520)) (node (lf 136902151184565) (lf 14966390792) (lf 136902151184565) (lf 136902151184565)) (node (lf 794717) (lf 8707601870102859120652) (lf 794717) (lf 794717)) (node (lf 1121530463204868280) (lf 9003074055346641010738) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 335911) (lf 9371756716550672252944) (lf 335911) (lf 335911)) (node (lf 139650863194270) (lf 14161182740) (lf 139650863194270) (lf 139650863194270)) (node (lf 15906676933) (lf 765699907515662356) (lf 15906676933) (lf 15906676933)) (lf 3260685))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 516139) (lf 139654083887216) (lf 516139) (lf 516139)) (node (lf 16040714439) (lf 1098994320172548156) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 1062950677867495480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600770206283894702214) (lf 1135014318145765392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995749) (lf 8265096213702441074752) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023575) (lf 6567788562548890320904) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 8560090982201348735014) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16845873323) (lf 1004407179904008204) (lf 16845873323) (lf 16845873323)) (node (lf 1826975) (lf 93467883945996) (lf 1826975) (lf 1826975)) (node (lf 68727329366077) (lf 8560145037491505184828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7046766629) (lf 138549069316126) (lf 7046766629) (lf 7046766629)) (node (lf 581699) (lf 1310803) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 90169885884436) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 92918464454791) (lf 92918464454791)) (node (lf 925741) (lf 7822284265248361283614) (lf 925741) (lf 925741)) (node (lf 16175079569) (lf 1062977069569114216) (lf 16175079569) (lf 16175079569)) (node (lf 132507192090831) (lf 15839002732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805715087) (lf 13087801408) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 9298167936022699835476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272265) (lf 134149546344456) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543))) (node (node (lf 123156108132496) (lf 1144052856904466556) (lf 123156108132496) (lf 123156108132496)) (node (lf 68723839311917) (lf 1004396184921784334) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 8707745985290935238668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 130854635290686) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1044936279962468516) (lf 113261241024556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026937276495052932) (lf 1071972720797663268) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404873) (lf 7010609506107596963860) (lf 132506789404873) (lf 132506789404873)) (lf 3309875))))))
set_option maxRecDepth 524288 in
private def p38739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c39150fd877243ee1c783d6a1f31e2c8438566a1ef0a841978314a1eb0d3473050f38abe0ef47d650f189e643be2f58726a0d315541da9068a1db0b3409f50eb87d61112874c4950a71439e2ed8620a1cb130c21150e3871e430a86bc5550e16435a870c4cf21b1437e329874f0ef543762dd81b4a1b3157c86c50c98e8643240ad456589da159286dc4d909be43661db8fac896f153425b501d89224072849d0930ac51f8641087e0a1af0ec43c550d58a6e1dfa869c2d11d5d20164558804a1a30504867c871219b22ac3e750cb8e221c342ce50c99f6a41d281fd03f02b5431e45c88b70ecd43162a590c38ea21dfa860c4c50f96230442e50bf902e207446088770fae21d40ad850d0acd42f615d88c110060c52836c3a720da41f285dc269063142e62ae83bb02da14dc3cb5095a12a1f5a85bc4630d1d42d63aa87530b3942ce02081292163005c06150af892a1d4c35d50ad8aa215923e4c4910f9142ae2ae8757077a1e72854c491096d429e24884b2a14b21dc43a4fb99f720502851c3270791025609b840b09c1024e0498007012942862a5877ea0971824825473f8baa16d439f509f8aae032c0ae509d8bd20c6c39e509b8db21b9c2ce50998e1e157436a86df0e961e5484bc67d0d02167284ac8c110d9424e43688c10fae056a838c55920e1053e0a780d502d5422e198908aa0b313ac24690589013208440450919f4e423e1e4908d90ea21dc40e508b891a13ac09081410f961f3446088b90fae214c0ad850d094141ee29e907aa113140c30a873ca10f21b4842c8c1117d420e3a18fa710da420646088bf20e941fe3a1907d8aaa1c2c1d3878aa0f7048482f507982a2157c7d68371026a0aaa83bc86d1f4d41d62aa870b07661e2a839c3b502b541c627e85490add41be3c5906d917e2304835c817079141a6339878ca09f156482750679f7a1d92832c8b9116d418e42c8877117a1d92830c853106722e441948559156215282fc48d09ca12842fd8fa6a0bb15543a1903b0f16416e45b88b911854166250814120af214c45c87cca0ab1f5c460886d0acd414e3ab870f20a315741dc8796a09f1404822504d8baa1e527decfbd116d412e387855d0bfa16743aa867d0f29412624886e50c721672823c6d50dbe16723efc8770fbd41162a5856ea0871c8c820c87510ee22b281fc3c90fae230440b503d8aba1c3c3cb503b8e861d9281cc4fd0e71067e01b819ea06f0ce427b8144a06b028433550338bca178c27050318c7a1a32817d0170d6a007c2ce502d8082030a815c8ad0fa721dc3e95029814202ea813c2eb069d40962da861ea04716dc30f50038b6a19927f9c24f1fe53fde2ed9002818b1dd42de86688183030400480c48fcf3fdc3f34fd38bc218f47e981c8a043037403084e0a03f1fa41c288119122204280ec549096d406e05282109fe701040618ff3073d40667cf80c2a02f065c16e86b5055520a64358828a02b1dd41cf50138226404602081289fdf1a647f7500f87ba126c1f7500d831216c4168819ca017026407680b4a0131a5c330500789f6138239fc6a30c4118ee024863a8e6f1cdc266873e910f228c443500582aa054c010500380c607223ddc8b30f75400646088a49fff1644346479f8f3e00127fec0630422162c0e44ffb82a60dc27fcc5c10cc53fde451880e9feb172c34e85f29fe71de43b88f9e9fe3064402382f503751fe645887f88fab05143d8c7b10fa9228636981230f5222827f7c62b0b963fb6328888d8afe2234458887a8efb1df4292878487ff0f8c1ff4feb80d2138244fc5d50c411e962ea861e8da31abc41387a5113e0cbc3684fe98322010c12481b29fcf018c0e348818322012c2e381b88f5b15fc3d688809fcb19847f1c6330c6a14e27f0c1910b8a1ad40dd800b05553f7e35a86f49fbb001c00481c70b16084244ec7f9116222727edc63704211ff63d287fc9fb30f8c02585c707f53f5e1f1804b0b8e0ff23e4c4fd09711ea63d487c88fdf22c43f74fd58c6e19927e9c01104211f0643587c09fa3064402585c7036d380645187e69bb316b401981a28cd718f410846678cce160c3354ce991821f5a671c5b90c3927262df877a81cb13143ed88ab10c1038e071801101c9271635a82e50df126ee4dd89c50d9e2722565c9bb00f22b2a55acab51bb20b4c75f4ab585a20b547004a8b951617bc55a4cdd99c633741328ce899c7097412f8ce29f9f08140fe85bb0c393f3635a85b70de53f2e2f086310d2920de45488ab10351ebe45687af0fa6050a313c899106d189631385810c493f262ac849109f2138266ac1d7039a33527e3c5590a0215ba7e2c63d0d1d3f0e3ad87590b393f060a780208c770f8c25885c307fd18e631d86390a7117ee43785f99172214a2b8c5fb0ae217e27dfc14f01593ef645c886e888f10e4223484d8f5e21327ddc7570f311a4e3a887828d231a4c2c586909f731f5c46087ca9f6f1e2c7dac7df10ee23221b7c63f0a710db61b7853706d93ece09a814d02e53ec62db861c9f5f195c32f859c9f5b05440b64fab89ee0cbc3914fa9874a056a7d3c55109ca14f42b34fa5864e0c845634fa38a7e3e862a8856389e2158a7cfc09f014614e27cec5950b06011c0dd4f9b82260aaa669c189033d329e669802f0052329a669cd3b004a334a7ccc0410179) (ReplayFast.packedGroup 6 0xfea8edc69908a9476627d90a8a39b473438f51d78c921a828eac79f0f89474e3628faaa39347240a251d18096171c0dd51c9a19a47228e7d0410ad14736261841ea39717ac39451c990e215a28e3cce9238b21b42b451c38e961e528c7d18f0f29470621c8454a37f136c39d51bd89fa1cdc85390a90c2246d28ddd0a72152049c1fd51b98c361cda8dbc4db0e7946d602483faa3671b8439b51b18ce60ec43c751a7a0ae127a42dc85b0f6204fa8c5c67108a941a63a19068a28f16e41fb5121835a06ac1ff50bf8f421ef2845c5490add417e1958562a09300fc817c5bf07f53ff601d803f09693f7602f84e09fa71af408d84b89bb3192466ac44508aa2306422883c91731b5c82448b38aa6469a259c491096522c62a091209157154485f46d1856a1b423d7c4f50f5d22a63859146914714f482f48998aae422a448c197205d222e169918a8acb15442b2419f8b66067a04ac55f012921fe0ca8ffc90fb093c061487b832a3f4a43bc1d519a921ae0ca8fdc90d306246ec45698aa215a2151c18f0545082e0c6820a87df0f741f7419d831206720d1c1890345115e2a9845689431234250449d891a12723c5c5550f15057e2ab815e82b3155c0ac415d8aae05723c6c5550f191e262aa87888f2315543c8445b8aa6116a22ac55308a911662a98458834306240d0419b8312066a417c877105d20e643b88388f43228c3d047b591461ed2431c8b310c520964598824901b22cc40647e591661f92420c8991081217e455885e90c322ac454483f9172218240ac8b9107d1476460851c8f5720543d54867902a222a415c8151055101643584048f6f21ac3db47c791221f1a2bfc8b10afd1e7e458879e8aff21ec2bf486590fe15fa431c87d0afd1476433851c90c321a428e44c590c6131242fc861098920be43284c4905b217c2624405905a10123d5c82f080900163d580048f471e8c00247a18f4200128d7c2dd0d6a0454155478f8aaa1e3a7d5c7031f553ea62ab8fa8a09b157482650458aba41127fbc1931fed406e0ca901a9fcf064c7f35035832a40d24e2c5c513893f861728fe0a35b17847e24fbb8aba3eea0ddc191037506e60c881b887ef0f8c1fb43fd87c60ff235dc4950d75046624b8118836b06440da41b7832206da0d9c191036507260c981c88adf15642b741c78326071a0e2c1930389070e0c981c28977124425d44b5892212d225cc491097111061f3844087f30f8c1fc43fb87c60fea209c3e5082508460ca821088d7156c235479d8aba1e723cac55d0f291e662ae87988557065c1554f9b832e3e6a0b8c55f02e105ae2af816a9f5b157c7d6416d8abe05b20b7c55f02dd1e5e2ae87968f3715743cd51ab8e9640f2857c713215d3ece2af8fb282e7157c0b951a9881213828d3c1590a32115a8d2c6672347192473f51a18c92467e21c8444a33b004c097456389e215440a290cf0ac5466e2788fa70faa21e28ccc503232f185439a5195a22e1c8a8c9c1bf19c146460838092a09b1c54826518f8dd61b6c84b518d8ca644523c2c6590dda1e128c5c2cd05aa3ac20a7c55f029d462645e884390ee210a8c3c821117946162018447084220ce419883e90a7139c2b3c5510ace21bc45c88532231460e39c873d0db2412a8c0d061083d45fe2f6914a81af035406b8020a2fb01ec0a247d78fae229243ac5510ace21d443b88ad22f544862779120a2f71c0c391517989ee0cec03d85f1028a40ac39351778c921d82890d1210ec945d61d890f882b7155c0ad50dd832243728b9c429012545c608d90a8a2df1d3c3a6859c906b22ac41a516b8cb245aa3e7c7cf1156206c1e4516d86f21dfa8b5c6530b3945a639388a5117f23042aa88bf0f15459e2ac90448ff7228c3fd5165a0821c9a8b1c7030e4d4586057844aa2bf2114418449f891a127a259c4b307e219928aec5590ade456e23f817ca2b318c488a4ab38bda17c455951578806108a44ac8a91156225225bc4fd096d454e8a98734a2ab1c3c39c50558aae41547d451538d460d443be514d85fe453418047a7800a21ac3d350938aae424a335c1950cd545462da859ca29f01dc0a250738aae41ca8a6c047036d452e381832d0e4d1f5e46087d72203155c88048598c4e1f42410c87710b11f0e41087c2908b230442251498ea20e4c371877e9fb706547ed5147876244da8a2d0851125450e39a90af209545060a090cd103512de24884b6a27f12fc18c48979132225a89ec7110bfa1cd289dce6f078639aa25bc6e1096d44e6401886ca26f06fc18c513584120dd281fc557207d44ce3808743075641ba890c723116f448445b5131a0ca20627dbc5551f6d448e27b9122a25f446c391506f8aaa41ba896c6bd0efd44ae0938125004144a636d859ca24f1c8c892c2d30281410e2778fa70d96410a87cc5510a821d0c87c5123828240ac39151219172229a872d0e50e3d3ede7db815aa2171574885511f8a4a149c1b8511d88c6038a88dc5f9114d4176380905ca23312341f5849ca003400418a48039182200a800d0011005445e84288a490bb230442e84c4a22b1c4c38a859ca227202c1c451118a3641d240fc821103d443e463884b9132212a886c6bd21c5442e3a58796a21301e40a251078dde15343bf510587460f22881c54b21c543262ab83b3219144061d7815aa1ff)) (q (ReplayFast.packedGroup 6 0x41ca93ac807100a1f7c890c8c52221420e4fd9083224249d455d8a011f4e21b497d80e902fe4a867d3887110c221bc2fc853d14160edc3a88151071e0dc4150930d09424c1409092a10dc627e2986c86d0e16200c35e92a1140e0cbc985c3b106294c262e09307808606ea3d5c7010e45181e30386130b3900163d58004a60b3eac503507794024bec83b5121a4ea2aec5019121140214f47d3886f10e217e443084a11f56048450389f90dc64552981c7810b7a442c8ac8798a243154435e91551402281c2468fa70d960cbc381886d10e227e48cd885d10c243341cc806d0802458c0a085e90bda046c21b89e322420c1a93acabb24ea4bfc50153018b7a1be297fca011f4e21b429e831b25f64ba44f1833d13f23e9c43890cd25fb04840a052fba10a33a49779111141549d655d927514054be62de92f58c62167293ac3cf22161c4c38a86ff09b61d2c3cc91ab07a20c6c93a86bd25ea280297bd0411f554bd618d8fa710e221843918a06a4eb1df431888ed140223c42ce85b50b7e49d48cd5083a106280295cc07713c5420e8418a08a5471d5c1b840c9902a41940645231819a4a8c22c5083a106280a8dbc61b0e7945de9188144a107420c2a289fb15764ae47d3886f10e217e443090cd23a6281c97a849d22ee0fa450591b70e1e0cac39e861b13c546de0a292e900da46dc4f152f58d7a4a869508736819319243b587610a36145c0ac844b07060264064927aa5e7055c0bf40f3819a03ca976c0cd02b146e643890cd10da200c0a08145023601b41808205054206f418b508393f62aec95c8a031f4e21bc2fc908324fa27e2841ca031f4e21c443091b925da420c4fd51778e8641942a29176a1074bbc195908313c6186c95b8a0aa373280c7d3887110c246e4976d1d3140d46e67d38871219a0514036886f0bf215148dc849d07d24bb48dbc61b236d4bb64f18fa710e243340a28f5d0dce4bb2978c3af1e9d4bb60ee81d503ce3aec7738f55036e176c00381c6a3731af48dc92eca5df26140ba89cca5db278c0a0814509363d447e881dd1d752aee27584f115754ae650092eb14063e9c438886125da4ae436286cb15614bb619e917f13c54bae5008a091406281c7d3833f10de27e42fc927ca5d301dc82f482b90561fb2973c41309c14b960669218a5c71274903844ea5c3150c223920709394b7e42188c8a5bb152c8a452db8b6e3ec496cc58d0de94b5e2e183f6a5ab1f8445752d3915a4b4685290ac8d671acc37a52cf97ca1382966c65907f54b2e4308722a2f70c8c8bd52c98a2e112a963d0a51f41463632c918c8a3b10e428e52c58e1a1aea961c04507f14b0602285c307f94afe20191c0a40b14f427283eb24094af603181c8a29717c48a552bb8ea20e4c3c152b9863645ea95bc70f0e79460e3879182a56b425485652b38e964ac63878794893f0fac24f52af8e1647e2956c6110b39439641a886121c91bf620186fca557171c1ff52a98e06410a7e6c2fd1f9a0c1a953c84b10e54a960d58020a54714640ac52a18c360a6c4f1529f8c621992845c4f921154a7602e81fea5370fa435e90a6a53301e490e52978c2e1cda94ac3350e454a4e42588c70f1d4a4689784a0a51f01141fd528d8d723e6a945c455221e1e22944c0cd027e4a1e86688b2a50b137c0b652838c2e0d0439b44238806033445988350845216e090885b24f94a06212849b027d49fe22585170ec149f62a281210d9e128293dc8110f4549e62108835116549de01f808ca4eb01b421b52738c3618441fd527190761ec490e526f8ea21dea91cc5eb247149463a1870124a149b61de9264a4d70234934c0130251499e42f88c4a4cb1d5c3cb52638f2e1e541d0866d02ba498622c925f90961f7292ec7432425496e0909058a4b31d4429c52578f021dfc29c85bd0c6a199292ac7430f11494e19a8140a36f46dc21b52518ce21e22927c0410175415e82b813ca49b145c3c4524b8a361e2a924cce9210a44468889072a48f0cd43658121224549164258458a4871d0c920c7010f1148fe1b58538a47b032c1da815d1f6a1e2a91dd075222e3eaa91cd21d2056458a91bc03b011948d61d8878aa467005c09452318f62232a917c58d0de54186830849ca45b0294335522b90be22ce3ed8849116548a690e902b1f55484e1d9921320e9489e01c80bf00220232912c7010f15488e33d878ea2e31af48b844678c72119c2205163865e458a910d13d22de1dfa90fc321028948761978144a4371c0487c52198806115a431c5f310c6221290bc03f07f1439636285eb21c948563c79213919248463ef815ca41f0724100520d82a205ca3b8c7710a71421e84390aca417443c22a520987d6127c22292079082215a902c49f0bf221bc85651818a860fac8c0849ea40719d4426c4550d42213444d4833883e20cc222520189e221c486691ff865e05028fec135004147ee38091f98e861e2a8fbc15102d546fe281861b237e10da8fac5c307f5446e88d849c8dfb19d422d46f78dfa161437b51f38d8a47c62a2905888331c0c275848d0d8a15147d588a5114e21742fc8419093947be2d38cd28bf714f436290ad0bf6128208cc135023147b642e8850a3d717840e451e989763f6418351e78e961e628f2c7a710c9478e0ad87df11924786339878ea3bf106c42e51dd8b72) (q (ReplayFast.packedGroup 6 0x244c981536b949628c42f5870307660c541c782b926d63da25dec54b26f51ebe19e834326fa4e5c9ca8bbd0e06292c18d939f0a961eba5dec5550aae29449ce89d68f5f13dc99d8a310bd61c9445287af00f2263c23a8a3d08062ef442e53a1a67614ec82c539f8dee385a9ced2850ade42e626684cf21714a16293852507764a149cdc3bb0f2d4e5e9ca9396a73311cc51e539788f228c427b847f08e6263c51e8079080610e406784571092433490e5395884a4e4e18d938f8d964d460909350884b0cf49c7848d09d2109423c8a0f07d61c0c23c8a0f08fe11cc4c38a1100f2154c9c8c40310ba20c421052718d8a44ba212d38f06860cf421286f714361b147424425a71e13a419e854b2676285c50787030bd64e444c3807907d649c42125391891a11d450883eb0aa6100c20f862709894e3e19e8a12a71b19743be538b8efe0f2c885529989ee4a629c4c3eb1ce544be897849ca70f04848a653858b2219929c1c4410a714e063ef8806a5c7150c1f592e2a6ff371415b8dbaa6fb0cf4096537b8dee3a12944c4032511418e83184a08eab1d543ce53799c021ef29bbc64f0ecd4dd632e825aa6e34dc410a822b0452354a9b8d3711a6208bc74b5373842a08b41148f10a6e3086410b8d36a6df08541158d5ca6db043c09c536b9ff218749b4c58d0df14676003919ca6cf011c9b2c5c503754d8e3398f7ea6c319741294fb99f72056a9afc04907fd4a2603c9288a6bb142c856535ba10e1e3a9acc54309414d5e2ec85d709c12bf62788afca67b205422552078a86112c90384a09ff316dc7fc501fa03e0672869d33d26ae434c79a535785760afc762533d9db24cf47b853558e1622fe45f90aca6a7170412681baa6a3150c82c534f8282433c8565187a30e40ea9a6c8b7207526f636589bca4771d0c363923aa6971b1c9a4c743232a1e2a969d2d30e454d1e27b9338a68b0024108514d8a8a4532970c3eb25c14d0e1238fdaa683301463182b718794cfe286850b1f6d4cf615b8f449197083c2ce48099012232a99dc4ff0add340620e8e72995f34040788cae91570e9445583c8a67315043639337a5ee42b299ac6ed0ef94cce1d780cb1b5922fe45f886ca66342542fd41338872034c931412d8266002c096532f8d8a1c8a8a6c6cf22994cb62ed81c8a3c71c041da91e2a6071d2c1c783b92606438a995c00901194a062a5850125014ca68328764a64f0294010487f814a21fa977c32f136d49e637187369ff316d43be4abb8c6e3fe2064c9fb01922aec0bd8179130a27345028a0109d611e44fe807924f14ae667492fea4f311e44fe847313fe0fac066840324f145d6090914d8642416255dc0c913f645d455d8a04a0ef0e641ea4abb9406280455d914d140e1c0c83b92ef139a281c1db838f1f4e21c492390cd13f24ae41ea507795762804501914d140e0cbc29e815702fe03a483b874b11e223b41c783b922161e64389918d212e1df437686bd24b627e28a6c8f111da45344fc932582420c840a090cd10e217ea8a6c38f0dc60cfc3be87370cb2194c30b85fd229a0a9c2ce532382420c840a0514f8676453a95cc31b067a4ae40a253218d7a21847d5531f8142084298ed24910d94c6e18a92fb90061f2a94ac3e70a7145d64fd8a091406280455d9311140e414c8ba52578d8e4a5290ad0411f4d452631b8668a13f0ed484f45fb8a7a42b22b2cce910da1592064c9fb0bf605ec4c28a0109d603242a59149140e48544fe80790bd60cbc381921d0fa622b48868724a42b4524503854b02f227340bd89850ab211b44ff80cd065e1c0c92b8a0b076619c490a52eb9f6a1e3a92bc4390a861a5c3a5926309a6438c35e9059024227e41cc9257028e05643ee884b254319d422c51498a9605e44e688f111da14049408a0b0a9613ac8a490e313f21af498752818e961c3c8d58795079e0f348aa873d0f021b7c36a85d525e903264fd85fb140205e40bd80c8a3e71d0c380923c819328242a284eb139a23bc475898513f64a0450386c5065e1c0c86b8fab23e6491c03988a5114e047467480c8a50328244e6898520a6282c841c7430e1648f22fdca0313f617ec8418abb250228044fe8a070a7a17ac856904122c54a0650089fd0a7a3e9c436887125f620d4866807925d24a8409f921f13c6046c4fc83990dc61cdc18385e903f24a0467f51cb8c221cda2fdc5fb1405435e36292288bf7420c2fd85050e32133455d89fb140228244fe92eb1f4e21c4866883510de4194436853d25f603a40bf90d722eb282c872c70b22e9435e03c83bb0f2e1d041ea83790eca1d9c34f92808bf7420c55d8a01141227f47d3887110c2435c36285fb21ca04ec8e550d79412280455d89fb25d6435c50353178baa42d286bcfa710de17e493e89f910da421429e88f111da27ec97d80e925d205fc4f1931714161d0c86b531989be05ca98bc70f22aa0eec39e87970dce181485a52fba0a64bea91cc07924714c4e2ea85b70b394bfe1d7909ea5430d0c97489e2a1072aec4fd9083099a4c4c50192ff262e282c500853d215a21b48428ce920ee444495089cca62f0ee488552ff879e442c97f53158c7e02ac10853139406420c2818a011412281c988cfa710e221848e95083a106280a986cfab2476229428d930ca61f0484190814120b21f2c286930d99d2) (ReplayFast.packedGroup 6 0x42b29e7c86d10e233a440190cd279e4f440a291d5875e473e013815b02ba14540a5814900a2217c09183df23a92ef624787d7275213bc0a68bbd0fb621c4856850d22012ef62a6831b10c245c47d584cd0d7a2ef28c7c781231e1dfa8b8c861219a45c2877c4ef239e43ba9e7c18b031e0c5a558c6490c9a2ac299ed33d10dd4f161b6837102aa08427bfc5412159123e19e848e98db1f1c09147d786860cf450c93cf02f20cf44e7814d0a9213e4636811b096a0f8c9e7817b079e4f141a1833d06361f5c0a3851527ae261c9e98a1d05163dfc50b47d7829a152427c8c6d02361f5a96ad2d51f551f5e3eb90a8a7af065c0ca836c8faf1af43eb8faaa5d71f7442587db0aae4baa636d3cf02f605e41e7833d06364f5c63653d38a924f4a9ebc17b27ab0a2c4c353d3a6061d5c9df8370a5d70334201885f0a23144422b4c6d98da273c27b81410f9633a48808515142e28744c392eb1f7531b64e783b318da285c4c38f7fa5d63dfa9e8c4f702814f3e845814ca47313dc91c517189ee45c47d553cd8a2e11528b8d17102814b7e21c867108964b7c3c453bf89f215249de86b51f364efa9e5c6b5279316f437a53c789f215249ddd0a7277642a29e2c3d10add4f0e7d78780a78305440bf53bf8dea170c25a53bda152429c08993bb809204a29dcc5250a4e0dca88bc7430e46445c3c453b7a2de1aca9dac00701794ece81981c8a76320f44229350a75f18d422053ad82ba4eae1338318a7530cf450a4e3d84ce38f29d3c3b124154d4e02080450969482e33d84030872482c3c840d7826a035a8c7c74b231a463a946c373251a0db2904c5b50401035e06b88649f834a149cd910b096a42a43a983f50de9219609a817102de04dc7e04747810a01fc010442580864d4a0a6c14d084a0cf43a38a14904f02740704747829a0cf4904848f86862862085c027102a15042a88649087611141f78823104e15fc3e387470246123c085883e8877144421c843b10ba219402a8404a74b15047d05209a74a0cf490453a59f4e21c443091d32222053419e8a1aa0a31d5c82853a38bea4dfe43387eca6fb05d48935111829a109419e911114294ce61db815106e14c2e0a8816ea553133c26e8436a22305341a1833d14320cf48889209829a284a888c8750d7a053419e9209222148561c79127876e0f5a888ca1d06361c0c7d3886d19d2200c8429111139e1d441c78151076e0dc415091270629482629e83b911f223d43a5870309e20c6c8858799099a136c38a8713071e1df48c686311f5e285c88a89f91ff216fc856887110c243bc5078295086e0f5c0838986a24f0ec450e4875a42a3eaa0a6d20910ea053418d92a8a1fb164437c4875829a13dc904937d063621d41e583cf0e060e8499c8a4f0ea24e8c7358dcf05720c5272ace5526fe0af415c8e209cab370472a82cf1c3921d60a688750e0613dc904831b224e43f45288751071e05441b882a126164e8e4038803214a229485687230a7644b287ec8752216449c86d90fd02ea292c965c28b131d449e904814d10ea243c489870309ee0c6c4eb8751071e4b2c52893030a76449c1d78f60a5970ecc93a831505420dc40a390731f721f6c16092ca90eb053427b92090636293c363854110e9449e856887110c24334893414d8686053452651db8e1643e20a6d2090686476c9d14135829a04d40b653a38a7a139418d934ea7431b3c451539f85760c52904c4250686482452a4119829a04629cbc3b702dd4e4e39188b70ed548262129393149143f61dc874b0f3219f43cb871306860cf41c790fd23fa4824293911f06e60aac00b8210a72b17d403e938b8f6e22229b5c463090d48261a1833d23fa442c29387150e261d2c32e877d0df218342e2920926ea094c100810501424d6601c80bca6a310e422c52098392004c85dc2ab06e137fe32e8780884b42ec18d833d06864df421283d1079e37fc0bc920926b24d443ae86c70dee4dac8f88a50a6d70ecc7c05359a71e275a9a8d3510d7a1b2c9b5535189ee4d642a590e326a2152c27b870314a21d443c085bd0df21ad41b8814720e64b2c3ed535994ca4c3c5275209a1760c6c19e834326fa10941e883cf1bfe05e490486f726b24e3c52753598d8e4d644eb91f1824247c29acc6c7075e3e0285dc31b067a0d0c9be842507a20f3c6ff817b02f2273c4c38a13091a42ec97593018516285a975c66d09ee1c0c9808a1d07664bac97f53018aae1a1450892ff0fb6217c2018479141d42ee7bf8fbb14393dfe1d9870324ea42ec7bf52098a9647f28a6c153055537fe50c817923b645342a591fd149a298c4ee84eb0e160ecc0a0930f1bfe42f685e87caa3fb442c3a587130efe4c043c0514da3b629348a68a60a3b7048452651818d720aaa3d7c13723f9109619e8343084a0c6c5268a190f5e1af4367910314c11ebe5268a19024213ac8ed899508f628dc2a1935910a22114904847f08ea460452d87af1485482623d8a37080611d452151db949a286409084eb23b628dc03c81430f9a17e49ac51db949a286409093a0a31710e4201918a8f5f10e48ed9208884b10949ca87af0d7a1b1c9b5d103149d2ef63a5938a8f5f4e54381939714960cf41a1842509ee0c6c3d78bbd0ade4cec2678a310bd61c94452880326f643644eb939f14a24dac742539f921e)))) (q (q (ReplayFast.packedGroup 6 0x36c007801f003600541c7910b099a1d2c47b9107021523de3a5838f0efe337ca0880db11ee248a66fd41101b6164c2c3838f22161c543a5865d278a22441ea48f7871e46ac8fe941101b6442c3a5877f11ee1c543cc8697281250349fe892b07aa00540e386970b26161c37f831b11220f5c3478cdf02f611c448d90ef1d5e3cf40ef894499bf003c00a808b11d2141c66f8ea8a83315341ff5417801a00640615415882a1872a08c195071e065c1b654078b7e170c3be4f5f946a17b44f44ced93e217ac4f4450783be075c0f38ccc81b71d2c1c794110b0646ac3cc910b0e261c541ea8ced029a141c1eb84df282a1dfc3be85270a963ebc8c6868f1ebe036ca0390352817502c762822b1af1502e114822f1a89036e0bf940b02e6036c1085415871e0f540a691ab0dda0d2a283c7150e2645643be86311f5e141a8acc5c505e21be276fc00b01793a7674e8f0f042a3afa74ec21704523a7269ecd3d1d7e08ac6b94d3d845e08a469e4ced871e1d2c2a6910722b12ace3428482839f331471c81cf1c492a2e4f18ab315162af266fcced03c2074466f4ced9dbe073c67654139cd634b411a8e2ca8230e3c885874b0f32504488a4e97a8263a5c6a982211a6d3a5e1138e96a82735d4760821f1e21087610e8223046a3a7a10ecd5b043a34faa08c6310c7a4ee43c0540f8b821df2a05c0c126e1501e1eb810526e15006004801702554b4e00380130255409627792d29ee7006c00780c29ebf0f0406483d691ef0a841c7874b11ee3bce88f878091ef1d2c3cc8631071e0a8447b93c48a0f170428381b69dd300f4763c5c1036d23de47b82ad071e442c38a87130e961e648d5875d0782084ca0387810efe18c432f865d0dde141c1ff9409281a4094a0081951f5e3ba41878ec703ae23a2763cec71ebe3dcc0e685b3203d3ba688587130e2a0e3c3a594070f0223dca06940f23561974812877f2812197c37787990c62141c1ff8213055a1d741e094111de63ba474680370b66502c1c254118e960e3ca03877f11ee1e0488587150e265034a07940904260ab43ae83c11d2250443f48811070a3baaa08c5a703be0672a07c193038e00547d7540d867a0f52a05c80f1c02068aa04c2f107a9501e1c782a1223d23de150838f223e23daa02c38f22220f52998c4e52661500e19693a891ef0e3c3a58799235647f43c086312802065447b910aa8030a841c7836ca7ff17140da53fd9ff2187a9fdcd21043a347274bc2391d2d4fe602181b2a7ef05341a55159871e442c266874b0f3246ac8fe8781139245627e9c061069523de266874b0a9a23dc4e4c54d0dd6272485348f791ee006c7e94ea19d42086c76953f59a8608cc76953f3857e385a9f8cd4504663b529f7cd2d27db39fc1138e50a7d70ac471653e1837e3b9a47bc54d0e96445437588f70ef54ea627785ed22cb459485652bd9d5e08b47a04e939d26086c10a8eaa9d273c0c1168e929fa7133428387d7222a00540854f2f9e5e3f4c75682cd1ba53f4e16582c91be13cbe7978deb05aa3a9247bc4cd2776429c2df87d691e7086410a8d328faf007400f91148f8b353c1158e928f3f17040da4645808204c2283c00d001e4452247c5e12579042e094802107c612d204bc4ef215901ce2a686590dd61dea037c4590a1242b2030cfd307d20f8c32287d7275213c4247814d09320d0c19e831b0396141c4e788f511ee23cc4c38a1927c61c0c7d18a0f10da21bc43884fb07e6200c43090cd22e23eac8b1921d0282149c29d854d00e601bc50d86bf02160c5c18c810d0742048c09a816f02da1f14030879f012e00827e9c7d7275213c40a68343067a0c6c9f08a1927c63e8c507887109f621848668fab1fa605029f4c04527c94f9e0778d92a7cb027405e464586860cf43228a189107028405e4645879e0f443eb93a909e2053424c833d0636072c38193e127c623dc4798fa3141e21b4437887109f6200c43090cd22e23eac0a081450a76153488f86bd0236286c15084b90d7e0c5c1f49163021720542a885a30b9e042c21d85f5088a220c322857ea7c713c403c8569219e48729f0c33d0a0e261a9eec8890be9485623186aa9f83064c0c882008a0f123c19e850702ea273a359c0470975141e247833d139e141c0a68343067a0eec09a90d9099e137c09b910b1f824f749e79215010a4f7c10081c9177a160435990a90092429a9efc047009612d29eed2850a0d4f6e2c785930d1d3f0628392850a0e0eec8858135029a0d0c19e93cf242a3f042db83f5214d3f060a683bb22160d0c19e8fc10092429c359939a9f830eec7e053cf8b1200342cc81290dea42a291ac5830d1d485647c80d6977b072438a85e10f39141e1a1833d14321f5c9d484f1091e053419e831b03962ef491a8507242a487291ac4f127a248568669215139d141e38180e909e20c6c4e7921510c21c9c38184f106364f3c28390ad10da421491a521582ea21c48568541242a286a9e7c8f311ee009c38184f10aa21264430885f0e46173402a841b0b46283c03e84fb0f7245c4433853b0a9a17d48568a1b10da21bc35f810aa46b144c91a4bbd867a2872247c14d09321f5c9d48551091e13bc381831b177a15049e753d981a605729e7d3cf21592ef619e8a1b177a0cf43eb93a9091e28749e9c70309de0ecc99fd33f263a) (q (ReplayFast.packedGroup 6 0x424a5e3c045168716fc1ff4b33966612245a189fb17a6323c10b8231178e31ac5ec4c8f97a62d261178b48990b001c00480e698ef08441ba4c71832e06541ba4c6b81424d0a62dc6bb0b391906320859c96870f045a14b178abe2c5a614c05d011530962c5821098474dfc2f94c2180863b1a5f5c5bb16cf010c0db4b5397d62d4c1108b6697d7087c11c8c22844f2d345f5822717f9306e1198c48972b0ba45ca4bf18d5e0a8a0c2c0fb03092d6e5f88b5b04522d325f8c22b045e2fc260ac1df0456278a603c02f14f52cbe59781a298032dcc10c8c2897f316ec0fc8a9d807a06da0f9c1f315392fa63db87ea978b162c3324b9f8936293a5afc5b1034604343578b2f8fc61fe41514b1b96362cbc0ee8bf89637077c58d4b3f805a402a59bc99927a62642552c02f013229ee59081a294db29fc1f58a7a89130e442448b3f05b215742af8a6d0a5614a41b84a6d96be0efa244c48914da2a945cf81cd166d2e7e2448c21154b072c0e281c30bb601745528bf91637079c58d4aa58396077c0ee8aa4973317840e24b9585b20dc25c8c2a70d752e362ed81c49707018c0e14b7f80ba071a5b5c05d03852cfe24481cb18a2078c0f281d3167e322c54e8c20954b2cfc02e81c70bb6322a54ec05d0bb6071a536cb6b04a629b45528a9c96d7156c2ae925d1f962a7654e8be903be305254ec1d7039a2fe2533c5290a3e37fa244cb430912299c1e082130ab615745b58b7f10221fdc54e4b7f96860f0410982ad0705299e2ad855f01d2299ca1e4a9d853e1a5c3488c9b0ab6157454e4b3797d209a46004a9d8cea2a72244cb430722122405781a504b60cf41288b3716fe2e7c1378c9a96ff50dc052900d03f92df69e989ca94df0ec41d78a6e94cf156c2af80cf0196299a5b5c39118c52d7e1e78be496a310542404b4396662f9259bd25d154a07fa599c5590abe060254ec67315392c869bc80b4963f14ac294855d0abe2aa258bc18117c92c463e080b495530efc1b84a8580ba17840e34489872212222fdcb5104ca2d7a244c4890ab6157c2fd80e901de50f22fdc213192612241568aa90052066c3f287f50bf62a14036855b0aba157c5888aa50d2229b434b8201053e0f0458b83bf18e12c5e2ae855f07560ea45374b119926326a542c25304a2156c2af8b11013a039c071806301ee2f1412e8bc68913324c2fd855b0abe122412982511622027454280e71642018c12e8b1e9623156c2ae8b111f962c5c5bf825d16f92c5e1308c06962330941308b98950b156c2af8c768913324c244824716d62c2c2ad855d0abe3f2c5a882671686029462d448999262aa42fd8213055a156c2ac825b01422ccc3f687e510ce1fd45888b37191e40345cc826b18d62c5c54286970d3e321421a810309112a161338c1b0ab6157c14f80cb019e299c0f986ab15092c5e2ae855f07820efa588c0a10ab6157c5528b83163e099c58880e301ee2c5a5c1c63d0ab6157434a85c90d221a5c5528a6d201a30841338265172a2e345c885ad06c217d45c184150aba157c18583bf170e0f0419e829f01d2024a806c55b0abe316e02c80e69667067459985ad18b5324ea218c92966706240cf819b033a403401985a70b5a2ccaa21c55b0abe09bc5cf80f901c54e8e2d3869d0b964e8c0ce54418d3a50fe2e585f4990303a405e4b3396663202649c5fb04a209a41378b51286e2d0a63bc0f501c52ede02e802096672ccc5db8c9318ee12c4219543d81c62e7a92ec55b0aba1a8c3484aa98bf63012553c697283d2a962ad855d154718f4a1e4a6d8ab6157431e85d50d2917ee2fd823f16e517ee2fd8b7294d314fc21c90ad097a115a2fdca6d185229a412481a50a5614a42ae85590a3e13245518aa906ea0dcc17182e5074242a42fd8aa49547092412681a50a5614a42ac851f15460dd4172878324ba2a9a551c249049a069412f852b0a52147c264837505c60b943c190a924ba2a8c2fdc4e50bf642540ae4a69849209340d2852b0a5215742ac855f0a3e13245378a6b06ea0dcc17182e507421e0c8548a6894db09846144a6994d229b438584e521f150f62f08694980f099c603543b8ebe27d2a1cc02f033550de2ad855f286b029403180e6a8670b141648ec2a86300a466950b78c62178435290b6a85f00bc669542d9fb20fec01f8206a85710c47ec4deba85637ac1678ea4a8570ae415b8dd4a85319ec3c654278d6a0aaaa12c58d0dae3ec20b4c16902c20f62a11c03901ea4f92a10d42105920acc75554219d6e0af4796541f8c621982a0ec0fd0915506e6e78e2d05923982a08c4fd0a9a1b848534433886616e401f83fca5c7139c971540d8b6a16f439a540989da3dfaa02c4ed0ad13fbe2d08feea78b018c5de53a98e0617c43925293a3fa1e2425f84c3215a11569538454a3fb231c464884b214a115425e90aca22319c48c5870b2525423e84790aca1f700fc2dc843307f539f631b85c10482199266fce7d0d3e39da47bc23f0086030a448c9230bd6240a085c2410f3d036e3a5910b0e2a0e3ca0880db02161e043be83d50b0e164c448911e8217042c2a6941101b6003c2c9801b0b0e0e3c1e090fb11ee030c0649405042206dc9b848f782161534a0880db0a9614ec1c7910b0dfe46ac32e83d50636444449588f712ea0a144a348f792464ea4474410ba822) (ReplayFast.packedGroup 6 0x552e38184f7102e206c4018861219a0c547d582c10281552606994a4aa8f034c0af925f294955163c0877f0db63eba96cc84b10ad3d2602194d89e57160496c4eb19e920b3c75c4deb9bd63ac479582bd1be9550e2c385970de92c0e56686cb160510360e4840d0bc211aaaa0c5e1040954062c09500aa7f163c2cb87171ebd54f62c3858f0c3954ee0fe8ff7040d2b3e3628ace8d1b163c1f2859307ce1a32948c4e92521400615c9000aa73016406e5537829a0f6aa9ac431085e081c955c04b255554ce1fc83f71fb200fc2dc8206aa631a943ca552fa80e0fda9fed04d27f954b62c1858b0c3d54ae1779529808e06e2925c723114a33a4842924b02b5549e21a8624aa4b02241025523808e537aa90c09d01b9020e94e8083040d547e0e181c500ce40caa8ec4f9203a47d4763551b914a546684291b0a70b16149c2551784523b52a8ac191032a0942227c2070c0e5442224c4490a12113aa89c2b91e6147a637791e8aa23081c0fe85db1f6152e61dc94b90add543e0d2825aaa17542c2df85390eb619828eec42f23b9543608982db0555542e2df86350cc154262e081b8aa0f00dc2d983ef10521fac0cf83810341541631b8660aa0716d430e95018b1619829f3d3e7199553fe3af8f8ca9fb102c0418436a9f711d422054f98b06164437a54f5a9ca4f22a2ec74328b9397ea7a8e5ea9ef160c2c886f2a9eb372c09d8cc6a9e707fca5a8206a9e35394a6a54ef856237baa76ce830d3a39eaa75cf5b0d3a3d52a2ed45d23f553a62648538a9cf1ad4a5b54e58b0a164433054e3973221da931c43924c547f621c867b23fa1e3aa70cfa3065e433c9e854df8b8206ea840c3b321015376197912295932b2439154db841a0dcaa6cc5c503714d2e380934aa9af0ebc6d654d58b7a1bca890c7db2241534e197870310c220147d583150d7a0a8418054d19e2e08a475154cf821a0a8aa66c3cf1cd54f763a58780880b10149ee54cb87723eeaa64c3a107ad4a7694e8206a98f1bdc6fd51958d7a4652a62c6550b39530e95681a5253b4a740464ab38b722acc35547a398da1e8aa60c2171ca152fe19e83d2a97b193c058844aa9770ee41ea525389de42b443890cd24a552e62669264a96f171437a47558b7a507c3aa8660a71f0cd49c74acd8d8a1b1c56651e9a15213ec8f454b580ba072287ec58321f952ce0c882fca9630c8c82154af80c20812393c4f7028a1c9c03685e9040912ce27d84b2a95b433c7d054ab85320a744d754758d8a51d2a54c37d079240fc40c851b294f41941be86c70ec9529633a9350a947001c00480dca94310e40668159292f497c22b54938e020eb4a4b8ce9210a524aa4dc3a524523eac4528ce92935527e1d6949da07e146c837549b81de05720a1c1a50e06218440281431f560c5408d86bd05420c12840c1411f721f2c28d9080a9331c0c19c88a5114e22b4674880320ca1f4c0ad8315201a146c150811b0ec21af418252c98a164b22a4bc339102e0f2419c84f7114a1f2c39182d32019525636386490ec5524e1d69491a44a523e28d815aa91b13dca45c3390e4d2b2645b876095872b2436386c515852b2656486cb15c9522663f869d19193d7e1f2849309c133b67af85f119d9521e05b80b90041446e274911aa90b07dc217804ca907362c15f8d66a9033aec7aa8c151add3c867a88f59088635ba750cea1045a0854790547f8e0244baa3ecf5d1bfa126c7a84b87970e2e142705061921e244c0104647a0c2107a1f6c64707da1112390c721097e1ca2a3dc67128f31e3ca3bd10f26a151d62a184e90bd60fac88dd11b0e5144be279854307d61b2c89754738e260aaa426c6490bd610e4201884ca8e3151c1f59270893f150c24f41438e0613dc38c8861219a20148b18143063217a403681bd040208140d28348a747077c9d153a9865a4ea2a37c7032805445e3809116a3e31b3c8f8485b89d6216a8a7c4f7229d48a627b9228a8c713dca31544d86865132956c33d255946c638591b0a8670b34a194afd89ee2bf283bc33f20ed458e27b9162a43b13dc90e440587be1012a36c39912ad324e2e18c92a4fb016c9b648f7814223da8aac50122a91ae6275927c833f06240cf46b78d6e16442c6868f0d721e72763c4f91d8d4e760bc939ca6cf0bec9b3546b8ea2441e1c99106a8d30a9c8575281a502413aa33c7150e2642d484b8798a00f124480344678a72029c2334cd5887233526ecc4390a8e3762460c8c10889519618382fd0d6a1bcaa31c703065e1c92a30c4392431517e235848092af1b8c3be4951a8be25443628956a8bf1b2c3638970a0c71b3c831545d918641943b0545b89f215248535459872e0f6aa2bc8cf1226240c05892e2a8ab3cbc6fd82b11bb91a36346846aa8a714dc3c054518cea19ec4bd544f8a7e409243bc50710ee3a340ee8ce4a89b185c102544b87360f6aa24c1991d2e08dc10e544786ca14e2a22c215045a3c22a21c7510f014cf629f8439267a3e9aa1ec84110e54de66b5821b1aa14d0e32e839d0ef94cc627e84b4a63b4cc40ad52ad834a081a92ec13909c1471e6e082bf1b75424e4b683eb12e5403619c93d09f97507c33086330f293b1e2a484b4992712c41fe476b8c0a4ab23b1c7630a161daa4d9c0d3019626ca647d31d1f412f6627880cd238e05725e9c50b0a36))) (q (ReplayFast.packedGroup 6 0x33a4401832f0e060ebc9d65467a8ce1e5a929c53d0242494aaebc33506762a32aead3d31449574e0d0847f144d574671681cd1c81573e089957d808e04c2aaed0f51cc144b68268fb1aaba3ec43bd4c938092324a889c6cb1131068619481a0a1eb0f1c7354fb9914a44b4456488f9f72050428694ac8fcf1fe488946ed9022223a0d0d0f50dda105447d875d0e3239841a482ad28d60e4ca978e6b1ce6068473d841d2af906860e581fb03ee332c716802b045216cc0d087e7071155f666581ef01fa55f2ae6c4b523ea42a2ae5c403280a21b442291c0a5a34b4440e51698e0245a287ac3290e3243d28acc4ef22b1563e1d2815ca2b3205c40e912da10a4294ac750018212031c22b46ed8e320ce4ae588fb0ea20ce4800847b0e320e4c376854b147644b492546ed87260ab43a8854b08f61d74822908b1cc239ac3bf8781099a0d34a97847f0dda1b7417991590f2a072c7398dcf1c5a18c401a85b3034219943f4821310220e22ae5c3491cc157263778ad2ab8f4114266910aab8b1af45695001ab22400423e828914a5570e1338e40ab8328740908a50ab7f21c47d1558da80e0ffa8ecc54d23b147a62a691e8a0034004519958d1f4d4006adf83392002283aadfca3128d623eaadec5250f2d56ee1da815e8843100c21054698f2a51a484b5137875e44daadcc5bf0b7a429a901c6c722f54756020812a91f723ec0a18a2a82b3213c3f08158a3a72114aa448fb828623ec8ea8a2708f611d43248a1f2406288247dc8fb23a5475647d847f23a7050c51248fb828628ac19784f71efe21c4866886110da33a40a188fb0aae05040a2934723a61c0c8ea55b5ab6a22b2adbc8c50e3f218438f50258e064092adad0a52b4556ce321823326f1418e2a29062ab6304ec6e7534f8a824d3aad7c05900414cbe274932eab5b1b148e6547189e651c28a5c4f32295567e52783eb1471563e9ae9224ab0b0e444f1557d9c82099c6c94ac9807604aa0a1c1431592556e14389970512553e23f8a5c8287050c5648a5682872b24194957d07820ea4aad954f0fb633a440b83c904f60de40a18a08aab72b24aabc28113e9553e277959f2b0a21b2a4cc1bf1c812b26a4c8ac92afa563c15683c10e320ce427b89150e060e94aa78287028240dc4c8955706f20dfc50195ad2ab60572ad6c0d308ee28faaabc339207e1434aab55558b4e068aa4cc7191592526424c86c51d0a53c473f957d0c925552a4cc71907822b24abe95550c9239fc33383911cd6151c19c8e61069a072c0d28e2d07521c0ca4c90f1291a541c2f48e730b7e507ca76555587821c6452984ef1efe0ca41d2958310e23984aaa8379069a050c50255ab877e39baad4ca4b053227b2ad3c5470c92431a2bac2a30aea068aa4dc0e31b2551d62d981a2a34b0e448d2501d9f3e1102564cac9211611e423f8339050e40744c74ac9867213dc2a3908b29361924a3a8703050e263c3628ac91f5551d6abe908b293611ec32484f70672151c1e08719074a5554a3a83912b5252640d286252b4d56a6381956121e21b1451855a78e320d346768e5ca93713dc19c8a4b0d8a1c0ca4d9471132611ec51a5475940251d44fe52d987d64b6495f55a5a6a602f2ab2c4452aca1d82ab8c28113e12b26ab88ac89f6f21b4aca8fb6ab4713bc7bf55a183ea3fa2acfcfa92b2b143485644558a2e100c22a55878a8240929bbc45f09c14b2632780b125924ddaabed5952b0e2854abe958f8a8e13bcac75587a116561a901c439080617ac901559d81a65182acdc5470ece145c22255999996565e0ee8e2cab2b55f4ac9c3a929530ccca54557d9436564c29f84ef215a21b4401887110c20ccc27787032af9564eac3908b14ad107e2f584f310c2107c26190f0ab2313bc29f958fa15a5636436958b99d2561640183292b094076274901d1315561eac38a132b0e562c5275587ab0e4e3c50d558b8e321bdc3638e84ab13192452955878d8a1c649bd55858e060e949d6557d874a0c54abe958389de0ca4455557d85761c8a96cd2d92af956061f5957ca39b150c1f585eb239955fe1be9494aafb13a42a1849ca92f033421c9496aaf708fc81455798b7e0fda8e6c4f3239955de3819392a6ef151c1bf93769e733ce470582bd1d9155d637686dd0b39458612982510c864582a4bd49702b9473624e88570bf2189c45391ccaae70dcc31fc63f088155c628d88a519d23ea2a2ec6c528b94b9621c92e4aadf17ac8b1501d8e0651c2581c5810d1d2b4e27c901c959b2c0c5668ad2aadb130c8e0556b834a0d32567c6c7159d49fe40a906524fd55a627c93532a39559e0588d86aa8b45bcaa2529b8e02527a394c7bb0f65107e43088350e524a6c20f54aba9562aaa925c33909ee1c041d6924aa94f529c45344c18aae130241fd0970f29130621c80cd29420564260883f0fb155961f486bd28b5418e0909062aac7085476255618e06557e1948722aabb16d430e555b8fb6046c0a1834d29a5556618385bd28c9555e19c84f70aae0f2481f88171032206c28d8ce920ca473c3628764aaab151c1bf864f218f0f2481f88190a36431aaa9c7150f3955461da91faaa9f0e943e5931b99d2200c9d65001874a552c1e4870320020b4c15d931b27a140063818fab2002448aa54c54729515536375865f0f05524667490852921) (q (ReplayFast.packedGroup 6 0x4cd22fbd5e30bed4e5e2d68239285d42660bc9396906b13cc41a90cd22ae1c6c884483f8a9642623c2c74b0a9659143c087850dba463441f556d908a4214ab656b589e243e2b59c20d00415ac6a8c90acad5f0c7c89b568b8a020cfc2a5839928da1b8cb459696aa33546443656ad877a46aab55c3792d495aa632e839ca43713bc90d520b81a6060c6c940e58aae100c06980e52415057e2ab8849109e217c3f0815ead4f0d246b756a586524412b51c74320d95a86233879cad3f1c3c93650998e961c3ca9890990ef55a763879636ad37116443656998ce61e32b4bc77f0e6e1ce42eb916ea0db0c9c83656959eda3b141108f16a11b0cc4278908d07915a4e2a596918cba5a3e3a883950f015a362a48ffd2a395a2e37396898b6a1cdab43c70f0f352cbe2b98579165d3cce2ed8fe68c83124c24a852d0a5e1902756c42f07ed3a9e10986649c570af41608e2a8aeb1fc470087fb0ae93a5e316820a9c7b47dc1df4df18d363a0a6c7cd8f1c7a36426c7c26f04d2363a434c22110d1023e0088009011d37b61208bf89ba7374c74b8ded05a20adc6f84dd39ba63ab476182c11d4d3ab615c82d31d59374e6e98dd7057637726f6ce971bda0afc7024e9785aa0b3c15e8f32844b0044004808a843b3a5c10e823b044a34c2b42c033006e38325f4c02b17d201f2b41c3270281442627a9108ad030eec06d5057a0ae127ab3fc12120ae1ae2b3ed67d05920af4798567d9bfa0ac46f9567b9b9e0af472d5679acf259ec6ef82b91d5d59ee16782b71be559e67628e07057a3cd2b3bccf3083a3d92b3ac409086d59ce1738f9a8e5716dc39586f4ace310f4235566f8026005c0704f938d3a1a7c7c9566d8e0645925f4cbe9033d45962779164acd722040dc85bb086d59a63639586ac930e341ed5647ac8e5922b33c3bd02a249947dd84df245a05cab32cef103ae07540e68f7719ea3b24b31c03d2cc316ec0dc565f892e1244098565d8e3a32723b8c7790ee144a61318f1e80e7153403991290ef554a617d9528acb7014401280eb00f93b0600480e09a6f3b0469b531988ce4c62392c6c50e4959665de93c5026e05ca22cc845210a1162aafc4f72abd571608d95c4acaf1a149595655a10a211433d956daada1e22b29c011038d594637d93310de9593e01680b4ac9b0bc4a6c564b83be50ba75aceb503ae3a22b24ce1f03ca38926eacdd505823ae2760c22d045208ac6ba4d379d8208c469b4ec19a7e08bc760564783be076c72e4e239c5636ec24d8e22a5cf40cc97356458e964282b21c3c106523e92b20c70b06310e761ce8956ac7f15343a5877aac7b385c7ae82c91db158ee0888128ac73124424a86faa56b0f04419524da56a4bfa7e9cfd30691116622d8459098649323efc0e50f162314464885f0fbe057e28a815e81cb146c28980e502bd586e436908510060ce438083a7063209a43c755eba46221b4b0d95ea80df01bc0ae4eed876206fc77656378eae1e52b1ac24129bd58ce0f481c2abf357e48d8563186860f6a6facdf51bf60b446ea562f8a9a1b84871562d8cda4b62b15c37d075a0cc41e456298c6e406ab12c3ad2c49589e307860321695896674815ca4632114674923080df1f74037884b097a116aaf5cfa10a1205629fbd3f706914ea627993a88a1f1394af5449f89ce127a21dc50f087545c61979170a79f00749e753a78e164e9a86bc4e921ad4c3e275930ea0f34f5c83c4deb864237aab11c6030e695886172961f8d6a1bea892c54109e221c4866886f20ca1d843b39609224958761d686710f19586e2868fa082b303340ac8458ac331c2c839851510b9523e80b837091570c7445550d1a1a215a2994d03f0792146c99488188f1b33a4842948f0f19585e2e286faac2b1d0c1be831d20d934de1198d36ac271c4439e561190da3e8284ad2ff212a3e82b07c76b040d58362de86faac171d441b956098ec20b1c3b356078e861d9a876d0ed0289581624b84950555563e069958ea4234844a14560389e20c9c45552119192034c90855fb8f96433467488712bf5580619588a8abef01dcafb55ff876a19cc5e9878d119257f685287df2bf73e84286815aa67f13c41d9870b267d4d3e278934eabf34b1c464505f80f6417aafbc32b028957d667480cd02b9524619f83d4a11b42342b44fb989de3ee27dbcbd309de1c04a488fb6abe717040d286648c17182caf9557b808655eaaf9c5ff0b394a562499294abe315043b355e7abce2322af7c5eb0d4152ce0cb94b2abdb1b2c8bd4fbd9f7a1d9aaf5c53d093957a63258f6ca1ff0ccc87f55e7a14a15a28e4c07923915796049862510ed578e4128884abc34ae443655df8f2a1e5c33683a100de057c2868519215a4a9c22c50e98b3a3f0c874406f8fba33a4425886d00dd47f629f91fca3a7474c43655dda6a24a9c85655dba15e425aaecc703065a44daaeac671144140060579000aba7003400e8128a9c30cbc8b89120a75b1d2c0399466a517046ca704833834213dc2ab8833145a1c049d695d508f6287c8c584751441462e8c586710872100c424928b0a26217a8ecc6bd23b14eb60d08833145a574caea48fba15212ec27d8fd89067068427b88fb0e964eb42a595d308f6287c84585eb144611d42a183eb239a288435e843908061dec3218832a75b06845128fa310da) (ReplayFast.packedGroup 6 0x492c94889f8ab8b13dc0a095c50e455d4672882611b255d3e14489faae9b4334884574b82f2422a8efc70322c6477c90e57498e060c52ba3c54922e15786af08fa2ae8b1c2cb6257438f96442293ad2752c815d063389577aada22d28d1d1a313f94b7e27486c52aed4946385878ea3474cec8d19250a1630104858812aa3471a5c2a5866723462822928c4791409491692884390ce24b7c46380ed248943868709166a00310840369000a5db1d0c9d352eba5d6217c28a92ecae5f5cbc39b52fd86624bf2b9fd04f096e5cf60be973b87820322b9cc85d10a25602943c0cd08064a1c8844b038c622c0c94f5737a7be4d927d8c74b209a152c8b3933b099a470c3538fb0884713d403c842294e329d453b85eb14e15cd61438984ae67064c0c881fea5cf05940714feb9fd64b9a323c4e707d6100c3235731803e003c094951cae5f2b4ca2d804923b90dbe1b78376ace71ad4b39572d8e2217f439e572b85ee4ffa721c54d0922504437084b70e6e40e41f185b90092574c26c87110e1a58ec2ce916f1c8538ce5b58e32ae5305d41ec526b807649aab93c3eb13f9493629f924c9ebf005400f81391ebd5c9627e873cae47077c7725721875e4f6298bc70f2d0e4c5c3cb571f87d64612097c03b025d5c7624894110dc212dc1f9877d2c763f8c259571b9c9e27e2b89c4f12bed4886a0886e10a9a501c9105381ac024e0484f5711a26e4e0497f570f85e20d2a0b8c17102de137c29b939aae1307145c181c30b1e001c43256f98b6e1bcc2c68622ade71e7c9ff877ca7db05e44e6538b9c02067a8add15b2115463e5048a0511e223b43c2500f8a9a1d2c8c74e4f82422802724c1212db9391686796829c873f8c3bd4825829a0f3c84546d18b6a1a8c33145ab80a2107403e938b0ae10b7e08180c08263086cb8981311c8a0b7c72485ab2e36386c321821305d21b440fa81f7197a4fb4725970f2de62094b9146d185d23fa4b8e413185be39242d59709082a5c6c70d821302625c4c36881b3008e00f46df813b197904c60989712904b22146df80432e2104c6b8d8e1b05be39242d59709082a1b440e5864304264fb4b7980432dee393c98385bb1c961a7c38e8571110a209401a8dbf026232f404496f8806b00d480746d18da20bd401a8dbe85bf5c6c70d82130b8e012c7e881bb2e3e39147218cbd03d638bc11882df1c8d390eb8f8e431c895c7eb8d8e1b0096084c2e381bb05d25c4e1188e469c875c6c70d82130b8e08c47238ff12e250b7e16f830b1c855c4641281308da30bd417b8dbf1c9e403c17b8e4f09360b7c1748e430da23912b84d71f197a5c6c70d864304264fb4b7982310086391cb8481b305ea0ba4b88570984265c6c70d864327da5bcc02182311c8e5bdc72785a92e3e32f40e597211fe20bd42dd85c71c96392420e869f026220a444497232e1215c2098c02b083a0fbc24c8131002e40b2b90d71b1c365c7c65e8dbf2e1e3f64724570f84265c6c70d864327da5bcc02182311c8e5bdc72785a92e4220a4444970f2e47072c0f481f71c5e392c2e7841d0d3e17d2b90c02704265c6c70d864327da5bcc02182311c8e5bdc72785a9201e107472581f72e1d5c7e32193ed2de6040cb7c571d888634825f8c10d17e15c6e1108e50ae33126c7395717ae2e386c11a8e46ae2f088c10f8e20ae2b164437d5713827636fab88cdbf2e1f04ec722570d8eea53e4334570b81622652b84c71d1c895c1e4c386c7132d5c16b828d21042a3472b82c22b0432386ab81d6fb2e0334b410c8e50adff164433456fd8162263a252cff105ee5bdc37d9651094a4f7ab7dc21301815be610993ed01825bcab7bc2f726c95bd624d80351143043435782c111415bce694821b1a411e361d6878c905716cc1f7882b033d5bc603180e0adbb5b7424f46b380961acab77c39b1bfd5bb63d784e0a003100c21c9001088d5bae058864f0891116e201845aadd310e4a5e569b8cf65a6c7d351438e1e450ab73c4e926931b143809348adcb1a6c34f8c82a5ef4bdc04b56e38a9a12dc37094110ef6012481756e1830220cab6fc3bd2b8d5b764288845257d5b6e3879264adb305ec7e351bb8a9213e4374945b2d8246eab6bc17b21155a8687983bd0eae137cb50816ea31346243b356d582ea0f6a91fc369247d5b4e39a87390ed60d12b68c039011a5b3e00880bcad9b05e48b356558e865952b65c54d0a715b2633d8e82873b3ebc1ce56c7819e1162970c4f30d8a4b82addc0cb2b755b161d591fcad87218499756c18b721cd2b5fc0b11a5154a62e29528ab7b1c3cade8fc6ad7b05443ab83bd06e536ce6d98daf083a32cab5dc7010f1d329e0158ca6aaa707145cc9552ad7316d4330505d8a8a1b1482e56b7a6e209444fd52918d7a2b8a862c6cb066a4a42093c3990dde1534ae4945b0efa1dfc09385bf0e9e0fec80ec4790cc92c1e371928296031af4575c54d21c52b8e1c990c495a3027c05e4ac785623cfa561c197032a0dda4aac95112a9029e05380e0937b407429c49bb847216b453d497d937626f44c7496f95862bac57186cf158d25564b789550d9e25f2566cacd160e2b443678b00937b1b144de54ff8ce619ec55b478587261e129fec4fd0a9a5a5a758d4ff1f2137d63a593fc911737d44458eb0abc70ee406d54db80424014a6d53358cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x163c9ce868b12f625fc23d90930cea19247c3494588fe242c2c9858f0f0e1a2c33d8177209e161c2c9847f0cc211ec1f183b1128a4e9c3a08743252a25942a483b712e20fac7ba494592b225a44b583b70c923de24a0c61508fe24f614489228c2b246c037c92b00de1854b4f893a8c2b26dc48540f388b25842037c92b00de03cc30a890b0a7e2394829895f1f4221b4674958e8c2b242c47280f32eae25ea079c90b0a7e23948e98fa080df01bc495890b01e6185449e969d0cf6250249ec90b125601bc079969d08fa24f42768569127f21b4422959c8c2b1854ae5847d2d3a24f6bab896c8c2b11f4ae5893c81e7242c336847d2b96240a037c92b1216233c74c80f3019e2514336890b0c2a1c3c93283a100de24fc9a892a727491856336890b2bd624fc4a087430c2925164a2893f2d3a5d5c4bf4945acaa5d54b4e89408f870ea45ec46158a7e10e494940f3ad8e233c2b0890b07c60f9424185030c2a10dc03688e50eba54e47d3886d10f248c43e1866d01e602c44a288f0ad8f158424354918716524274cc92b2d3e24ec29f88cf12163e844368e992d8d5d76b4f8966aeb7140c21b56558a823e84b2a886caeb323c447c838d29215d5e069867b076a01babaac3af17b1488e1d39222a2af03346c945ef8bde455aba9c38b297d5cf6347973cae87054484c4da98cf60ec46d4571b85560dda988c0d31b7125262a683e3001e007cb8d84b4928b197435545f1928a17ac2f88948928b25a42f6894492e725fc4bb931112e55cfe0fb952aae7b19d46c8571bae36429ab8ec3e3001e007c763945b2e371bbc094509382ee422c8495709864e4422b6fd6df22cd416e82d9606adc73c5c10d8f6cad875b0c3ed56df899a4f6c8e156659d8e4d9ca2d56638ac20602a24c07900ee25128dbc503068646da797c58f002a072275cc3bb2e51375675c8f2f056a0afc6ea4e998cf6242a10ed449043935566aa8e99043234e2729c2c91ca514de29b877aac8719c46ec5621863a40fa3e8c00f003e006c00a9061119e240c19384eb221201e41f587d10c4e1082680cd011cf5571e1938144aa730f8c007801f0036005483094111265549603c9044aa370f8c007801f1d8e516c37481289ebf1c3c7af550f8a9653fe3a89294a9bb1ba4a2d4f5fa4da3d7aa62c3a723b54a562af8151252952e6381932ea8ab0e5ca874eb99e5e515415982bd1d7152660fc9662a8a71394992540f89e243929e6c52f0a5213829dac1d71c81355611582151aa94cb629394529de71d447795303866a496a977c54d214d4a461c7838d0ccd492e08280c0a443196ca6251fd808e0bd40d940358b46107401a518f8a021cd26ecc40307d637628bcc5c52c41457e0b29538a22707d4b264c9f81da327a87ad64d0e69209e04e93b5104d3b060038ec0a19f34d410a8d50a08b100c1f584390842457c22b5001865e4d227e7c32f27a2433c04b4fb18e1653727a9cf5307c65042418cf7f097e47e2416c6170d5513162a98403091a150c1f5882d10ba131440a8831109640027a9c4fd24412f8e1d091da97bf0bc4a0781b695c7062c2e987ac958350846fc494f93c60edc4a781752e1252624a7c17521b6064c4f1926d076e4df44a7838b07625992557c2631ea50cb6196831f155d2afea8d917e957b07f49968206957307247e74a8b871e4df253cca0b14f22a2c4fd83b1076e4c2c06380d90e1651ec4ff4ab7837a5492545c28914f30c445018a05141626dc23b89fe936f1c2c1d891fc8623282409389b702ee413c8d1847508fe5b7c87089fb07460c4494894ff05125aec55b89b9918e212c95f431195820c4455e49b79412049c0ab973513f64fb487049b5853a281213bc7512dc5049e5048277139a26d41e080c909f205ec2a5812713722ae44db49b9a9c2578c4dc412782f6049c53c8a8a95730f04b1780c8951728144fc832108f211cc4fe928713fd29e61e080c909f2152c34b8a7911e223b450394e12606282a53cc17b024e152c1e080c90ab25cfca0886e11c8601241e8971d205e1df24dad74f136929de3a88a718dc21dfa4daca0513f60c9c504854b22ba456c2808a07136a463c8898a0a936b0d2492542779412468c827841504ee11fc4da8a7714ea29c42798703151629e42aa91a308ea462c5394a8ba09e152c8968e7a936b26d48278a06936b468c419908b0e060cbc8bc8e610fbf05344f14311a2222ae213bca0904ee459c266854b2116468c20a904f06221f7c55f89cd1412413c8d192490f96281c94c89848fbf44b48e18e7b223a29c45458d93029a032c9778e60862309dc8b384e3209e468c2a58473062252e4505431197be2f8c4e6924922421c2c452885f21c6100c35e8fab157109de8d18415209e152c4fd89b5208a459c8ad8be309c63ec43a8839315c61e04735952f0d4a1aa47398e831cf643d420e841707863984665834d05ba07bc72d8e41062209dc50587df139941164e68abf130a49241939742957f2b044dc9239157d3ec69fb96431cc126d68d18415209e41142668fb1238639ec9e68a7113f644746c980cb051226d29e6d045099a470c2a595c70e9654c488e878106a65d42896c74b22594a461448abea4975c6c0968dfca483100c33893cd2481049e0be81272e793ed67da95baa2270a241d583c1140a456c50089cd2226) (q (ReplayFast.packedGroup 6 0x443c22d4ce58b02163438886052e4a1bea670c0390142040c05d4cdf83ee5932450c75f11412f6602382ef03652c3611682331a3926de15e82c11db125fe75b82331a6925de4bb897f03ca078c672497f92ee33840f38ee492ef074c0ea81d719dd25d64ba81cd03a63ad24bac97503b65c8a4bace8903ca3a324b5c6370189259e2c1971492cb4fcc6ef4959832a002400d80a510c9254e6898d19056a34424a0c5ad286124fe66f869b0d3a39d2485c90b04d2099c683490b9a9609bc6824835857a394a38fce4104d23a0a345c3b701b24c2a2f8c4431ec90b9e1da9210824f06947e640df8fa21c0438f406f824e01bc1f189330d16246c06f86bd0d8a516c48940df8be224fc485806f05ce1a2c48d80df01a605ec481840308720f8c459845710aa213cac087e112260574763945b2e620e844bb40df921624fc481840305ce01bc27b81570aa6003c00d801501be233c04680cd00f222cc41a8b0d10bd24fe345891b024e24cc17381571216164c00d8587002a11e4491866108f6192406f88cf019a36da3e1c4e9091a154c20197388d1701bc485812705ce1f0c345890308fa13bc2b4886d108a552449147c38ac20b9c0ab890b0036005406f88cf02fe455a345c933127e568a2f8c8ff00de0b9c09389591236242c38183a5065217c43ed93d88be324cc43090cd265e5714489412785ce242c2f8812711fe578c48d97571275068668a82291a19049e0d0847f05ce055c3ae81a12d26049c23c87510a9617c447f838f21c61e04b8e86bd0c86515a2f8c1a105ce242c2f8847912061a2c23f88ce8d17100c4a08147294117c600d82e702ae005407383c100de242cb7083c102ae482a0d0c2e700de242c2f889650d16578c4a9897512be06843e188da92a71a2caf182e702ae17c403785931066005400d80df1216163c46780cd2e791a2e2f885930b1e1a2c17381571216006c00a80e728a2254a4b2c5f11216164c2c789b70be25b7a4adc4cd238517c603782e712b617c448d8941028e1c0c7d483290fb62184491829d21e2233c23d89028be317c447f495b8be22566173806f2b2223fa2f8c5930b1e578c34589231276242c33882e702ae006c00a931101fe037a173c5f105ce246a43ac0cf1b4917c64728151003600542f8897f10e92546362911690eb259c47f45f197b2259c485806f11ca256c4b584df02a2250423d93db215651442f8896512be21344ac45f182a21c642cb8587076e21d437985f112a23a022f8c7192a7a0e2ca5f85f11ced2f6623f88e502a2259c00d801511fe25fe070909892cf25fc23f896692ff23944bf890b12d6164c2c789b78d16514474142f39d8e0bcca2d497f91ca256c4bdc4df24d925ae0bb897b12cf0a1c467495b91ca006c00a895b077a43cc906817701c1256e47281511282157c03787192a7e138c27c896b12f643647d6896512b6259c1d0900092f705e447f496b80de1c64472855f2a7e15b4037871911ca157ca9f84f909fe138c0a8894112163eb41d0896b074224ec194800f003e006c00a934920c125ae2a989710e0625ac4bf848d0cf6100c42f88c52d751f4642488c524810b9e47282e70fa125b6381885c85cf25b40ba82e70ac2120a4b9d0a705f612d24b6c3b70036005498580e1076e4c2c063806f0e3221d454590db24da01bc2778561121625cc2b4886d0cf6116243ad0d9099e0edc1f1801f128a25a41c5897a85cf01bc38c83b705ce1af443a817521b2133c5ec896d136d2f661db815112a20e2c9be49518b2e007c4a88751071e42ea4dbc94509f625a243ac2e70d7a01bc27783e310ea13ec25c90a7023614ec90090ac90eb0b9c007801f00360054830806f09de233c2b48871219a0f8c29e832f25d247fc474849b029a3d42173c06f0e3221d44a284fb05ce25a24bdc96d12ee12d488f901707a525de1c582f307a525b61c583e30972429c88f82db07a50b9e03784fb076e054427783e312ee0b9c4b684b485cf0e2c08d82e706e21d5c7d8893a92ef13ec27783e3214e25b629d933692d30f8c007801f0252550c25c4875922621d403747d18fa223924aec86d210a1c0491149458a9a53fa3e8c7d1127601bc48588ff0e025b123e8c757252a14ec1de815100de13bc485926d0f32137c3368173018e577230ac38f0ef905661d5905c80df01bc472892b0c2a14042ac87d102b225147af8966928b056449590531275056630a81590ad625124a3d44900f6235a468d44911a1251600d8945002a01bc06f8787121619ec485894712a7034c6c849478b26163c34a49458c2a25143c3890b0b26163c0bd847f0d165b220acc159128b1f4447f415992561854a8d891312561854b6c890b119e13ac06681590ce2248c23c9525120505662a1890b0872033430a892b02b248c49a88147107a214442789410fc224cc0ae94bd0d720e84bac49418ab20f9c249854b24b11f4648580d3078224ac30a85010ab23d7c00a858f003601bc073890b0b261a541df8da9127501be037891b128a2504495890b128e546c3e88922928f25144a0829d119d1f4623c87d0928b250430a88ff003600540709742928301bc495890b0b26163c00a8941128a25741db905302ea25dc34a81c90cf60ec4776894706863d341e983210716254a4a2c9452eba05dc82785870b2611fc330890b07c6) (ReplayFast.packedGroup 6 0xc6c0c68c27032a02bc18182130af60c1c12d85770bc20c6c17e818d184e0ab41b08bed29422f9c1868bf297db1fa440887df04ca18a462947df981a18a61e383828af70e441814579976a110c5d8430386360634613863d032a48b42bc8357060621ec0d1831b18ca08ac5bc826717cd15e60c68c270c7a0654183887b03463194104c22b045e2fba0d1c49509264c4a0c6c0af0922082410c81a306362fb40c6825118c2463c1e380c8831b15ec31485e117da068c0c68197041202bc24a849305ca15e43ef4c6583fe25d44f14c15872227ea5f6c18d03460c6c2bd849104c2097c31485e106a22fb45c58c671fce110c6a58c6497db42dc1a88b8a94f74aac6394869898e0c6c269873b03ca59744f947fd89224aaa3efc2190a420c6c297849109a6131c500877f193a1ce450486c5140d068e0c681a3189e0b6460141a3831a15ec10c809b041202bc1568491033200bc3fe8c6917da068c5d582dd0fbe2eec2d88a7a834700bc0cc81970432026c10480af055a124462782dd182a4a4c3ef964f0f7a380443481a30b6232423efc29d05361f7cb5b4c15833208240578491191230540a682892d6d3a5eaaa81a30b62321a5f6cbed031931a60cc818d041202bc1288bed85ae313a3fec18d17da097c3fe4bed97da06642bd8209015e09446348219140931a63528c9497db00bc10c809b055a16b40d193db0fc51ff616b87fc965f00bc0168ba48ffb0d4462047f383fe1fc6103805d23d518a612e8c1e831b063461d457d989a126c621457b84c632620c6c2090a6214bc150818d06f20dd22bcc1b125ea095a2bbc49509264be22bac6430c6231a22b9c1eb16fd082e0eb8bf6831b15cc0c6820b0aea5124174825d181915d612e8be6841715cc10c809b055a0664017820b021a15dc5d5418d8ae6086404d82ad031a15d45d58bed005a04341054575831a086404d82ad0aee00b4086820b04c22de4247826317fd082e5978575041515de10c809b055a2eb45d282ed005e2eec2d881a30fc615dc9f4418d8ae606345d582e9175906362b98219013608240c680af005a04342bc87ff0ffa1fcc131820b0af61e9c0278629038607a46254579821a00b410c809b031a0ab45f882a30afa15e410587f10f423a5c0f481a5035630fcb7b8c4c9d2f013c0e14801964a0ba45934629832614c42968493092e178424781c7015a4a922b9c2a10432026c0c682ad063615cc2bb87e329422004016810d0c522fc4151857d0af20c2c10587f10f42013c8f594848c5306343ff87fd0fe63a5c10586290af609743d3804f183e31a624a8493032617840e3859d035a0c0c2de8bfa900320042b94bdb8bc21672400c30b174e123c3f7c26116e915de3f787f9041609842bc825d054604345ba848f174d15ce131821901360ab45dc8c5d021a15cc5ff94a10fc61fbc3fc820b0af20a8a2b9c21901361254249819105ee325c5f888010ffa219c3f98e9704162f6c64686290ae615dc12e825f0b82092c2ce8c1918d2176c1e68c8313f6079438e82890be5528601781db033552166068c1d05ee2f9aa34c13b28a1515e2218b30a8a3110c623544984ba302aa23c5310a5e0dd258ac0c9162949069208c3ea867098c61353f381da2dda9f4c26317714f6e3f78e96a7b3110c64a53798616305a9a4ceb50e7a1be299bc491092e55f2997c4151fad30a60f78c288beb169c0e885cf0be94c460818254a5471a9c9b552938baa4a4a097c491092e0bac0975295892a12442db87310df14a4e24a84930b6a4bd2944c6310d1d49c602880ef00f94966020965ea3ff1dd48ff4ac98922125c56452578072124c24b809d2b5d2ca65d7813b165149065d6813b164d48c626394e89aeb085c6ba5211842608c410d8d531fe2343a784d5b326f208647844d3f9a7e08ac11982191d3d34fe6988d3f042a356a698c21b045a34c2905c22b04662fea900cfd92a52429a563c2cb158d47fe2de9638a233005400d80dc9c0b3ca41398efe9bbb222c1a88dd49baf139c88c44658ab6134423285389117222c6ee94331bae0b2c70251d39bd233ac09d8f0a9bbb222ca1982c3058e37728e7c415205d47262a5941e86cf0d9ca23518f87b65574b5b518b822604aa7dec5690a823ef2867d0cf0456086474a515f82a24a8a8abc3f725ae5b02843c54109de421c92151138d8a56024afc07919f52356889895f05162352889c289050e236a1f7c41d07dd443e04e80f908c65bc24ddc02f1375438601681228e4b13a439250bb89ea47226d4c5451b51426627b91fe928f072c4a350938a8e5ba282ec0a522bd40060ab96629f9b16bcb7a46478a86191a7d8c4f525113e1e29f92e882e30eec0b8482b806e20aa7bcc4f92d193dd6115964a90a714fc4294abb84822aea7afc17921c13d36387918e97e30b045f846d18c621b42653c06d194d3bb607c93e88e571ac439541438eba050a346c68d00dd3b9623a806e9d6b00f48894c21849a308231fc0ab0c7d3a6623b806e9d1b0a1c13e89fa9d133f9c2c5901a8877155c8e743e187c210ea227d60f089d3a063ab94689cef15548c54e538646552a041c007010537fe0fd94849b5313a49384d9189ee495a447c4f1111d352ea9a95329a3313a4af64d1389e20502688c3392bad34362a58dfe99df1524ab4478985ea011c094445b8f12))) (q (ReplayFast.packedGroup 6 0x72c0c68c2709221f7c1058b19041210cc1868bf48fbf3ba440047bf85fa307a2b9c26f16f1013e0ca84950926013a186c44317f61aa431b824520050bf617e830d0bb615cc2bbc1cb16d515ce2b981df03ba2cb22b9cb1903ce2fda186c1cb03890bf618685730aee0634613830d078a072c17e8b27047a3f44a2b8b2a85fb15dc0c68c27061a0f1417e81cb03c61ea411e82e91fa251a462147a998b21ff42218c548aef0634613830d05fa072c01a8577032a594c3d48b351fce09bc58747a98926125c01e8bb68af331fc3af8c868aef0f140e581e303ce15dc117802d05ca0bc46158c45031e043479987fd170a15e46214577845e00b42bb8c4d190e0b6479987fd18722e6c63d818f021a15e604c805120160f7485f45778a4214bc1bc87830aee3ccc3fe85790c535144621457989220b642bc8c3518621d7c5cf4579805a063c0868579093616bc4508c948af308bc63a8b8f0ebe0264028900b126242fa2bbc491188a31fc16c875f18663f3453d43c5832a125424986370b821672186c2fd039600d40c68c27092217242ed830d03c6079c6228c8305b20bc41748c33190e315c0c786af045e0f141208fd11402126c63943c598ae321c29785210f0631fc34d862b0ebe16a4328893111190c362ed82fd039600d40c68c270a5e14841868b35165a07944008b2506f208bc16c82f116462ce40c786af078a090459887830ebe24c47f743c589223f44500849b16550c360e5818d184e160401e81b70926125c0ca805d2d650bf601a818d184e0654249849717720bf41e285db1766079c589803d00ba0084052830c878b063461382fd006a2ee40e585731626079c5d98f33061b09bc5ba42fd832a12542498491174a077c0ee8bb31626176c2198579009f18dc8a84035977e06346138035009e48b41c88c60809f00d4027818d184e065491680af0722096c9498213091e307c10582ad05fa1d741c4880f1c0250e4601420b839a082a17ec2fd009e0634613922d015e0e4412d86a52a010bf60c68c27032a48b402780af0722096c24a8493244206662318fc4806b013c01a8379045e1f7c0cc81cb05fa2de45bd81dd0bc22dfc58742fd809e2cbc0c68c27015e0ab404c80ed20161ef470082fd04b621ec5f389bb182d0bf60e5819525260bf42bb85e117ce077c60942fd855a3a5c5cc8be683331f7c1178379009e2cbc0c68c270c7a065405782ad092a124c0cc900b0f7a1efc700881128722f9c2f0887b0b3a096c2de8383060a0f0c1b08bf283330de431e8195055a12542498b7916f6066c2f0887b0fd2167412d88110b7a0e0c18283c306c22e2a01ac7df05fa013c5978199031a309c0578391042618f40ca82ad092a124c61f8bef181a096c2f092930b3a15dc62b8e970b7e317c3f58c55105200d40e281ef164d0bf60278b2f0332063461382fd078a0ab418682d705da21ec60e8c0917ce08ac5af430d90f6302a17ec04f165e06640c68c27189e065424882fd039a07540eb8bf716324a4c181c43317f6110c5fa42fd855a2fb416b82ed04ce2de45c08b9b0456066c3f187f917e1013e0cc818d184e18f40ca862905fa0b6417882e90aea0c0c6168c5f175a315c60681d717da00b40ca863d0c52315c2498491092e029491681af00422fc402780590ffe200441487b701e200d403e932f18a90c0e18185310a420bf417482f105b2063461381950c7a18a4297849509260c343d48bb31776075c5d7922d048206940d88bb50f061a7c3af8aab212e2e841e7816515511ea617482f105b21ea43efc26717391ea60ca863d0c520ab42978521245a09040d28783193a15ec6198c3503ae50ea2bdc22f092204345f887ff0ff21ea440590e10712126c3af92ab18e90c3611782fd0aea063461382f105b20ab460e8ba718120c349168241182e2fc43af87e6861b08bc186457583d22e62186c02d183a30245bd8bf120161f043ff430385fa0ba416c85310a5e0dc217ec18d184e066417e8c3f047a48b443d8b8504ce302a17ec19905fa31040c68c2709220de411783c3060627ec06483d28607065431e8495092606c42ce85e104ca302a17ec18d184e065431e86290332311424a8493092e0bf40d281b1035e16742f08c0b03ae099c5c280a50042016459280f1130603fc5e642fd86a618f40ca8495092648b45c2836104ce0c0460585c517b506660c68c270c7a0c6c17e81990606084c1178233245a0c34108835306c2004462c8b890aea099c606430d831a309c1818213245a15ec1864629892a124c2ea85bb0b390f1643d8c0c861b21ec60f430385fa06346138303047a0d5c43d818d184e0d4c1c589fb078a303c1858c2e86070bf40c68c270c7a065424a8493060617842ce81ad17310c0e17e818d184e18f40ca849509260c0c2ce81ad036216ec18689e286070bf40c68c27032a0ab424984970baa0c341818c0d174e304c3ef83c7005a204c40887c10fee402c5bd80a5245a09040d78c1700421a7c02c829f01e22c72181c2fd031a309c181922d04ca099c1858b8b06c22e02181c18d184e06541568493092e06bc1068021060601641328b2906c20c2c5d4813b16450c0e5f6862910261f04132830306c22cfa5f6c26717112ebe1338b74967f0c2c1338b808af709941338b8a861b074c0f28c1286072ebc59f8b8a85fb) (q (ReplayFast.packedGroup 6 0x4a2606d63b0a7130262fe904697ff040405d4bfb84663ada5fbd63d17ee0b2c1668dde97ef37f416a8eba97eb16ec7f84bf38b8a4c1a5f6cf0b042a086c10c8ebb1eb210946b74be7807a06ca5edcde7045a37425e6cbcd045a08cc6504bcd99ae08ac6544bc59af608b469c4bb9a7e208b41158d86976f16049174bb38a9213e424885591ffa023423684311d8e2ebe400963b27051e961dc83d68f370bc49ff461fa0a60ee430f87a50e2a1e6a5d4c3b91cdd2e9665c81d11975256e4ad9166973f05441b94b97802e3b7a5c5c983139627dc84189f4935f16347ff49ab935619244d74b8586da46041b94b81a0a60d2a5bdc2ad00c2024a5bcc2d322f52dde3ab9466883f107c45d4b5f868202248df4b3f82ee413a59ac3a726a92cbe92a91450d4120c684290a510612cb686694d302364262594c2b1056a3b62593c12d23160bfa592c211262a055429c4325864a2a4a591c4d326312c7623381729633140c3879196962b0d0c3b58736961f516c8da8ad295fb0ef48af4abb80b2118c07e8aa895570b94a6c4aa9814a0382549c327065e2a4a550c5a703c2334a53dc00707fd26ee2c08bc493671b5435d499d8e6a1cf41a09638929b06541b08c5a914304c46948e4d043e389a446c4fd09c121fe2e0824b1fe121ee28c851b2312112a378c6f1215121ae2758afc90d34eec0964813800e49a2408cebb05663aba400c00924651f9e27e87e68fef0f940378e9922321a1423547e78b561b9439a47df89d6418a3dfcf4f07a23d823d4c1211445174e19a81210d9637ea2d5c5b90b6e429a2bdc1811cd515e6387850122aa16dc39e45738566381a219c5df08250c36ae9967885fb0bf400981c885fb04a400381c88413018c9d9418d891e3baa0c5c47b02f9013e2e09208806b0e8c7b0402d809e00d4156818b005a2cbc10482fd0a5e134c3ca819b0fd61f043f4881118c2402c5ce838307820f0c5f08c6f02ca0efa027c18b005a2cbc10482fd006a06346138433061a013c12283930ccd013e1228c99177e0ab40cd87e90f8e12440278357191230ec9d1810d082a55e44b58c7d193a126c091404f8c02013a186c433006a00b410482fd192a0c341568491191232649d18443082a31f41fb83f9242e1604003920e8867062c1049584861b124464a844318fa0c0e2dc8eac85fb00b46014209845600b40c68c272416084c01a8bff2c5215ca016c035031a309c17e802d034a0824117860706063172104c02d034a0bf401a818d184e082462e87a9060758a41378b88841300b40d28531015e082401a818d184e14b424884d109a6135418183c50bce0704b1481eb03d2103421983c7019205ac9f981090f7e2672181c209006a0c0cb729488860700b40d28209006a1aac502402d86060bf4104818b006a0634613802d13c609041868c7f2dca15e2186c0350316082417e8303031a309c01689e3048215e434f9488805b13442698213045e181c7e88bad18ba315c2e083c518aa00b434e81b70bce00f47448b27171203c42d5430385fa082401a818d184e1344269830d0606084c2e9860686070c34104818b006a063461389e304820c0ca4485798d5627c2181c18d184e062c18689e30482148417e852f09220c0c18d82f10f0627b44fa84430e0636a2181c18b061a278c0d8818d184e090417e82090af61c6424884950de60c0c4f689f50d8a15e44348c4c8af7148429782fd031a309c0c5830d13c609043c0430d85fa0c3430381a5035614841048035031a309c0ca82ad0a5e124c24b87df014a21fc0108059040a0b64178878314121f9c3d487f7176a30d42bd8c908fef1d7c1348c1c8fcf3174646875f192d1f7e01a832f086607a43ef8c1904ce2e5a3efc26904de2dea3dfc10913662dda303c22f04663162219cc4b04de2e12186c1a505fa082401a818d184e134426983c50bce07a46278491061a08bc630430d864e27ec06483da8607315c61f871d18bd0bf6104818d184e08f417b82e905fa10cc18186370b820c32181c30318fd10ce17e84c704120bdc26982e90e760634613823d031600d424884d108663f44550857d0ba717041e281b710d6179a2becbb51922126c63a443385fa0ba40c68c2706ae10cc5da8c35188e0c2c60b81eb02762cc2219c1ad031a309c11e8637061b0e4c334430399221c7462342fd89224aac11984c704120bdc26982e90e7606346138357047a062c01a844305fa31e46398c3118f6310c31585cb0b42063c357871d129a218a17ec4430d3631e2104c2090ffa4f6463e42098d52063461383c50bb60bf410482e505e2307c627830b18750bf60c68c2715760e4c630420b981a09a462e4209831a309c1e285db1bda090431b818b032a12542498491045e278c0fb876b0c0e3f5c1048ba720362eba104c4911402281c2be813b06722c520c5c035031a309c26884d305fa1efc0ea818b04120f1412085e717f22cf2104c7bf039a300a0c5c7bf03aa0734248818b04160c0c58c418b8f7e074c01a818b04d2312a0c5c30d04121efc01a82d905e214843fe852f06f21e0c64a818b04d2325a0c5c18b0ebe16a4498844318f230c42e9869b0c561abc7f6430d8f7e075c0ea81d3031a309c40087a9047a0ba45fc8c4484131efc0e9822f046608249058c5905d2311a104c22f04261efc0ea81cd03a6) (ReplayFast.packedGroup 6 0x1bbc0648b992ba1039600286a901ca041408183db06ca105c6378453ad2a4dcc10b82311d3d105e072810507b61aa423b806f1ff20534300854d0f02505c8b7436583ee2faa072c6a90efa11dc037847d000a31fc07283db0e620d940fb970e86cb1df41ed8ff906ca053431189e30bb657421b2c77d0e623fe42a686ef0f020d2c1868c9681cb1aa40028c7f078234e40644005878235d4002836501ca0e3c0bd877d1296153406484531ff2105c69b8fe11de60f3c1cc856728da185c0da44539aea03941e0836512961534064838f020a1aac69b8477020e323220bc0e51aea492a1ccc399045e08c46b543999ad208cc7a340e586ca105c1cc95e315161df4377847f000a039220bc3df08fe0d940028d75071e252c3be851f0a4215340a693f713de5bcc39887331aba547c6708c6887bf0e3c1ed436586ca105c1c783d502f600146ba845309221534a3583de88a71aa43298d75082e0e3c1ea82110012114c00b812b06c21d440ba8011027202ac05280a902f6196474c8005032a143c0dd83010ee61b8caba923108ee173408382048b9b17942f18567170e27640698a3e8acf0cbc52a450f820e2af2229c38f18d635d41e080c90ca6084400486591bf5105e6ba86530cb200141e08c6b04220e3c3a880110012005c0548d4b02f60f3c1b890170efe15340a680c9038606dc4f784170d5234f220bc41703ae351c1158e8a882f08a411781d71a5d0f861528ffa87bf252c3298751071e0f3c1b08c6b04222d6c0048801155a58d46f54365871e352a002cd75071e375c0ba850f06ca1af432995e30cb2190c27883c10a7e105c06483e1000a42b402bc86d19d25c8423b8a46800b190c27883b30e164f4c02b80051499015e9e9853f0ca61964278819500ae244c86591991d2e417c75689ed01670d0c39b40578e160ecc3218005891a14fc2a890ad263a21b443785190a3605240a58ce9210a217440a844b02ba1e441ef84450166015c2e8845307d611dc482800487c314fc35e95e3032a23944f089d707c22774865919913a6417c4e58343252d0f86246870b11c214fc27885510d920cbc04b86c1233621b4437887110ba205443090cd22c6477c84c85cd07c2126c222441796020d961b2853f25ed0d9628795e30c86375c0ba84f10aa2374423e836513ba28dc531853f0e1642b4436886f19d2205483985150a32217420b844486cb0e3c6eb81750a1e37442f4847d0ca6578c32c864309e2065429f84770ace42b4037863f087221bc8658815088a39341ea873d0e6e0d943a88dda9c9b13c48568871219a3d4c18d833f0ac6050420e95c113a63a5c9878a0e9ba30654278838f1bae143c23e84770ace18fc35486532bc605d42a8856910da393474b84031ba233a44eb961914a13a5e51b8f531461393683d8647146e283c6bdc33f24f1159e5218a2f1ea614fc2b38a3c8a1f375c1c784f11aea06543be86bd08fa11dc08281071af601bc69b8c8d0d5617a47268e970e9e1e0429d854d215a21bc43885f910c2518c756850f07d63a945174ead9462293482f861713d93a9683d8647146e51b45074e978efa17140ca859d0c023a569a281b69c9b164436e934526c932363be8fe10c7a578c3be85c51de608441e78009191a06da6ebc38f1aea352c3be83db08fa375c05082110b06162c3a7863d0f021aac2a686229baf11f43be86bd07b606546bd8d3705e25bcc0fb8eb50d5648b40844d7b89e227f42b4885310e228044308f532609352e1eb83db1aea194c10880ab08fa375c0a6833d0a9a352c3b68d7a98d32c346344dfb836e502a6edc7732461375e1088c6b079e004400480a5012204226e8c7511aea1534a358d7b042136a6300859c96b708440048b2529be2d6a6bdc0090152200491895cc8c47053439886229aeb065432e839b26fa5a4caf1968f041e14ec2a680e50cba0e6c3be86bd1aea294483d8a1d28da298c381847d08ee28ec3e18a469aeb0e6c32e877d0d7a4bdc6ba89dd13ae5aa48ba89ce9aeb1df41d986bd25ee1c2c278855108ee42b4037886d19d24214839815d0a2a146c42e87910cda114c3558c091485039652c89d914920ec438584eb08fa11dc51980e5147d3576a7186aa9ab7150c6eb4d538a9a1d3436d877e9a97200400b80090a9a4eec62084fb205d34e62a6894b871e510a186c197061a252a66bc00d003a04aca594ca9995235dc10c8f14995308bc10b8d5c992f18048b74c8d8c7a321e35395410d29320e10c82171af131fe63f8c83043235d2641cc7f1e2208bc6ad4c7f846208cc10d8d5298cb109463294de9857005c6154c7989225b2a637d59913c531a64f18e412ba2075c86e8e7a98cf3fa40d98c65807a042262ec22d1e45316e6198ea298af3a941168f2c98a70fac2244c4b8262312c627c1311c99312e10a8e26961b2c34713822b1a51312601e8bf926ca1cda622c54d23a25cdc9774c418a9a12ea61dc2190436345a61cd4df1e1130deb9b90a69867085410d8ed4985f08541158d5e9837511460d4c2d84be3b22615c00b0185306e74a821b1d6d2ff65ed821b1bb52d365fe8c1b16992b06116942129de2b02408d67d1022377a60ec22d1ac60ac46b54c1b845a30dc1588c4897fb306c60e823317f930761588239186d30661168e12982f02848164c139a8a08647514c0f8076)))) (q (q (ReplayFast.packedGroup 6 0x11e421d4ebd931e10ec51892e527313ade065843b299611cc3368a3d25fe10e49304b8188fe10ea463ca4b2596275c5278a4b087605ec5c08a5120d2231c425954908ea28f2756cea515793aae16c82529d4b001cb674b8187720f5c1ec838b029a2e026aec17b28b134e6387940d1f9510ee21d838f149213c469c83b71516263c7d18871219a57dc74f89ec9a7310ecaf18a511a72292221dca4f0a9e2924278843b19a2357221dca4f149213c44eb8569267e10ec5288a1320a64d1c5264e9f829a0f5274ec38d26f93a6e29185330efd3a5eafb92fb2c013a2e39b870d0df539de45a90852aa139362ea873c9bf73ed48f04deb9006580237ec0d30df915962b295ba9bb74104ab04dd78b76171439d4dd1a8163676635850e9b2b0b1416987aa8f3b1c3c3ce4b95840a2e54100443b90e243344368ce9121a13c4156933f14a2414c5268703065e4f4490e83af087535d6381832f0e4d35a60ba94be9abb43945284d4b87460c52670c3a709e20f24670906c9a8f0e8c7a74d3daa3215a269cd33f13ad34461c6966699e30ed4b4c4ce18a164b424bdc97b21e533463ab86cc96471af491446cd82a2157c1de926d16463eea361c3ad0e8658ac36186cd0662205c40c881b20de40fc674878d20ca433425f87090292052c0ae960721da05043158051004e4792580cc831601333e12d82512b72541264bc63f06cd32362798e7699073f644b94c6f8e861c2c1d990751186231483288050ec21d9cb04939e98d319c43a185470c9210e4ab6883d116a55922f7c4f500f617ba5adc35f06ba2ca631f853896034f7c90094d911f511960da85bb27fe1cd2053c6751099019603284d10a7211940534ac780865982555c191032a114c12988ec95370cbc7d24a99a08e1df254bc3511021076e0ed89748d1705d434548f39a223e92322cc2b0c8920363a8891321c51fd63fa8229045635da3facec3045e350a3e2c49126a64062311c62300fe08b4563462385620ad49fa45058a0a3cc475782cb1e8901fe69982331d55001603f80050736197412b80b90efa4cb49b087512d1e0dd42a68aab020a54da2b9c623055e15ca311cf35058a37ca03fc38f00fd159e74282d51b9d14165948ebb057e3d72220c8f30f89105e32c9411219601248cc902e861b2e0c5b58108810b39fc69684431ce501fe03f80850086045c99a81b7067a04141ed4117a9be4d943be40e598420cf4212408580fe040c282800500fe105c04282671b2a03dc70d408581ca001403f8085022e3a742828417199e079c22986590882190c057847f08fa11dc352810507b60f5c18d83a106191416072807f010a045c20b8217020a3882220c415251e110410b8ebd083a040c66844419d3610740818cce882f0394002807f010a045c10a8229020a391a186ca99152e10e429f844b107a200c18c96410dfe470c54d429f80a6173c9ca411793c6045c0ef81dd020633e208bced103ce040c66d408581ca02140a68d53067a018403f90b32cf230ac15540858f220f6a03fc0e5000a01fc9b88117082e354c14f85052a1a159c19e8061061a200486986eb09522524042876d276e188c355810f0bc2059e3a38200810b01fc0029371022e039420b8d530a0a54342b380612682434c2548949067a2004186854d09221e04329847722d611045d78539000e002c0428201206604e40ba816707ad188e3b693b70d56177c2ee93cc8acf039403f800526e2141420b829f28d60d2a282c3db0f22278c23e9191065b159c76881e719b50a7e31191b2822f1414002807f26e2039420b8d5328d60a7c08b879129020cb44f14791820e081a08bc3cf1fa659e415581172c150a7e03f800526e2039414f841728d6354c2a685050ca60f6c1eb8fd32cf211f41558363002e002c3a895cd08ee11049184417878203241ed814d082d1416002807f26e203941e084b7019258c420bc9e3070f38b40ef8e7a853f001403f937101ca0f043be86ab053e1b84a3680c92c622e64634429f8efa34e41e080c907b6053420b407f800a14147f0807f265a238203fc5050b8a01fc0dd800f0f2206440728653053e0f6c0a681e90d4a354c622859d099613342f3429f81ca14142e2807f037600f43c880071fc2072c002869701d21d741b683cf040a47ac07f83c10d820a7c3fa880d070e06ae6d282611e2609bc6ce407f8a0a17147f087910322039400283c1067a06ac37786dd07b6032463f86530eda2c04102807f06ea3a648024b019e5e16740e0900506e914163be8505009611f481745058efa0014282952305c6011ca35812b022223863a883748a0b1e4423e877d03220394620814d07b61cdc0bd81750a0a2c047978b5b000e070447094de96b700140e485e308ee1d44871851f0a42149c7f58375022a04e2580c77d0f2206440728205010a537c1808e9907b603ec00282a50e8e438c291852701591e46b799335036e001c0e180e52de64cd40db8047007a3f441e0879113c625dc1788c4101924ed473d4aad843208bc78749138a4e0dd2470c301054e45aa3c8c0050d83320c78b822f1abd188e19f830d1ea517462e88ef104be3b722e8c25d04ca3c620edc5d10ace07cc0ed81cd1dcd174675d81e303a6336c0f98e908b9b159c75d81e319b5159e0ee81db19e1143ea6882172ac5105e1e0834b13c6) (q (ReplayFast.packedGroup 6 0x1c2ca4f54698c9e3fcaa33c0bd01422e52a25c6a92895515e1348eeaa8a35754516544bacee3da2a24c54b27b95116145828913112c163488f6f15f719cc9f84af795ee1a447b786730cea2bea57bcaf7160a1a4433d8f6ea87757d483553db84c63c5a4d0d3db1342033c53e542193e65b9c4fa4875a84221d213ac2751e2d50e64c189eb250e27a2a10c0e31b4a4ff606580d3131921d64ea898101c621d29fac9d307d6275a9f9ca5b0ce2290a9f8ca5f0cea291a9f4c3eb1475063612e826104c606329edc989019a28829ecca03132203040588d78a73f4aac7b28443273e3db29e8ca290d8a288a9e5c6670c9a3db29dac5472c0d4eb633989988c9b1934502864f14b91936324864d06214e8eac48a56a73f39f42e08f17283e4e661318f6e9a57342c692849b1a550bd617b82f511f52ff66dd822d1b952f6e5fe821517b54e560988e668473399c11c8e20a71b084c90484f90a92422c23f8105265d4a7601c929ca70712bc7f147df8e861f7a9b9c1d51d212fee1158bfaa65f084c99753518b0a5bfa9a0c12910214cbe69b93712b723f5298ec64f1b0d4c667a594cd1ec14c4e38591b110125aba984c2c1059a0c52547c17b289510162488404938309846d249a9951e26a403d89c0951f01e403b8a8ea60b19cc33d8adaa4eb3f0c93a52f9821e4eea97bc67b019e51e297ac2a125df1c0c6a54b1d8abe2c7296fc1a504014b4634e8ed6a0cf06a4833418d9ede06346d252cb8e06522a952d3cb10214a860de81fe8d270e5432e8692a533084c10a82191c424c24691527988863db283dc3952d1e4f5c7d74ff989d21b1483d4abb82ee25ea306c75724da3fac7e683bd02a23fe4389867d091e2aec306520fa41e1f7293ac8cb06e549a627c9746a4c313e42a490a7161e3f642dc8200906f0f2441b955e9ef349ac7bc525589f215249a980bd100233ba174c2e903653d1e1d992749e671d44799432587820c92698c2331a610fbe2d283ee982f1d5c7a34b918486305a550c02915411d663ac8b9093671c344d9496b848a25aa922c2e529cd417607d905ca487018cb194f758b4e3dd2511c0df144548ce02291dca45f1a0433e868500de1672911d2b30cfa1a04b2b806f208d431637093fc97bf0cf4a6142e985d22f7a7f9c54525bd3e7e92c8ff2894b17142524caf8b7a5c3264fc121218920be65780ef193d144e2a484f904b6094c05095a4880b3e7cad24055a0fa144c38083a70f1e0ce42aa84f70502488c33c82692c82201c40187d3105e229490e8055291a557c20d85a30809483e4259460a41703b465a5133867244ca904d1d12cc948062a48cd0a3c319ec4dc9222a37f0544b5042eb85d646fa8efc5ab0c3946fe1768ad281e719ec07951b3a6a64f7c12a519782a21d5c1de8ac3128a4eb26d4cda5172b098478b474786923d3a153c3bd0eae05445618e9907223fe457e820d041e0a9415387470c1b2b0c5ca860d1b51425e1de8d46882f1b8420b46098e1e182436b90972d3946467e1836f0b39437ea0886e107c6105e27e913d0a9a437c25b84170ea201ca579c2b31cb52bbe57992bf15dd463ea0883e3096e1b842a684fd0e1e46ac959874b2c7e1f9c39a877f0c6241341a889b32ba61672304c4fd0dca182439a50d3a1a658928c5c6852d3945361b6914d06e509de25b971d25ba09da8c4d66f1f65460634292b0a28b45149a85175808212e28a0c3a7222102564a28094a0df41bc1e484bf2281457e33d89b92851454624895b91fc909deae980ab896e1b842a684910abe05443a882770efe1dec1ca8fe3082e12ca04ac75102a20e4c638855f0a9a054424887510a7212dca0880490dc213f41c990bf257604948178fe32b72432c2ce80950c06008439d80ab05b623828a2d2a71f4144d61388eea87e30fc425c504589ce4112571cae30fd914762a9851ca1ab149c86a50ed8e221c3491042398472348a870c20f04ad434e137878ca17f1d4438682a7136533861938ce0a16b14bc2989134a13f064c0c881fca0f7461c250507387222822834c39527193c5678a91e6a0cf160430694f2a0c712643ae86cf298d39a69368feb0e2a3f12731cdc51cc6126c7345041830e25ea7dacfb52155400e8e1865722293ffe03594869ff30e44b5e4feb877a3eea7e6d26d1f6b0ef426f920c9e8f0ef479ac15106ed023e01c808f01793cce9968c709e63094c56382569e5f094c7a482569e33034caef47f787ce1fda78ac68500dd3c4e8338f7e9e2350342a586df0ef53c3e85a92b09de7033c9504eef8b221a3a233c54f08cd1f3e19387cf2d053ba63ae9693062125b635e84f72ac114462a984f72532100c3e588450a2225b276fc67b28ee490a6fdc3b51bf5062e0c5933a8d9b1d442a586cc889f0944107844e9db30a846a5483b82ae05f40a147d58bde01ec3ea883a9d870e8475ec38d07a93ade30b81a529e52e060df8eee91071924637443b9106094a06fc43b01be4e745288b8108f228c47af8a4f0e8611cc9d38a3c9703292c21d80df273a2944ba180c70e160ec4a3d8a3d08ea4b2a463c7010c921d0c2a3924481bf10ec46380df000a263cb49827d1401037e52592cb0876231c2a5817b08f611d4b6c9167146228f452684e30bd6578c8718a510d7a037a463c9d7118e2e044c78eb714a2427c3ee884b1d7a) (ReplayFast.packedGroup 6 0x168402c8cf30ac23d844448f688b5b10bc7ec45a18b4216b45428cf28b5b16842d68d791eda08cc43a85f1082a110c7b2842f1ed2079c2fac5f520ba36922f8c5ad1af217c47b648759af200947b682331d8a07749cb86998fd61f0489a8da50beb03fc73545a18b4233cc2d68d790bea096ca1592791ec917d62d08cf30b5a35e47b6823300b215844c280ed088652146d28f650916120c87d92148b4316b46bc8f6d0466009407889850886522c12b8f65082a10bc7b4869f0b42079c14f899320ba3bac2378da500c62aa22d6c5ad10ea16b4a118da50072519a2d6c5ad08af23dc0218f1708ae270405e45ad960a33cc7b68ec5045a07744a087ed10ce1fac3db802900b215840608253014202f402285ad1ede1a647b4869f2cee17d49388eeb221e369234cc6a72546122c6d2841524e116b6679822d03ba25043f688670b5a09a41378eeb1b4a3fdc7b496770d3102fe01c8103251e40a405f8f17138302744e0528f8ac2040c1238f1704c63dbc352936b13814726352929ea1cf3b142d38cf300a207740148f652cee49c45f487b90a1e219ca209035a06a3dba13ac5b50d52199494f863704ea3dba443c5a703ba00a43f587ed0f6e219c93894411b4a221c7b748899d8a169c67981dd0052122c3528f6f0bba3d94b3b9441110a22243f287b7033e49c4109850f2c5236927b0cec50b6a1aa487382131ec1439e9198f650b661584354848b082a077401494310fd61edc9388da5110e3dbc1318c6b1e2d1a6634c943ea0bb0094394d1350e5249c2818c7b7016a406e000807c91833c5c4608da501fa3f5644393989183099c1318eeb11823dba631cc631e2d36a67ba81df0fd61fb43e08867201651046d28f6f01fa221e352936a8f6b079c44387b5288201f49388f6f00a6369485b8eea98c7097477582610bb607b47f38da4962335e407880311d8a502c0ee819f17d21fac0008b1083e73b140cf8f75039a3da40f98eea95ef35e401880590ac23b14a058af70fd61f04805941d1b492bde0cf8f75039607347b48eeb0b6a439a542c1071cd523060f58a84904f079c1318f170c6e10742d29441110a22243f287b71eea596c7628da50482406a2eec5bf251d0166631805888af09846d280f71cd5063614289ee80b3115c02c847d08ae209c02c8471147e294c57b82890cea28947b7818d20a23c5c2ee8fc488af35e44138a3308ae23046d48a030d82502c119803d1fb23db4b1a8f650c6e17041f5866928d629226d4c05901fa3694a4586a504de3dba460c457104e016407e84811b4a294c144826104de289478b90311edd115e4138a331af236a422b8a03281608cc7ec944b1ed9115e6d48d7919e6209c51980592916190c32e8a570a8e11dc35486a5147e3da47b784390806107413788c108ad36a6413848114a60a245128da91ede532c3398a58904f016423f882690eb04047354827904e016423a80fd1b4a21d45ca482780b211ec4138c631af13d8633286370a1d318e02c8b05820a39aa43ac26704de3bac8d68f6e904f02bc41393cb0eba152c3a8877f0f020c442de8fd50d81209ea668cf3004a01640748213015e209c07f908b29160904abc8ec51eca07740cf87eb0f8202d40008be907d6292c1448a22904f016423a8c6118c63694084856b192e09ac7b04059904e4f6402c8d7910ea508c01c8da5017a08345ca487580b235e443a8827132233cc0778da5013a02f40038079146611bc070405990ea209c4c880f101da33cc6d28059160a52142378f6d15521a949cc8f16960b209c4c880ed1b4a39ac0788cf310ea4f64a4586a51ede4f6c136d05d04da3d8243ac82713220a2c5294827904e21d40608d79160a2614360940b046600f47b696351cfa18dc2e0866908f24b34a3594b2960b21d40608d79104e03b47358da50ada15ac02c8b0508f203040469277007a3ff47b2940b2e4e2802582d3cb0eba02c4188487590ea11e441394bf10ea47249cf4875a90247244c994a108da21d4b5e8b04a90347244c994c72942083c73e9481288a0a142a5854913065404b5c814d29e5472641391c908f252fc8e48473104e02bc0768da500b22aa478b82570d4a4e628e4d48d104e4724a5fd6d11af1472641380ed1b4a016473594bf0119209e6798827018235e407889850d82502c1198f6d1cfa11e44c58fd92895209e67991c91af2209c23c94c2a99b063478b54c79eda19244cb854b2d1d530e67991c91af2530c4c98827290251141428549130654dc0bc846d10e95236735856b2901209ea468473104e36946308c6304c209ac7358f171ec215ac64b4827a91a11cc413548d890a5234a61c0ef1cd6369404e80bd297f528c0bc94bd850e0a2c51354b39eca4eb64c583eb131d472667980f1239211e49cfd48b08e61a9443a8f6f1fd652228e4ccf301e202bc4c99445050a4eb44c194b32902152c2a4939f029a096c1038613239152ce07894a1890a52364c99445275a36a623190311b514eb67b794cb275940c62318da504ce09ac7758f610bc20ee4818548b815e3db42f8825aa913263433d8998a90f260c03c89e88be33f642f85485888610c47b2548188da21d46688691160a3dbc520867b14bd51ee4c98079146944d604c80eb016944c689a8da4898b139c26246c38d8640ec898962aa8f30f243c68816a8ef))) (q (ReplayFast.packedGroup 6 0x1d0c3628765117a208488993030192468a981c0b12605485e07480c1062202c490b84792727199c3268d86a42f485c51c537f8806525a810ca2b1446150c8c39020a607193c6c58d8729ee0312975c64d25d5489e1f5807901d227ec0589217244e4b0c67b521780f20fac65692171b01243614a8a26827b516c56983e9023604f42104843850e28a41438379121a210c81c8a2c90870a1c51680e90722030414389fb121a1d741bc864f01624ed46c388bd0cce210c84984731441243614380e9260628ac5068395066a27ec060890ca6070a1c1c98a2aa5d7199cab349118522281a486c0b12d4d19be9758a2313ae284c528890d122219ba975c5450d8a4c0c50e81591419487e13d8a06906f0ce43818836a1831c2c860921ea13b1c3c2808f4d05da1cf2211d287213a108a42cc321250d04f642c813ca1cf289cb518a5e916713ac2468a27148228d48738a5e8e370e3450345538806154c27b80cd250e108c459871b25d54daea288a26a4f349e4526534d874a569a9a2c4f91ffa016e02d808ca6570efc1bb405f8ab21244904835f1a7d016e02d805f1f9130e661c90cea59b056413d8a00a0b7416c83f52a3872a0c421f6ca1b14ca0cc41f6529fadfa280273bce770ec94a7650e812d0ba54a6e3ef8c69131d49e693c8a60a51f0c8c4e7527994321f7c5314e5986462872715ce2b1cb20b5470e506394322984090906299c7516c10381fd085e176c6715267940e0a544ca5215ae821c128f2ca2d08ea19249da874314425144abb51b58c92151c4e786c70e06463627b9392a2670ca43ae83910c9a0de48998547074a431a899c39122630a4c4e651178e060c62837c39114152ca6490891d142e19bc4ed493185260a744c2492d85320a744c148199416199c06096be8f1b261c637899886bf0d7c59447098d8e48a2337c3ad0cdd1c1632493b48cdf1b0c2869620897f0a2452d43ed875a24c4496949f207e0f2425f87050e12143428c851b0292052c40b8819103641bc674961d0f1a2054866815d148a19bc0a28051004e11b48f283ed147143fe1c98a1714be524c4ed50398e0240e450650f58a865c7a873c4030aaa1c2c933907ea0bb1d0c38094a721fd40e63638d910a8e4d3281ac379205244cc818c27b141540a619c8a652536277a810d113143d400e27b8a2127a219ec19791169fef26644cb8159131d3f76531867b14853f56109929e8f2f16042c5866887df00ac1f74753892a1d4c3cb855d06cd1aee8b786bb1f5d3dbe27e86d70e6935de31b8d769ecb0044995445d88ba18fa085c5b50c6e065430b85fd2196042c2ce909b0eb12fbe5f7822b16b135de3a88b249ae31d4463c4d159a2a35c424d8d769ec346348e14f178b7a5a22691d7171a453bae32f90029b8b1ac4a5b4da98e661df26d2c213042133ce35385d50331122e20a848a811f10d4081808e98c7016c7ee4c5f807a5362612d1af09c1308e44086ef255506d60da81b30b064d125d6c5bb113d2e562d0902096231b649174b05838a070c2c08007036d2bde2e785a70be64dfca174adf838607140088c24958b169c0f08c2315412236248888c955353dc5db8694950b06fc4fa49c180f228ea4a0d5cb14852306ab88a2691134e1c52540bfa88a02fa443c0110012024243ac6d72071209ea1c89ca8f731ee4143828113051ee64f3828313111ed69e88a2a8d3343d439e45f599ca1cda2f8cae7158a4e1c56f45a18abe5bb2240c1211b89115e342806f0d0219f488a894d16ed0fee94e820685bf00b45ac426d98be315424d8bac833710541fd40bf93260a1c5134059833602fc01e85a10b8201648e481b704da3dba02cc19b017e168402c856104822302136c1eb28ad07ce12682de817f3b140cd85a100b2158405f8d79281600bc0f98415086a3da42d38da883e73b1402c819b0b4202fc6bc802f281641247b281f315ee1fac35287c11ede402c6d282631e2e09b4735427580522c84550419b99e609d46bc819b0b42115c20a84811ed2079c2f8847d1cfa1b042fa45f199e6066c13a8d7901e2115c2408f6903ce10542d085c10be226148e486c11ede18dc41386691eca4aaca3591d08be3168402c85610426090482e8f171faa3692240c5a10d5239f4631445799e609d46bc80f1004a16840cd85c11fb23d9422b8f692cee16943da87bd090247244138f6e8903084c12080b501363c5a22bc5a100b215843548e7d09023c5c1318f6f0e7e118c0f6913084eb115c0cdccf30be2066c20a80e91d8a077401485a104ea35e4a058b111eca10bc7b485a71eea1ed43f587bd206109d676281dd005203e46d292710f661ee43f2886704ea3da42d38aa12882084c81a850e84eb3b140ee923304ea3d94109819e833717c46798ec50052168443a8d792816066c7b486991ee9066e2d085f110ea502c6bc8cf31d8a077401485b50d521a64a17819f033616c47b282ad1ee255e481791b5284a002c155967890eb03a46798ec503ba177407c8f651b4a014443a8f692cee439c1098be890eb09d41238b948be333cc76285a100b215842f88d79281603c44c28887082a2c447b28415085e21d2443c0590a7e16843218561131613b4856848b10de1aa432e881520ca3da44cb841d2b3517c667985a100b2030410985f1082a3b142b08f6110eb3da44438aa08be3) (q (ReplayFast.packedGroup 6 0x457423a8107093e28b44f08a3b14be291c27a8929143a0bd4198841f0faa050452889f70f961b84587926110060e943f381bd0dfe0c6224fc277029e0fb423a8501167e152c8ae847b116e287c9b58a2109ea4afc42388490bf243341c98a0d1262127c0a08a230636390a45bc14f07da09dc23a8501167e152c8ae847b06f20c9c1d5906b0756492445b495f82423832494c14f25ba0fb245bc9db13a644444ea43ed87da28b445b828914bd22de23f827687db0fb413b8379145611fc8f28a2691670cac03d960125f6051242ac64d1cfd0fb61bc827710aa22cc1f6915b2d46286c527841f08fa28e2459c3792d460e4413d831087db2b3c1f6485584ee11ec0bb847f211611d442a8475051222cc52542f5823612dcae0427784ee22dc4c4892905e924c608d84b70f5124a63ae8395121a0c4245bc27705ea22dc4c98395126109de0a782f5209e05f423c89291312287c1ca8277244e288a494c14f05ea413c0be8479116e262c0a78473131a0e4c13b8987131e0484a4496dc916f22dc17a4925816232b245bc75d072a0a44188435f8a8e0d7a20fc4f5083d2086175881b8dd25cba3e6d0f5230a288c1f494dc8e37482c656451d81624c7217ac2f5133228b414e8a5f05ea28b428e8a1d066226645328479270e270451d910914a21f2c7bc9255108a11cc6568a4701da518228ec2f5145a266428e829d14bd147617a8a2d133229941938479147644243e6881520ca4b2483742f5829e14042ac837905ea2624515851d141a1f7c511908b0a9205f40a8871b144e45443248c69144211b450f8f7912bd1c6e1bc8a2b141a1f7c51189890aaa11e42398a1f1ef2288427a80791676100c860451d85ea28ac4c4851d0722030497589fa8a3b0de41c887430a8e262406089fb0162193c5b7887b2c0e11cc45a851d14410fb652e83ed13bd0bd61bc82f50512439c52e42f586f20bd41bc8479064e0e9c83683c90e86206cba68a388d8701dca43466fad46282217ad6a3132d0566a888ce2829f0de438d82f5029e05621d6c40319a905664ca8a63075a056220fc54302420fac8d392fc875b152c23d8a19083e422c23f847502ee4fcc4ee83ad2dae28a21d6c331075a51e220fca3714322934096812107d6383496b957924dd056653085471432298c0ac847b2dae28dc526835f87d6139c36791870939056653085471432298c4948925145249e4361908b02ee27720a7c14f071e053c17a871b06f20564b6b8999130e5c1c4cb85470e0240ec45b8d9082b3107c0a782f50e360de406f86f702b219bc1af8a648cdf11ec06f870110424e5a20fc2f5029e05e4845974321b24fdc0b4415986f226644c387df132d053e17a871b06f2053c0ac841f0eba11ec337915b08ea32345168b2914bd32368ad87011942287c5138c8d144132863ae90ff16530e5414983108ed328349c78a228cdf19bc50e938f14a119be380866f141a491c511466f8e020ce4a4f89cf13a644bc4eb441f86f21c6c17a814f02b21da433784f90a9211fc23d8b29145a287452f8a3b1cb2107cabf4b2986f240e4567c28916510d7e567937a82b326044cc8989130e0eb438083332939053e17a871b06f20d7c23d817721161c0c0a78a1d14a239648978a3a829f11ec0bb908b029e32840ac93d1204105660bb908b02b1053e0bb9167099e053c2a5908b02a21d4491894fb21fa18d43bd4ca1943628ac51c8a65149e0ccca3f435f933226244c3835f132e151c27b905c86bf26244c389990e0215642a59247131e13e40a88751072a10144c28c4506be2726144899286bf13e43a889c90922152c2ac847908e62c3c1af87751a7d0bd61c582f50722213690f8a2885eb0e2c17a48218782288c36284e90a8e40ec45a88bd210a208424e955127e90bd665082f51f62422c0be847508f611fc7fb936b144e28844268a1e9fef0e443ae903499430bd41bc83930ed340a451542f58e363fdc84584f90a920bd4175817702f2262419c8ebb07260e44650924b130a35bc327821f1eb21da47854ff787163ec20acc47508f61c040ac8a3123c228f27d8c3790e363ec43ae8ff708ea0e4480190311459400e96690029fef3fdc4c44fb18716328638d8393145629945e2c99708f611d423f8855947229148a08a5c908735545e28769ab72452238dc8430e36422c1c7817910aa29844ee9303071a286407480c1140e4824b85876908f211cc51b8f79148601e47d892870592328242ac843071a2152463c9d5118e278242ac0e910861c6c84580c1260621541c783d102f2152427c939308f211cc9cc864f0162361cadc8caf161d4e664e689ff0aa627f29c9c0e90182193433393931eb202c419a89f890ab0e3c50d833521160e3c1e88549092203a42ac838d0182482418890cf06ba0d7c14a847314b91da63ae93928ecb373cb8c8e848e374e642a3876510860de406f8a630e864c0c50c86cf0d72215445d87690c9e1c6a9ccc8430eca0e3c53053038716210a3b2c843071e210c06f876526061bdc53286c526f704b4ae08e16a607210c074839714ca030450586c526053fe651c807921ea39de2398a448ecb210c06f870110860de42a1876507164e5c3a186c51ced1d962a1870110860de43b293970d8a3fe49bd81790242273a9cbd24714351d962a183c101d20de41cb80c1242e) (ReplayFast.packedGroup 6 0x9dc2a3811f109a0b5c5108a2327a2053a08fc0cd06f20e4413b884d05ae288451193d12e4213ac19783af0fb21f6c82c85f910c24334402811f093a518c90e95d9222e169414f42d7875209ec50086c5106d09de51580ed84f6282206bc0cd02ae0e2c0be40cd87260334845805f01ae1c3c7e3909d0a4a1e5433686a701da11ec23a827701d7275c4ef89db13a637644ea40d7819a422c02f80eb01ae11ec4bd89d713be27744ed95ad13a50a5673984431cfd03ae066908b08e611e413b89d713be27744ea89d327ea13a488992e110a2215c422862728c21084075847f130109de4bd805e82d3394412e8e40829f1c0c3e140cd8726053c0bb88e311ca05ec02f81690a024274066839113a244c44ed4169829e05dc4ef817b13a227740b4913313b505a60a7817b02ee274419c915b13ae0e444ef837928d227320a7c39301db017c3ab83910182035c84e969f25621b444ef89cd0a3a260206bc3910182017c1c580d701da26244fd89d1145202c4b338cd1065e305c2a482d705c24f446b640ed8722030406b837901da27344c089dd0c9e02c41948ff31ade0bac4eb40ed8722030402f966719a2305c2a482d705c203b4488899481db0ca46b78f5d0d8a4a7a06bc39100be0e2c530899713be2824515966701620ca460b82d71add03368c1904b05da0b5c857405f80be033413b8a650a8e035c84580df093e287436780ed14764fa46ad88571082053c4cc847f08ea297c8d08a46829f09dc06b908b01be017c0668a65093e287436780ed1476356c42b884127d25bac42340ed84ee0e3402f847b133211e40b440d780be09dc06b89e102f6266424f8a1d029e28ec42c8a4708e603b20b4ca5f052a282a0a7c27700be05ec4cc847901db297c14a8846819b0e3c13b405f80be053c13b8379019a03b40b4908b209e037c21184c506be053c13b805f019a03b40b48379209e108c84580df07d60cfc1cb87d50cce19347c444c5a116037c827899708ea291438584c48847262c51c8a3508ea1d0c3829741145d0d7e211847506be119650b96431421108e1af898682d303b406680d704ee0e3c0bd89971302264c24f85470f1903b60a78277019a11fc076908b209e037c4cb838b270e261a076c14f04ee033406b847f1302017c1c783d1079a265c24f8987270e037c92a838d0a9211fc4c38501130a48241d98321108608ac75940cd819a053c13b80ed02d1033613b814f01da422c06f80e900be1404239842308ca0334517807907d6216c508833f072e1f5406089ff01623492232c14f04ee017c076908b01be11cc8278928884709dc06b805f01da422c06f847313a6275403c846481db0a2c07684e704ee0e3c074805f28f6127c50b885b01be3de492a838d0cce28149048bcc81db139c13b80e900be053c28080ed093e03342118f7924aa11cc5178079124a0e344ff442381be108c03c885b098311cc508442388e628ba066c5470e8615541bc80cd09821f3428a882109ea108c20186ff245520861c689fc8f9b02c432785470e8621ec26040ed81ae212413b80d700be139c2a389d300f213d43e680e901da3de492a838d124a2732076c9d309ea01e406f904501da43d23e6c14f04ee035c4e983c1072e208406480b10f9a212623989d489cf09dc1c7805f1092139c52e484984ee0e3c51c80d713be212450d88591ced21260a78277147213d41cb88210622037c0588ff88f1b19243c644e7871a0a54188405f84ee053c23c805f02d3413c1c6929110a9017e23681690e8611e423d837900be263490a899280bf05a43a1854704ee139c02f8c69071a0a544ff405f829e20842a4847904ee11ec06b89db148213041c69291028e030402f8a0489cf05a413b838f08f211ec1e0838d0182199c28e80c882d309dc1c7847908f629744cb838f052a0e3450440d781ae09dc0bc814f2116037c0b484e708f611d423f88199476291c52f93f11bb1139e0a7827701ae05a40bc908b01be26642738a5f0c9220642368a3b1382212450e95c10642415a424c14f04ee035c0bc908b01be4fa44cc85012d9a0cfc1cb87d50182282c33380b11afd20660a7827701ae05a44cc84e714be19240bc908b01be13ac523843910322874ae086cf240e02c4423c38d141520660a7827701ae05a4280899909ce297c32496cd02f20e5c40c44e782f2422c06f847308f2291c51d89c108cb033c82241698a025b3453240d7893e09dc0bc908b025a127c273847500de09dc23d814f02f23f1c2938525211614041c6974321b2436c1db80f901fa455c56180d702d201341a184648d874ec484944e784ee0e34273884904ee053c0bc908b01be1404b6680c10cce193442390db07d6455c7c444e79092127c2aa827702f2053c84580df091a1404b6684730d86261c4cb898d13161ae4201870b09ce47b2361c277071a1b0a494c555091a567c51c8a4509d601e438593908d8709dc24f814f02f2422c280847310925b341bc9743076e031c1ec834301be485c3ef86c3141e41145084849893e09dc0a785012d9a0de423c846d1092261c4cb898d2536264a424c277071a212245bca5d270e285a424c277029e05e423c84150a025b3406092eb2345211e51c898b0a3a27f23ead2d7228e1cda24fc38b04ed0fb6195917c84ef053c280827707da152c59f904f08f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfa1cfc38b073d20363a689b28fb30e2c8ff47cd80be59123e2c38b1fd11f0e1c58b32889f5454227478d871646e23b4d65f175d1d8e31e894c80ab0a2402a475b87162cb2093c38b024d0a7e0ec829e8e8f0e2c633436f8eb60dba382c4c713391b469088d308d870e2caac407b80f65192337c55f237d191e29f9144815725140554627819e3b7a310c5011e2115e61e0883a80cb135c0324543871e20321c9cce51e550e465c181c3026e48321c5c39300f7017c03d838b14ad01ee1c8838b00f629921c8c391093b0de46704391893a0e2e1c5805f00f60e4452c438b87161d0c1c8805f06f241b451243918a8601ec2bc8391206115e603d8543071628b22a1c3910a860de413d866e8a8715041bc8391071627ec327960707621302273cc2f1825130645a88311179127e27290e481db0604737407b81da01ec13d84c0875b0d0437391ca81db0eb403d83912db60e84076837909e23dfc43c881f21450fc61939104875b0fc424f8391140d01ee1c5807a85db1504789407b875a28ac278805f0af206042a184e71efe21c4866862113ce0cac0a28e6100f60bb458c8a1e8c4315e42788f7f10de41944368ce90a820de44e88a27072227ec32587670a3644022bcd69f0a870fc460a4515879a312a273c38b075a0e2c51584f1072227ec1f8837909ce1af436c86e711fa3dfc43790650ec6192c513922f2d39139e1c889fb07e24a0c13f8a268983017c273449f80be130438c849f09cf0e4450144c18e32127c2609072898b568c43c881f2d551306ad18879103e5aac38c838b093e30520a1d00102850fc61f88a61093f0e2c1f8849f072e017c1af89de893f127c1f88287132d127e1f8849d871628aa1f8c39707e20e2c211c05f06f228a452a960313b9108602f8180880728940a189d8872f05443ab83bd072d0fc613d83f10716017c1af875713a20ef40a88397acb20e5a1f8c3f10716017c0c389892b4621b467492ff12f627421f8c38b075b017c5124397877a084cb3385d086bf055cb7042f7826239fa149c2191e4509de27d83f082bf35bc1198f58823f5a7c0be40cd95623d6202fc0cd00be1d5c08f815f02f65b5c13b854b073600144ad904f08ea2c0c3bd90fd0d1e16049b44277823e057cb6b80cd00be1d5c13b85010e1e11fcb6d92b1079611d42bc91550e7a1bec8268eee84ef5b5c37b80df08f604b49fb82770ba60c8483142779432286c50786c50e0656b43e184c1142d057e08f80cd00be1d5c0af847b05264ac4336847504ee28344988a1f14425b748c78a2284ef057c13d82768527017c17b811f02be152c23d912d019a0d241498a29141a0cbc5138a1f072e17ac09687a91bed0a4e066811f02be0bdc1a48277064e0d7c1cb829314b64e3c5254397872a09dc2a5805f0eae156424884f9188a1f1423a8b5b219d0d7e1498a1685ef11fc08f415f823e033402f875706f20e7c23f815f0a025b6c9588d3906aa0d4c17b835f075a0e5c19091f114450eb62808397051222221cbc5590922152423d84750c7246cc5d795cc86bf283417cc289142d0bde51582eb85122972170c28913b5057e23f8abb02be0b8417582f7097e28a217bd593144e52543b4926911750bae5158a610752394cb5242e19432283450b8a1b06524d320afc9df13ba4a3c8da89da829f277c9c389d6823f017c08f814f02be0e34148d053140d057e08f8277029e033402f815f052226544c489872db60d444e4898113120e9428088cd119e450c35e86091132263a148c0bf029e017c3ab847305224ff41438a2914421c3c931429180be0334148815fad3e33447d28a1914c215248f88a4c829f047c0a7815f0eba0e6c188415f819a017c0a7939d0e32047c1c683b913f20c44363832302be199c3268f951eb21bdc1e8908a82bf273423993fd01c6535a0a7c11f019a017c13b815f132e26244c383290e32564c1d1814f130109de3ae92a282bf02fc066837908e609dc14880cb05c2288438183af08f2287c279840302be4b92170c329075250ec52294a914210a4614389d084ef017c4bd856b19a1053e1de8746823f017c0a78277023e084c829926714b509de066805f029e047c10980c106f24144af186ff0c9a09dc4cb89872e0e151c191918c84ef017c10995e325d5053e08f8277029e262213bc11f121a053c08fc11f00be11cc13b90532bc6532c4ca8a4314c219b406786c284ef017c08f847300de084c066839f04ee0a4451488fd107d09de239806f119a20fc4ca411f8e32017c2398213019a047c9ce83b92bc6038c13e8981132e5c1c9fe864f075e369c6578daa823f017c13d8473042603341cf89891442152c23c84390e06033c6688a1f243227442798403075e057a066c3930199035e1f58543075903361c880d721160b8423d811f00be033484e85e908ea3f1c29292b12b7a41342808d390c9a0d4c34785830c420d048aa86bd05ee0be4175827714450bae23a8e5f020634fc8d1864713fd03361c580cd01ae0b8408f82eb1066469452d42eb94564ad4530411f8716035c175811f05c30b841c580be85d7017c7e3909d0a4a1a9c95842e188e6035c066815705af4ff4a4d414f85260a444c940d7829e035c0bd839104ee289c13f89fa84ef0a2413d8a04829f11fc06b411f819a055c8ad80e908e61a5c06683790722) (q (ReplayFast.packedGroup 6 0xebc5c0427790f609dc0a988a994b2295c65d89ee90f72df40a9831b10f6503c4fa88a9100e1f4cb898e9d132d335e142899290f72df413b8a6502a627dc1c684f1076e3dfc43890cd2e2621ec4cc4cd594ca4cfc4ef4b7d96fa09dc0a9831b13de276452b8b3b14b12df613b8153071a0c6c5be833f191b222464689e11976277a646cc8d267e2992646cb3b143a06fc1d7934f263257f415c880706252df613b8153191a27dc5be89f2991b09dc6468c48997758041d88809255d32be9898a52991b32344ee89e1194358041d88805118a47ea646c541267e298c7d091392bb131265308a6527a6277a59dc74320ea1c2c4628805226d22264fb933f13951f5e4cb8e9714c91c2638087d688cf2df44fb445794c626544ee870b2e2109de0a9838d07721d5c82987090b562cec0a88afd13e63a74b2c834b05ba0b6c16c846708ae09dc44444678772499459d81510eae3f3426987990aba119a609c2ef05e20b6488f90a89677054c384905318262cec48689f29827414c5e6c153069524361428a5a8b57006c2d5482583ae32ea2d5c0110012005c2d5470987721d5c2ae88250e1205443cc9265121a3f325d9c1bf062d2e167118a6b83be077466249c1939e5c444c34825871a0ee482981530e122bf41a582dd05b60b644129265099a12e422b96bd041a0fd2444c38d10ee2dec27d83f5097120961c688888e13414c0a9834b167620944ed8709050a29aa412c15307721d5caa983b924ca1c543ab8799075e3bc42e88267033236b2384c9cb13be1504a374277a0a60ee413b862482cf0e341eb4153871a053419e80610922059c2ac84f90a925b5c41287090ea25c747af81528e13059c412814d2dae018419e8343071a4efc1b6820f17665d2c384892994c62774530908313291c26b6b854909f22e1423c847324aa3de407187091252538438d807913a51c26532899913821c225c2cb8513322e561458a5e970b45c4a7088c5163b46c44ed4929a9c226020b3c14d09220d0c1c6831b179a05441db81670a9a578c3a896ef06e2304c35e91af163a1efc5c28a631252296a5c2c703289d1efe52c892914a5059e5e6834302ce1efc5318a61281e29523dfcbcd02ce018418d87bf14b2295c27b8c488faf56d46c847bf863601845e681670e0613bc1db868b268e29941d88fb90f7e2de435b468b871a449a0b3c3b7067a05341c6875715fa5af4106820f19a2059c34581752736133438994730fae54340d483f5170a12e20b3c75702cd1a2e0a6838d15fa1d5cb5e820d076e4f5c2af8491067a43cc86d930b20f21a2c26784dd235e165ca728b95034e0fd48ba825a979b0d0c5e695e3188a2f340a6854d0ea25bbcaf1831b0e06323452c8a5309ee438c8ca91b0991b05342a6831b0e064434a274c6789f645c4adf4bcd80c20d0c5e68c45063630bc4ec89df13c213c4624c3b12695311653189dd267e2952617cc2f267e4d1c5324c2f94b248ec52b4bcd86862f344ee8bcd13b2018418d89df182b1c0cb344bcd86862f3452a834300c20e34278831b14c24d3c7bf83af10da4c646748803057205741338312979b1d5c1dc8061071a0c6c5e684f714ae1c0c1d79203114a33a4401831505420dc40a39100979b0e3427783af2bfa4c6444788ad16f12ece27c89690a920e349eb8757179a49946e28c1522291ade84c90bd2245059e0b381708d171d5c83c868b0d6d054e5e68d532d1e41ec8a6865704822ecc1b8967902a6204c607936d27664d5c1004bb389f215642489017235e004c81993571766080260ac5492dae56e42894c1395d605325e6d3bd1ff64eea5d7d5a5199d2e1688f93b9284e083400580bd087616f45994b6f910254a4a6c84b50016509c88f43f596de0fd40228b3296df02f421d85bf16651a3688c868c95a32b448a84b5b837e0ebc7784b3b87160ee43ab87f72aa64994a6593d707c20f5c26f84db0e2a1c4c917817f244206c412d80f702023ffa30fccc319921d7c66345aba7ae536a13bc4fb067e0cf41c5861f0b0216ac13b82db223d09de30f902304ed2cce128825b041e1982596c2e31fb212e2594ce1d0566387a176c4f105d9228e4518dfd058e381a1f0c38b07c12c0e067969a81e7033c07942ff832e064417f443b8876096a57bd3eb1cb52b3e2128f490ef92b0e38891a89567332c0788d2c82e30eec9cd87990d0a4624a398170949b0b446ef49c99aea06f442a49b3a52e185ca7985c503763124003899d839251324adc20d170905c660b8d1115f9059e1dd96db02ea04d4b4087571d323ae4942939b02e242e41a593f70e2603549e293bb279e52dc3958166929b1af42a6916c92530ec49b14301860a55ac180492586820c1a488c74b220d2436269846691772e645c686aa834306843fa8229093634ea38ecd831ade1c746c5445787160edc9eb875715fa5af4a5d90511f760b7416d84cd08ae12e432d8277156522261dd887b82ea0f5a43ad23715791e364388861065e458c2f4878c90b7074457b45f58c0a17d2382c4d30e091b4611986d090b30e2c80a485787163e7a42ac32f222d213602f938c804b009489a48498716335a423c38b1ad1210e1c58cae9083017c1ed483f871647a241dc70d1edd20de386887490630e2c99a482180be3432182c38b06090c061c58300860f0e2c18342ff8716) (ReplayFast.packedGroup 6 0xbd60bd904e828358bc06f8a8b000a578c0a0830c83bb059c0aa8065000a054c1c6834b09120bc40ee854b02f611ec23a83d722ce18942638c9704a2040c17a41dd82aa01940a9834b02ce1bbc35e831b1516037c00295e303b90bd65358cb903ce38920eec86b03ba29645298abf14a9077629f8fa710da4094204416782aa019400295e302a6059c1e790e30a76152c2a680df05ea0cfc0ee85ab2ba22204233c12d0ec90c3650a89d9195e296217ac155071a059c871854d0a961df41e783b700ca578c0a9834b04ee0bd416c82410a850bd606f95d116d62e340e1830d25a62f1c5c241dd871a1df41868ce5048e150a0b3c15502ce438c2a680df00ca05ec00295e302a60c6c233907703ba27bc0a0c4e50ad213ac4368871210a43340a0812105ea46c450b41dd82a60e340aa816721c6447c032846720ee33942a6812d0efa4ee412080df0a7605d418d81dd0242496c5268e0688cf0e340aa81670efa438c9dc8241223e153403295e302f605d40a9834b05b609dc06f8107039a2e340e1800716862e04305440993ba296c6788a6284ef22244f741dd96b6273a032c065067e12240aa875102a60c6c13b854b21c6441c36e82dd05e207741e7933b16f65664a438cca83bb5a4c7af95e30d1a152c87186bd0ea20e341b8907b028e14c40ee83d701be10242b6951e881357940e6846d08121a44a9385e70dfe243469884e90e4640ac8a7427780ca0cfc0aa87512bc6054c1c6827708ce0b7499c845688cf0554834815504ee054c35c43f585de23ea13bc06502a609dc17883f5079e5744232cb6b2b310fd6032827705ba05543a8838d06e24f041eb427782aa41a413b43e19b7a075c6e441dd939627cc4fb91e313e107360e681dd26e501960aa875102a60e34032865d2dde41a41fa800b202e447c1db838d02a60554032865d20d20fd4007800b000e3cbc10787512dde14847998a672d260f8454c87310e661cb409c8ac30d56138422f848287c30e340a9815500ca197483483f529465a4caf183e108af27cc23389ee87eb593421d43e182aa1d4403296ef071a1974834854d07c2447c1e781531e5e08341fa96932bc60c6c22b8465105e2cdc4c044658e062b3c7cc8e5513810fd69ac8c5f26e90f8680b89c5001610ea032c1550ea2578c0a9827708ca0fd40a88f5f07c21a2c03243e187ea05545e6838d076e1d440a883710abe09dc0a987170e661cb41f047179ebe1ae6af190e30d1714ec2d5c9f713e257e44f7446584ee05543a895e302a60e341fa8151076e5d0c9068fb306960dc426e962f235e0aac06f8e9b135e11ac4c189f713de2c0c4f543f582aa09dc0a9834b2c5e037c1fa83cf209e27bc27289cb249a260a1fac27702a60554b1780df2bc60e341eb817f0a96438c35e89cb13ee4c3c4f243e1ac0a309213bc28319ad0896274895082ab055413b81790d15055613b8153071a05540bd87a5044a0f847e3833f08fe14ec4fb89cb13ea279444189f087c35b5c06f831b0b5508961c6827702aa05ec3d296d701be089419f847f08ea11ec1f089df14ca286c9898a5c87c320641f086b91bd621421f0c465141d089613b8155071a05ec3d28153063608944ef8a8514ca29841d98855100a23148d8954e844b5b5c06f8225167632844ee422594c62784aec8803114a52e20aac15302aa414c5c5815304ee15640aa833f0a020f84829831b044a11e404983f501be1c9438b43f582a60e341fa472589d647c43eb4717930e273c9c08a1c844b054c13b822502aa0cfc280838d079e414c18d87250e2e037a392c95b0a922ebc4408b6f214d1c5e69d8d3087eb152458087170a250f860e28b8d2a3e160438896390e69055613b8225079e054c1c6831b06960f840aa83f514de344c06f84f90a920bcc60984790a26024c2ee872519ea03c46be4725935a26c4a70899a8e2f1aa443b460b99fe33dc24d8cb6839b336c0e68ce682ab0f84112815306960c6c0aa80df07ea16ae5378d1287eb0f84141871682ab0f3c13b8559071a13e42a482f318260fd4289815522a10f8611283cf24ca1c4c38a86ff04ee054c1a5875707c20e342d595530f324f5c18d87250fee11cc5bb867d244206c4289825b01be47549ac860b08f2209a305c8770c165be418282a10f6213ac03b81450f96200c5d947b1932a26044cb86c510f51c960a98d310e4a0a2c4f84725871a08941e7827702a60d2c3ab879924ca1c546b495531a621bfc266831b121a453c3d888af0ad611b404986250e4a21dc64180de9ad33f14347836d0c623aaa392cced0e4a0a6c52e4d3199ae260a112c27702a60c6c1129053067e34c483880df1a7627949c389f49a7713ac3eb807709d659fc74b8a1c9a6341c406f898723e2265a692c3b5139d089613b815302ce422c06f8bcd044a0bbc1788d2508f234c2692d08b01be3494698cfd70ec934961dc855908da4cec27f80e30d221484a8f8d8e8e2f265c4ca8ca1133108965e6827702ce054c18d82252116037c1dc83a12b32344a112c27721160ee42ac8153071a2dec1128479267613fc9ac852104a2096c8b9836129ca5404a7883050e2e49f42704d13a84227da688d11524c9256e0aa895a95ab0a2c56a4d0d94be1924532495b802e256a672c1c503861634671c01305552e060ee81e71da12df6a568d1290f7))) (q (ReplayFast.packedGroup 6 0x4c3c980440580b60dc444184890a964b740bc90e30d7a0dc402d962f131e414c4c08999261e261a1fdd16f27850e4e9ef935304b50dc61c983711106016c244854b02f25a441fd89a505162a221fdc05b110605e42a59691073601941978f4b080a438c35e83fa880b269c4d183b12362231443084f7219a1d6c84c8d95133d0fee197922901e203bc6b78da11d4a54821b8c3fb00b6578c3a8840510422654531870b06e2296a1fdc39300b60fec202854b21c61af47d592b9114910160ab86b887f7016c44192f30a96438c35e8fab114a49244cc43d390aa17a49504393abc6016a1b8d23d0a3637ea1b1c3b125ed07f6190921304ce3d1a0b3c06517c60f520a9cbd3224905060f28cf8810f1c6c07780f11a11020e1d9816680f7112c22280d1070600c493d405b80b6050404181a500ca1224280815280b712240a08083034a019402d906708f201ec27c8549010e001c7fe8abc82cf1d6c890408380ca12240b38083132e286c4ef832125fe1f6c8669109147211e41458a5c82cf017c0bc83b707a5021e0d2805f08f2144c3548bde810712240a080650106140404381a502a7049c75b8501024e53cc30d805f0bb207f2093c6052c25021e244808300ca050428085f5010e054c30b9067285a049c7638f79102607241024153810e1224041814100ca17d442081790a02017ca5d85590d1a054c2488549106e3de492a91bd090a427c22786e51f8616740d3843d181a57320a9c0650282122402f94bb010621040bc83d5010e037c280868d02ce17d40fe83a1025a1f540a986cf0ba645e42b993192a2637f20fed4f30c222cca0b3c5f52da21764752909f0352069c11f90051f8602f41ba801722f20aac386873882a74f5445b41279d161cf2043c4890106050403285f500be0f541d0884102f21404a5d855908f2186c8db868d2e6653cc39b86ff0e1a06a40d386bd0df616747e18549041e1014236825725ce190c8a883632c76021c43d874323f2230c83285470ec1021e2b98da104c23c2a041c0650912017c0a0855902a6069402d871720ce11e403d84910a9211cc2ec8c9704a101ee1b8807a80b705040d28065010e020c27c854902ce2f7c8ef85d70bb6016c0fe4083828206940328127255a020c1fd92370d865152093c1a5024e0dc69698874810f05040d284ff010e059c2a4805f0ab2144c5688cce810f05040d2805f00ca021c0d281270c2650047cc8b32810f4ab404394f30b022edc593807a82a70194244805f028215641b8815520ce054c23c8393034e256c27c8549129225a479594f9276e11cc3b495cc872701940a0848900be0dc40a984790e2e220c2ac81ff29e6081c041856d0bc617941c9923724ee231c2b5847301be325c0fccc9d18fa126c5df41538912017c1b88717074201940a094bb0ab217a430c815303f21024248854908e61aa492a8c9704ad102606f86f71fae21ac0968a1d0812182a435c12d0dee037c36785d3a8fa3dc41628e1682a712241b8805f02a60504244805f0e2e220c0bc80652976037c37b812d1bba1bdc2e945d9ada23ab22b6c3fb04a10dc62b68489110605e4032805f028252ec2ec886b034e0dc44a48f2b12a2204ca8e486b91061764244817900ca017c0a094bb03fe53cc2f185e5072622ba2ecc56d0912220c0bc806500be0504a5d92db10d606a430e85d70bb222be463837090d715b4244805f02820194a81890d04b6001cb688abc8ba722bc50c8d2510d515b6244888302f2019402f94bb0ba611b497389290ada4ff41978da092b71224441817900ca017ca5d837186e2037a2e9c48900ca017c1ea42a992b63f0c80282a900410dc609686f71252174c4cd42a986e20aa493a499b8dee24a4457898723e6273a4bec0ef12f925460468ab8929313e42488559278e2b4c009810f24d64ecc102440988122b2a486d5030875231e9e38ad3021e3f22457d29d14c5220e032884109111026274840890f72b544df486ba55e231443090cd100a27223ccca6309de1e6240cc3b105ea476a3ccd5a30f1b1c0c43893210f19122639286b88283050424489f48e4b01941db8ebc89130504244879902f2260c4e586910e491f5e91287b18eb623123ccc14100ca27bc34889f70e163b0cb5a4765865e4bc2392d08313ed1a461c6869082830e340a0471780ca0f5236ed51f27c11ae60bf848882831a4435c848902f2050436e8cbb2702277a36ec9e1037e0cac1d792ff0fb64334402913f2bed1ae634888a90dba32ec35c46dd89e21f5a35cc99914ca1504974469180ca52ea345c32b1cc1189603283da8b57276c55f89e08adb276c4ef88c713011226032964888131c0436295b723f50e1632b8faf2196588a1a5d62d13d50bd627884f714a906ae24884fd0a9a1b84a0884b71aa625240d541dd87361d7406f9539092213f42a686e1282212dc6a981ab8efe1df49dd95d300923ebc294902f021e2b0a0b3c1af0012017c27c8549175d055600c800d017a54520a9c6a90a2505064cb8cbb133101960aa8065000a578c0a9814102ce0bd44f7853f0b55059e0a0816702aa019400287512bc61d740a9838d04260f041a582ad09120b74178933904ee152c0bd847b08ea0f5c8b386250d22131c64b8251020603e40d58385101e380473d8e2d1542332a0a0c06502aa0c6c0ee833f0282) (q (ReplayFast.packedGroup 6 0x1e3203aca0309de26144fc8fa310e221848669099268e4f8c8bd811b141247644fe4071940204f4038908b02ee2612038c9cd140201c44fd813d2dae2612038c311090a280447788eb09f2152415684f713fa13d4806903700ea01c48b887db1f52052c0a487a289ef11e41448a0489eb562c3e5448984ce215209ec13d091227f44fd84791369122609e91a309124fb209ec48909ea04f49ce89cc827b27ec14e89fb067201e427a84f30912480453a847314e62c8c09e44f59416122414584f514ea122418884730c4e29ca27ad74b050e27ea244c48909f21524a708a0a89130a1c4fd83b9299603a40ab911d26651216ac989f888c35b8c10b82311e45113e52e837d142d0fb62a6954c87a7065446543b584864c7a113cb53044d08ee51683b513a108de11d8237046a34a211dcd1d0476389a1d9c00501810e7610b8d0f0936355a1c6c217189d0c7e71682151ca10c3611482311c4d0bb61658e8483fb079c66041dd9f3a08420d5c2331a5906361728b2c82cf3f444b9413fa3a230da03dd2911cfd0196b8b93fb1a45016e3a182ec80af015c02d807b000a06340328a56810713d41f640658e4a04fc0c6805702ce28cc27a806513de22cc3488a5880cb019403d80830716016c1ed8617020e4ab209fc18d00ae29544ec808307160194a5d8a5907664abc4628861100a059c519914b13de06941e9916280af1c9402d807b000a015c09f81671472020c1c584f100ca0f6ca5d8a65116622240d286170f21059e03d847d00b5015e041838b00ca52ec02b89e109e2059a02bc08300f6016c1c580652976150499f80571f4104fe186808307160194a5d81dd010601944f084f714c5020e041818d142a020c09f818d00b601ec0028a56827f1c94041818d00ca0e34a5d8a590e8607f44ec408381061a4450e8083267e1c944e740838106016c03d800500ca0e34a5d81ab027e0c3430b92970bea0c7cb9986bd00f6016c002806514ca24cc4ef9221261e20dc06f430d871a06ac032805b00f652ec0028c48827f019403d8083027e4a5c75e86bd07420c7c321830d073715043a184c10ec10c7e032807b071a016c1ed861729760414355810708ee095c551944c861b016c03d808300ca00142fa838d0c2e53cc94b85c52e660f6ca5d893b0912037c41b92210b3a0414870413f871a06ac03294bb027e278438489dc827f04fc0eec18d103104fe1c6806500b601eca5d8005031a30bc53140838d22020c02d807b031a001445440838e4a1a44444813f01060c7c230413f80b601ec00280650d22222409f8c8c831b016c032815382f6210209fc13f047a092c78588bb04ba3b9a041c31f143901ee186807b03ba054c48d8917010635ec85f839d0c0a0632041c07b03ba054c52a95e3073606ac4ec8a59061a0194041430d82a601ec0ee8a15073606ac4ec95e314b20c34b1780df09d604841909080861b054c03d81dd142a295419a95e314b21c04529839b0356276402d806507660c348d889ef118a218440290f122c6215451985e9156d077602d8065151d054e0a981dd00f60e6c0d584852c5e113a242c07b01be14f4278839b0356077424296b113b5121606f853d191d118699f89ce82a701ec0ee839b0356578c0a9856100ca09dc2b691b107621ec213bcd250909077603d95e302a6287449d893703ba298c371946d217e195c58a846083bb01ec1cd81ab2bc6054c0328a1d14be077406f928b107d07760328fa70a7a13bc38194030f1a22220d5d37d00b5054e156807b0736054c0ee81ab025a01941cd81211145054e0a9807b00b609dc99f8a8b13b915b69e989da84ef054c380807b073652c406f833504ee1af4a2742778a9a430a0a9c07b2bc601ec531815324a6037c2a68c6682a7297c5318a3b0e060c8c877413f83b62dac2e6407b871a016c03296d500f6016c312817b04ee295c4ec90530a8e4e8c0a982ad14ae29643a18919122a016c03282130782448492490c92426433445a814b029222a43b3876105ce03440d283830d7a28fc183880f08e2046c3d08a3300ea13d409f415394ae29642a389d9274631bc50a407b84ee414c03d89df14ca57fc52e407b84ee054c156905304260f042788f7f10da42142b684f11efe21bc40a886d19d215046868939126a27842b9815b17a605747de85190296052403d415384ee414c0a984f11efe21b4842856d0ae70ebc4f0456da67e2c72289c54108c21d0c3b088bd214a4e920a9ccd50a82054c3a184f126a9054e2a08a1d13c234340a98fa0831b06345294489a70e2872230ca5f050a27da21ec10908c2039a13bc691087a09dc2898c4484ef016c032827702f6516421e427784ee1a4421e806514b2295c1ea874307421f5a13bc691087a01942b083d507421224624827724361e62244c3a109de019424485aa8a27016c0328d5c89ef0ebc244c4ef0eb61f6c438959502b510f602d806507aa0e841ed817b087a1a4450c8485939e28547db8a1c887b016c03283db02f610f43488c44889f4cfc4ee443d8d22016c03283d507420f6c0bd843d14ca277c7db8a56887b016c03283d507420f6c0bd8c2f13c2486c4ec44098e223932065c0cb019e2752202cea5172e04e21b8c54d2a89016e02d837120a658bc202888301be12242a592dd2d26438c35e8179172a102414589da8813) (ReplayFast.packedGroup 6 0x1e474c828711b9121603c892a803f023429e854112e100560468079001e007c00d8015126624ac362906088b7246c02b807108b6121424f864b1245127e02b85930b0e0234242866300ae01c42cb80790b0e0234379859300363e544aa838b04221182242c45b0b2e161c2cd8485245e532a242c0df093e24ea22dc933011b023422d848500f224ec49588e527a6246a046c485011a3b9422d868c89ef09ec038445b89ee015c00d8593071e1d4422d44f789ee543c48d44f7890a003c00f801b002a24ec8308079125623fc27ad61b1f4d121624295e3077a3c541f24485abc623fc3fb893c88b7084405dc3b7173d01e605d8057003601e42c985870cca3dcc24243bb80ae2ee403840bb87ca01e674c807912360eec046c47300dd01e605d88ff011a01e41d6c4f12989023649d83bb231601ba03cc079093254e203cc561001e00541dd845b011a0f8c03c88d711be263c1d683eb024233dc4698947160e2342235d6a900e101e60078015003e006c830800f002a0eec22d808d07c611ac03c83eb19ed11ae1dd890308b711bc03743e592460a2447f43bb91aa02ee1dd8057001e006c05d806f07ce164c1f2821108b6446427a846a88b7164c02b801b0422003c05d83b708b6164c02b801b0422003c2c78587292206ec27b8343136513de037800f0b1e005404581c719ba11bc354887711a113d6352845a890b084422dc05700e2003c2c382571a7e0e2c0dd438d871a4e5222cc5930036084410e425798fe095c038441791aa0eee02b807104fa09fc46d43ad931e236490288d6866b04c473392991c8d09661d489ce843b096410e807086270e94994431189de376cad1411d80a2047401388030f4e1ffc133831906261c1c1514303acf638b2173c3350d8e22c2064c4e50a7a42b4436908510060e9c064413d866e139429e90ad10da200c1d3964103aa466a06dc37d1e9501d6941969d075a2c42038c07513f60e8c038407580ea282c1d8807080eb01d409e89cd02ea01c41d080db273a2824501894f2ea627e4b6d8321182a281a148c17b01e504f61d7807081e7017c3d2407181e601c4829829114060b9c03a8a0b027a29e422d413d8522280c09e8a0a852301c41738291140a03cc03a96d72346413c500847b0cce193423a83eb1f1227fc96b830308b23d34505407185ce0a445028a070776280c18891a32b5a01c21ddca0701e61c0c2778291140a01d41978417139a253c242968107762824423966913f112161738075141643e453c4417865e1c0c27795fd2bf6223c90e88ad100e105a173c291140a03cc03a817b02ea280c4e684f12bfa57ec456880705ce281c3819099243a105e8bf91631f56215403689e30bd24c240de94ae85cf01d4079817b090a280a148c0f300ea0a445018417140e0b9c242c175139a4cfc8298a0a85cf105c50380f3090a0d0c17344858522280c1ec9053076e282c22dd33f1399105e0798291140601d40028a09082e486c5054417882e03cc22d83b907b1116e07984170522280c03a800514124d1c079806105cd105e079829114061c0c03a8005141205d4ad189cd10da0cbc98d42e781e601d41488a03129e273499f8ba914150a4623f807481e727ec0798a0306220b9c5038071082e0a4450583392dcd0a4603a8abb0522273220bd74f14090b9e17389ff01e6280c188875d00be27ec03a847b08fe27f450286670c9a1164505870f1eda0df44fc9637237619b420b4459862231a433884179bb22802173c0f3140611d403a4291862201c4362847313fe4b54ac7413d89e2476a079c56113f601d40798a0b09e215a443688791006207c09e8a0706be0ce44e683c906f22bf41509748827b13c42b48879103e21c486680f3141615844fd83272d060f2409e89f913f60a4414089e285230d04b4f81811cc104f61568e4f06fa463c50440f393f613c42b4886d10064214064d251064e09a4b204075930a3a340798a0b130a0a44501845913fa1c2c27683b100ea280429e88bf0a3615944e683c101920b9a03ac13d140a03cc50583b10e160a44501845913fa13b403a8a0711e223b422d88bf0e86105a22dc13d140a0a445018075140e23c44768541082f105c504413d81e6282c1488a0308b227f42768d3c81e7261409e8075140e462c0794459890a01d4503845b0522280c4c2845910e24334b8991b713c5116e03a8a070e1e282c1d886ff0522280c47888ef11d623b422d89fd09da501487c8d3d10da21bc5048a05210a20543c7878b0cee19e428585170e92105c500885307d611142d48fec88b701d4503870f141603cc22c886d210a46c42378a0488b30a447d18a0280eb116414880752e76121222cc4591416116c4bd89cc88b711645058985075e0a1c5d489fa88b30a44501845927a6273222cc98507620a1c4fd82e7876e39ba148c0f3130a11cc09ec28b140903ce0798a0b027a5cd44c28a0309e215a44368ce925fe27344bd89fb0776032403a96db140d04f60798a0b13fe261406782e701c611644fd8d93019204f41484459878205f46c942e7930a4e7474640f393fe2614067867b08b2280c17389cd01e61c2c22d91a302f23a3222cc4f108b24712079c50b0e860c440798a0285cf19ecaf58a0305ce1d0c18844859d1a261203aca0300ea26140c382ad09de3e8c7c389e300c2)))) (q (q (ReplayFast.packedGroup 6 0x1ec2c3839f049620441ac85ab0b2e1244255950b0abe15ca2e6c5cd106a2ca22e6cdc11b860ac46dd45ab8b0e01ec1cf824b17ed165e2c3807b073e092c1c58bf71022163e2de961e8b0f0e2c2c3812c86ab15743aa835522a1161e00785ab09fa161c03d839f049609141c5801d0e6e20ec78b873d09b2432c7cd86310b2e163a2d5c07b073e092c1c594e529ea3e6c282459786aa165c2cdcf4f04be3c2a2cbc59305623d0c1318f048b0f53942c345939d46098c76b4587801e0e2c7cd85b500f60e7c1258245003a54047e1858706ee149c0a8850527925834397857380f6017c0c085728b0f0e2c7cd807b073e092c1aa85868b1f0e2c3ec93832c19161e1c585052792583439784af22a2314460282b118790bb673082ed1c5915ce03d839f04962f947308e2d22a20ac41ac8e5a8acb072c0e2897485970b2c6b682bf1ac10b2e15882cb1ac9142e602822b16e50c267948de909363c6a11ccc2704322dc211bd70500e104d609a835102310776007972d244104c611b8238819b0e2c400805703b901ee03d830900ae0334038813111ee06aa27bc21b09ee0acc36844f78466353a0d5c057035601c224fcf09093e0acc27b44bb8976142c79682c11ead142e25d82cd05663cfa24fcd6304323c0a03dc07b0613127c06692910716015c1e883091eb2142c70993671fe23e542c282b51f363d02285c38b00ae01c416682b31f2a3d045f983570526361a184c05707a20f3424f80cd071601c42b2830911ee0c845f643098612142a2b2c057046601c2184cd7d04360c246af83571acd142e1198d6e89ef30ec6f344bb9c2237bc15a8df8893f015c1c5807104fe285a03fc07f0456358a066d291093e0e2c50b80cd00ae0e2c1c78ab1042b015c0388ed5042a3c8c1ab8353257a0c247be40cd893e4a441c58a170976015c1c5838f019912ee24f805707160e3c50b8ab125220f4473f449fa52212ec24f838b00ae01c45dc90b310220d5c62d82c917b512ee948805700e20f4417b8057071601c49488bb921660f441ab84ba893f4a4402b807118363aec1ab849e89830f4462544bba57a38b415e8c18892701fc2498dde893f2b045c8822b1839124e159897e889b0f4458644178c46315c5fd8d6d057e34d21f3c05f2141087e10f8eba87cb003c00e96d283b71974038401d83b623f400e88f507ce0f9420b959311c5105e242815708990f96249801d07ce15041f2837911ea105c18e88e3124e22acb0a831309da24dc35e8b191201124e0cb8195182e0f9c47a9615126d11360ca8197089a24da242c54109de417222dc4f10662423a226cc1711c50f9e1f3892e87cb0f9c47a801d27ae0e840ca8197125e0df42268937182e1d5c47183e52c4111361be93d7074206540c8844c87cf0f9c4718195032e05444708459872a13da1f3c01d07ce1164ac8892687cf007447a8417121e0f9c27288aa88b3574c25b444d89821504b03864304a511067168e5b057e3a1220bc289123d0f9e0ca819106f20dec9b08070803b245c47a8191032e003400e812900be59e21f2c195032e051c1ba40bd817a0872187c9b712c90c2e0ca81912a2a4dc4038425384a6114c03841db87ca0e3c1f2830b0322064c187894303b60f44ae841db86160c3c4a181910326076a187c30b00c2015c84f830f07ce06440388195063d0f9e006801917fd0c3e0c8805700e20654273430b80ae01c42cc8195032216240cb8417089a0f9c220830f06160afc1a186f526dd0f9e20b83e50b32003400c858908b20d0c37a887d07cd1166226841700ae003400c83d917fe427a226c3e503220074006819707964d02185c191032607fc02b80710b3216540ca800d0b12065c69f84411872198c158830b056a185c37a8e8e861f06540c88193032e3554220830f1d0e0864697441780ae01c413c88e687cf015c03881950322007400681971d263a84160812917b50f9602b8071032a064428743638e160d8a1ccc58124690bfe057844c8423003c0ca932683073c2c10d8f58811b1e7c0d9804304ad01e600786e3067e01e4183946d1af616d402b86650c6e150c152838b05fe431403891d526e101e6371946d1af616d402b86650c6e150c1c5833f05c6015c5fc805900ae01c410b91d280df003c3be8f170a961404b4b401f93b6006e99f8a5e802b13c41d283272bf60512007c015011a153400d800f011a01e448d95e312764f4c242401ba9fe2392007c3e500de11dc1cc82110716023400f800f003602f4037801508e6161c1f38071037625141c7818311410f9e108839501190e66108808d002a01bc2ad83e706ba35c2108c01b0b260e641088015011a1534b484399801e006c04680bd0732197412b4399801e006c05e839887c7015c1ccc6c100e102361cc808d119e0a1c47f43999d320f94046c08d00ae164c2c386691ee6246c00a83e300be599422c408d92661214277805700e2164c2c38f730cd20234491856910e22184901917f11f223a41c5833d065e0e62046c48500de11bc23b890327c6233a03cd71d0029007e00a854d00de156c1f1800f07ce124c1c587750ee258ec25d401588b6165c03c8587011a1bcc2c780151256007c30e88911f21007e22d801f08f6105a22dc06f08e6007e22d88ff093e005448d801f09de376c856449f80f2127c1448978893f) (q (ReplayFast.packedGroup 6 0x1c2461c2131aed22fe1098a9c917b084c56f48bb8426493a45cc213239122de10990b0916b084c90448b3a5be01c2392c72500e11a4e3498070916346cc03842a7854e01c2306c60d00e11c5e38b8070915f41a403847098e1201c2456c2131fb522ae1098e9491533cc403848a39e5e01c2450c213203122461098be6822f084c08b464584261912447c21318552226109941686cb084c1b24883842631923a3c2130e8d21f610989ba90f7084cb32487584262fd2435c21317e521961098b2490b34c44038485584263a22423c21317b11a3634680709087084c8fe48418426437241fc213249520ee10996f6894b084c252483584265caa410c21310b120661098842818b084c0624809842647423fbd16100e11f7e10993068fab5a3c03847d184264c523dfc21326c91ec610994de8f5f084ca9147a784264e123d2d34300e11e7e1098bea8f33299c0384791842648b2335c2130cd51e3e109879e8f1b084c9b3478ba6ea01c23c2c21321651d9e109902c8e9f084c7f0451f8a3e01c232bc65700e119a61098f9c8497092c038424d849a01c20d3c1a700e106be0d780708377084c0dd424f849e01c2124c24900e10e561ca8070847f08fc0384243848601c2123c24700e10916122807084830904038423d847a01c2107c20f00e106960d28070836f084c0db41b3842606ca32ac65500e1199e10986668cbf084c33440c38426030a12dc25b00e1095612a80708cb7197c03841a9835201c2259c65b00e106c60d8807084a30944038439f84260e7a05bc0b700e102e605c8070841b083403843858a9213e402f84b70dc250446a9876707ce1df4024874f205e0e1425943fb87f601c23b3c05f280e1baca2d464ba65e333c038451d80be1b84a089407161d107e28e8a531326192c52f841f14ba1d0c23a847b14824e9c51a441f80be152c23d8a35083e4b7450b441f883e29dc525464b8182289a28ec9930182294c52d847b0a3a2ba456b84750e022b6c98283b113721e3a28eca5f146a1c0423a91e114810306529864b02a629744c9805700e2199c060851c8c97297c2a5864b142e3d7c87189db0d7a4484987886114963eacb178a5a851b015c038828d13e1192e48f864b14b6152c7af90e313b61af4986461580ae01c425c84c08a870bbc17884b88a2b015c038838f015e115e06e940a85d30ba41ddc22f042e328a174c22f042e354409d8d0e81bb0ba41c783d500ae14542e281b700122a749ff86ef0dc62714af183b7160a150c996894b0776152c06e952d12ee115a06ec0570a2a17141c7854300b22d9c12b81b700124ffc37786e3138a4cb41dd863d05d201c41ea8b05076e001c00280dd045e242a2a1c0570a2a0e3c2e281b700122d9c0388fdb0d81145602b8fd10c2a17040db804718820024610838f00e2037c7ed839c8983037c1b8c371045e08c46bf8d850936345a1ddc75100ae31da174c057071e1e6c174879f0ef90ba602b82e900ae1e6c1c780090efa3f6c16c80570f36150a1cecca9073a345410c8de509363c321cec22f073902ee3a880ba8767015c1d9807a86e334541198e031ec6126c7b5430d836a0232110c30d1cce08b4710421580ae01c41dd84c10776015c038851507760dc408d805700e2306c69f83d918b60854080822123a50eee1dd876707a2015c038822d1cfd1d9e1e88e2c86e30e2c02b807106e20f443b38b0c86e3015c038838b07760dc23b5c63d07011d9e8598bfc87770d4c1ec810507750dc669f90b317b5003e007837087f7003c1fd43d3801e0f4a1c2c00f07090aa600782a88ec7003c688410b801e042a35dc00f0d751d560078f608e57003c7874725801e49d238dc00f23211836007860c8c13003c3044717801e43b2384c00f1dd51c1e0078a988df7003c60446f3801e576a368c00f21951b0e0078b148d73003c3b14691801e2dda346c00f244119e6007916a8cef003c98b4665801e403a331c00f2ae9197600787ae8c9b003c8a1464b801e5a2a31ac00f0f0901ce00780728c4f003cb134625801e43a2311c00f1d011876007876a8c27003c940460b801e40122ecc00f10c9175e007916e8ba7003c8c145ab801e426a2d0c00f208d1676007912a8b2f003c45c4587801e412a2b9c00f222915960078fc28a3f003c7d74381801e1672010c00f00410b9e8fd880910a909e6380874307020b9a0a9d6d700ae01c40a9814d0a3e09e44fb451fadae054c0a680df02f6015c038851f067e413c13c89e513ea0e043ef451fadae054c0a6831b01be05ec02f851f0aca0014a648d128acb5b5c0a9814d0a3e0c6c4f9847b13d21c044f890f110c21f4423a89ea8a3f015c13c80708a271514a2e44ab80ae4c7a11bc057046d058602b940b00e104d61c0837b145501362cb813509fa013209ac5ab0b0e01ec1cf824b07164a92026c00f0b5616f42cb838b003a1b5c026863108121672026c58700f60e7c1258a972d0e01ec2cb85ab0dae16f42488587073e092c122824f0716190ca8086610c6a12acb28851f009a20441c5805f0ae6061c09a404d80be20441ac86bd071615cc289872b02c2013409ac135284d013607d804c82c33ecca13404d87160074026816109ba05ce07f817282c3003c27085a102c23efa289c73d09be3eb40b9856501f654ec3df851313e915ce0c0941a8957) (ReplayFast.packedGroup 6 0x742b285e122523e3a088c2451e6a015c122804d02da00cc00d87d903b60e2c1bb811103923cac2f2873324b905b62af855d0a5214ac99540718fb205b403881c282db133426c951e80e3019c034801b0966076c1c580712c1a1bd4645888c80e316340e2404d809a013e354801a809b3bd400d824504ba09a43528f1c806705b4019969f009d00ce026838b0036076c038960d0b1a05b438c86550d2e0914125824f02e2015c4638731119e0af407480331d46098c76b84770d29233e6ef8de91a36383c04d802f10b63dd46f187eb296a1f0465b80f10169231e408817090d328b4515940f144901c600d816d0716007402686d70d1a17f402b824b03b6013c27e87d900e20d14b4f8643057a0de42af817100be0c0c1998107040240cc0b183a31e710af60b8805f030e0c0a0b6c24b00ae05c41c5809586922042027c17100ae017c0c0824b06050136125830f02e1006e0b6801b048a015c60b801f017e092c0278171061e16f4074881d009a091412780950e62507c15e80331c1e1a7470a42bda5a23b42019c033057a3c146b38f3d01362c847ba481d82e21dd4187416d86a205b20b9ced11c1e0b547c8416d80be015c0b681870036013440e91af06b205ca40ec04f048a092c0b8872304be2072432cb2119a52076751881d1bd105b600d804f009a092c0b8816d0acd207616a8f2882db46bc1ac835102d9006e027804d049605c41c5805f00ae06041818dcf1c5a0b5474287750b7a3f7c398801a8fa30d442e8471f9c56471c6e6435584be3942139c9cb0626279a04ac775071653d2027c04d0716007402b812d06920d1427e804f0eea196c32b94110da201249398734809f0e2c026812d00ae0d2427e80951026007402785270222182c434803b0e3d0256a72950c809f015c1c5804d068a04b4248881300be025443281810abe0d54122824b02e254040e4804f283e1f4440e8e05057e3c141398ee290cb092c0b8871f088120767a182bf1f2d1c7e02b838b009a0d141a4881304961cc41009501039102561c5812d00ae1244125817100be02540c38be508820d562de84af1fc90256083824b02e211041c5804d00ae0d144008813003a00ec010810f03de04b41a484fd0b7a1cb4257871f06aa157c04a435580ae0e2c02683490e5a13f41aa83be8e3f09141c5801d06ee15949e685df0e3d01360b8839500991f467518ed704e63a423b2cc9b0d3a322a386c55b26ed0c3e1878eaf0e1a3d12391cf811d920b54705471182e2159e2b38e2c80370d441c585bd2c3e507c7dd94ed00351c3616a8df28adb2f045d082bd179114f65e18ba3057a2f2a286c30302e1131678282bf1e510c4e1bc9603062605c418e805f06f251dc52c43b99dfe3a4415f8ee2862709ec0b8805f06260ee452a9593072a295a1dcc27b072a0de4ac1831302e20c741d28a610a820f24963881c86270e2c3ab827b02e20c741d2801d00be0de481f850d072a0ee452b90c706261af43678a4909fa4e8c2b6903c87730de4b0140d78cda035a0b8c1710716017c50a417182e20e2c2628a0c82e30e2c0b8853d0e1a414c1dc8a191fa61d92386c38b02e214f499f8a1c82e30e3c1c58a1b09e21f441c590530eae3f4c386817100f51c361db97288beb01842fa88c6898b0e2c17c84c507162864388870d14361504b4f8a1d0e861c8c50784ed16691c8e1c5872308de2842391c4c5071628643868a1b0e225a7cb2a8a1c8e1b1c440ab84c50716286400e80ab0e191c46193838b0a7a0de412c83c92bfa2072262c4590716131450d470d8a7a0e2c38884e50e1a015c1ca8a0d14365a7ca628a1c8e1b1c44391870d09ca0e2c5068a1b20a61f468728a1c8e470e2c1bc83c1073e5ab46708a1c8e230e2c509470d87160e3c506456d86a2193229ec38b139d0dbe1b788648a3f08bc5b844f58da22232242ca25281e28b21b9c871219a571a199ca25145a28ac27887431f790a366708a6484f3530473540c18b4a107414f40bb9ace346c1608d8a812b13f48a840798e1a1c442eb851f0f05007e05d801f0182006c06f853d14be025450b838f00f2296c197856d076209e4436809684f31c2c4019085062a489415087412671025600f80c10036037c52f82ad025a0484190853d0e16327c99f8a5b13b62a2c6fe899306860a3200dca5f003e030402b8095142e006c4ed855f0666296c13c8a5d076e05443a8838f18f21f441b94333803e58bc05d401b803e006c060409594be007c0608095267e276a04ac0950177007c0608a5d281e297a04ac01f0dde15342af838b0922015c05d88c32575007e5138a5f297a0eac199841f0e16007c525946b0909007ea5e841f003e296c27a8a5e803f297ca5e83ab0666107c391801f012a2342391ca5f0e1652f41d5841f090b5ad452e4333a97a107c50b8a5f119e296c2428a5d066613bc3808fb922b2410c39183c914961d444a648cf94be52f420f8a172c2a29746708379119e23460648a4a919f1d442a68a708427084c80e479b84261e6a186c21306190776109935080e30774038408d84260232465c21327f10fb61f6807082cf084c0b34393872601c2007c00f00e10f4e1e98070827f084c09f42a9855201c20aac15500e110ee21d807080af015c0384301860201c23cbc2130f2d231e10989b2836b084c0da46bb8d76))) (q (ReplayFast.packedGroup 6 0x13d62cc84f6847715249a240c189ea08ea015c02b0181059e2759322827f059c09f4037806e51d2210c19308410d560ca835485230a440a9474f90920072062c0c500351ad66d28056832f065c35a83808e9b1d2c81e92230c9a4ac438791528d77196c35d47138e261d4a392d3d70e491cbe57d801e84a31b0412846f5850e1ab236bc05f0dc611ac1f396fb06151ab623f847913162334356805f0dae265c28e952f07ce263c37183eb130e04b44af46d788fe11e44c5847325da2632356c47f0d591ac61f58a3c8d5b265423c898b0e0211cc8f0898c8d2b483c0ae43e78a02017c1f3877d227a1d3433c46458cf2175c3c0425b9a6e096a31cc525122518be2a4805f1d8e33bca8e8fd91a6e0e4a2fdc8c500a917961df928c8b2720ac716432b86562a4a2b8cc27042e086c62c42a5854a0d222b6c0e91d8114f612b87af26e101ae03580208a271704a05449f932e193c24f44f78b561d6227ac3a907562782254c2871329127e4cb89951332144c4c74421813a018c01043b98c160dd20afc15f064205c21b7c36f02be0e2c435883b0f1a0ee492294f910320c6c00481711b4a127a1dcc15f07160e3c54d436f86de057c1c5886b02e217143a784f686df0d5c0af838b10d61e340b882330527359c1598d1a82bf12a41cf8421071621ac41a83b902be07a43b7877705260d5c149835306de3df41328ef886df13d41b78233169e09945ae44f5846617ea26ccb09161614e2149c4c504660a4a262cd5f0436361a254c15f07a20e2c4358421094b34b41198e7e82bf0e2c435842102bd10ce5ab8233188d1086219883b007a001c210883488671dd433344218eea2064410879713390ee629383b90eea077425243b987720d741c5886b1e120f449f743b9871621ac0a8805f03020d749f743558baa1daa199c1f511210b86488918e857f017c0c3424b86ba0dba0c4c77b0a9a1912027c2cb009d053e02b8171268e28a209ccce910da1f744258a68806700cc09c831305c104e602b8033144e092c0c4801b1cf61a7c73f405b80be0de45128a2d00b628aa073c05f06f20c4c4ec89e100b6277a019c39501ce069c2e2824900ae062400d838b003a05c40198609025a053c3d48138829f05c4189814e8273372c685844307fe371a019c0e7031208f402b83bf00be00ca073c24b0312006c15f87330e5a1aac09c8013002e039c00d86ab02e247ac100833306ae0c0a199c25510b24d62073c4970016005c009805707160074089812d2c76043c36b86090dca1c340738e3d0666177c96743338aca0f4c1bb41398496006c15f86ab0e5a1ccc0c4838b284e04e410085e105fa05c41c5942703120c0a09cc1710716303c29e856d18c604e427084290e1a10ca15fc24b03fe006c3f886aa857b0834010424b8312092c02f805706ae0d44019424f95ee3982125c24b0c2e181439786110312006c1c5801d049e04b436b84af0c3a15941e988b12c760af400f8be51cfe18e46f842bd8aba18e4958424f8e6206240b885cd047a07b41278af31cc1093e6de825d1b7d092e308838b072a58e20c4c057084103b6135825f1b3d00ce1aa80ec803700cc00d84b303b6190c1c5801d00ae1a440c4819f02e20de4122c28d0a820e8c22d419f82e2017c52b961514b106261bc805f066505b61c5834482233b6c1348f2480e31054048403386a200ca027cd33056a350a019c01b0d4a00cc122824b0b2501362b99636806700cc125804d0bd204440b6820100ae01c48138719009e006c34b824f02e20ee442d948282db0444038804f009a00cc00d8697049e0e2c0b880570312067c1a481cb0b4e1c640e485c9158a17cc44287e5285e05b20cfc4b30caa007402b806900ce46740e0868d06924b1429484f483130e2c02b834500e104460888071006600ec6148189009e09140b8825d09890626027824b077205c2088c111009e093ca41817082db32ac15f8ca4822301340ef80e9009e169c1228171005e50bc3f587c1016a026c26240718496013c2828170809f006c02780330c76091403886a51f1501c61318f1a809f01c4027838b003601342d3818903b609140b883dd033e1fb443381110b963fd4a208719083a3cac9e486ad0f5a18bc6758f0516fe0ac40f78f0a8223013c0cf87eb105201c41c5801b009a076c0b687191e561bdc24c81c507de04420b6c04f033e1fb44338071003601342d386970be615c42e4841d038a044635281711e8633f415881ef1eb501c602780330c7601342d38245049e0444038838b0036076c9e486ad009a05b402780330c76169c12281710d4a0c847738f511e163d6c1ee819f0c5e2b8a0b6c38b02da015c1a4416d8066013412782450c76013c08885a700e104462d388850fca067ca178d4904ba355a038c71900361a5c1c5801d0be6172434686d70259013e0ef804d809e01340b88071057e3e42038c04f1e790136027801b048a05c4026807105623c0435282631e7501c678386a5155d01363ec804d009e00cc00d81db048a0e2c00e805700e205b4088806900ce070434686b109c21ccc25486f68223015c122804d02da1f6408884cd09be4eca088c04d0036076c1c5811103923cac2f0969c8223015c122804d009e05b43ec801b03b60e2c15e8111077e072479585e50e6613840b18e7a857b006c25982450716) (q (ReplayFast.packedGroup 6 0x15a002c017018a015c31b80650162001432f85c101ba05c41e88357009e0b2c69a40dd8a26015a002c38f000a0edc1ea80c500ae03740a6845681bb2bac058c63700ae16f432f876d12d600141db801702ea05e41ea80b1067a002c9e0948e816325ac0b040658c6e015c058865f0b82005c06282370c6e015c058865f0b7a170406280648163001402b838f076e157c28a8e9f0922153446140058c6e065400b8057000a05ec11481a12e1602c433387a710fa1684361851481630014114801702f6015c0d0970b0a0218dc0ca80dd01620f9c2d0851506865cb2058c01702f6017c06280570cbe16f42df8f1728b60cfc06f87f500c21b3c05840dd8a0218dc0ca80570b82042c32f82130da2147406e814d0e79068600281a10a96015c2ac80c516e2230a114c13100ee39f20d0c00500be18dc06280570cbe17042de85bf28b6037c11481a11a2908a6002863700ae197c2de85bf28b65004456417f84522d2a002c01702fe18dc11a80571d4e001432f42358b82005c0628057046a08de1e8940a846b16f42e0805700cb502c0b883570a09005e032863700ae005c32f85bd0b8208d40b88357088108d60328057002e18dc32f85c1018a504a00bc05700ca18dc11b8ea70b7a005c2df82350a9a119c06f423580ca08dc02b86371d4e16f48714017846e01ec02b80650c6e3a9c2df85bd1cfa0314456946b0012005c06f812b046908de03286370d6a0f7c1c780090cb20cf40b0c0c502c101961e58065000a5c0c02b406580ae08dc0628065018a08dc02b81dd073a08dc1ed439d8b820cf402580470c4a18e41ce82f12ca118962e0833d00160b64155439d8c720e7219ec05703760cf40db45cd80ae0db49dc82d9073a1ec211bc5cd018a08da2e6c38b0796015c3d885cd2e06220c23b8c848b9b015c1e585cd00ae0e2c3d8800b0b82077432f8633076e0544b8d45cd800a5c0a1e5c05700f60ece06286c0873b094402b86b30096011c1ce80de81cb151c52b40c581ca031402b883f07b5039602b80e5018a36721bbc3051ba60182062c38b084a006c0b88785079603141ab896b1ba903161e5838b00361e14212817117ee01ec00d83b303ba5bec1e5838b0f0a10940b880c50b7a18cc23e85dd2ca2149c3128377079a1732312c01b076607741c5858b911e0aaa1e5c58b12d60f2a2c5c3d10716006c3c284250e210f2e1e5807b0766006c0ee96fb111e0e2c3c280c50b7a18cc23e94270bba0ddc293965089575bec02b438d860e222c0304335871a0cd211ac2351cc5127e7d689590cb90f5e5ea8ba109362f7211ace23046a34aa035c4d509a2125c03542918b82011c0db413180ae03ce02f940b0197015c14896fa816302c44cb40a980be152ca2140778b16017c1ed847f00ee162c845805f07ae0e8405480f3019502a605491028197015c38c849e80ef162c03b805f224d01de239858b08f203a4845814d01260c6c0988077019603a40718cb4826303a441340a98b16422c300871900ae017c05494f70c4a094c25581308c4b0774a6a40a980ae017c23f96fb04a2459c239854b0c7e252c3ec876d015248c22c5c05700be05ecb7d858b0c4a1804a05462582f6015cb7d858b0c4a017ca0580570782017c09f8a232556053406e884706e21e6e31b85c10cbd04fe02b84f90a9222d419e813e8c4b017c12882570b8218043128479161d189612880570782288c955814d108e0e72300c05705e21e6c45a814c8b171c642c5805f07aa05ec02b96fb0ad611e423986c12df6017c2ac863f115a3d941b384912802147c920458b80be05ec02b96fb0782095c12d84730b161aac31e856b08f21ad47ec8009002e52ec4a5887b02562aa41b88a228b170f040bd80572df6017c12d85ad10f6288c2dd825708e618fc1ea830b0ab215ac300858b29ee0dc49699401008e008424b83668c0316ec02b86b5115602a430086248fb318dc35a438d871a08bc11482171c36109469047ad80ae1e363c6850e8beb22b4004963480c309dc02b827d00c11646354825a84f31a143aa406180c209de12c8a0c80c3261c13c817508fe001402b81710b220c3403094bb0bea09dc50c478d88c21094360459180ae05c46e8859084ef09dc50e459182e2041412d427982e20f6c0308057061a504c1108c6b04f1162e2c585908ef7143c3ef86c08ea74d7483e46958d7a1a4a341c4f11c8a4e92322c0a11b4916462c886448cff1a0c33f85a08d2318fc9d7825285f3076c41641398752034c09c815c84b31d4c34882590ef6283c3c682f90d2a284217cc691139e0f0417c8a1910660a2450b847303011e3634889cf05f228641448a1701a62844239959114291dee34889cf07820be450c8289142e11e41af42f98d2209641448a1705f2273c8c58a1101a61a5423e8a0e8d2b1a4434a89ce85f30be450e8691139e1bd499f8a148d231d4c3488a1d0ed725ec07f8fcc8d231dac50a853f0d222864277876fac3642b2348c76b142a00741448a170d2205c47a98a132d3e032450e46918d221dac50a8a1b274a21b4b4f908520fe2872348ca1b0ed6285450c86910d7a0c42348ca1b14320ca43b58a150512285c00e81711fa64e94b0d8f4b1eba28741bf875f077a3d6425986908ed71d4c144847f142d1d4e14389868d630ef49854599abce50a227bc6b1145d) (ReplayFast.packedGroup 6 0x2b602f8990810318f4355406b8a6214b4056806a80cb14bc29085c502f500b63fe80c501620204032802d05c60bec1c585310a5e05d411f8374818b02041c5802d05de0b8c03281a5018a02c4077805701ba08fca2340dd82760f1c06e8c5482772a540f281e3027631cc21a8b2a8277110c5b18435161103be62190b5184e08fc2218b56818b14bc2988081005a0b8c1c5806505f614840ee87828163020401682e3071614c42978375010201940d2802d05c60bbc1208c47186a4de426884c7171a2dac21b406581de00b4040838b00ca0a443038b5904622d92032c4d3098e020401680c509a210dc1c580ef00ca309c0238497035a53f40f582110162181c0bc83c4818b02041c580ef00ca309c08580c481df00b402380810716064426884c701de15c4abd80a101f2040c035843703da1e7a077c02d052202041c5819101de04ec94981ed041504ee26884c703e610da077c02d09a2131c0778ac9086d03be01682910c3239f410b8c2681bb110c5ac402d81020374172838b0a6214bc1ba80ef010200b406e82f10b8a134426988f716ae068409d8b65078a09046f688bf03d605e645c85e68277020411881a50462015c1e3843516c607944f340ef810200b406e82f10a6214bc296852101de23dc5ab8b4502761362085c6a91cf903be297853101020374172838b06e9037607780dd11ee02041c58bbb02162ce4a2382d902763132085c0ef01ba23dc613819124ae042a077c0dd11ee309c021808107160644297852101de315410b8057049a06940d8878318ea1d7c0db81f904c22e3c24b84d1098e495c2108437165630440bf822881df0374040838b01de09b40bc810517a105e6248898f11ee09f461380810716064424884d1098e015c12681a5036205e4130817f1712495c21b40ef81ba23dc613804301020e2c0c8852f0a42085c02b824d034a06c40db87830afa126c3af81f901de495c3f740ef892e13442638437162605fc10980ef16ea10845d3822983aa52ac54a42139356270c14c89c683f304141eb41b781ba02040c8824d047e06940d881b724ae309c1308b9c836f124426884c7086e05fc11a417982f20a5c14d8ae082f32a4414e8a9e81bb02041c5819109a2131c0bc843701ba00b40db92930d5239f4a198b68836f1244290852f0f062d940ba8a4e81bb03740404179810205e40db80dd81ba00b45b641b7892214c41c58a230342170401e852f005a0f1c5ab81f505b206dc0eec24106e906861c582de81bb00b406e417981020e2c29785210f0612440fc8a4f192a05d60ba844318f61d7c62a417596b21d7c5b640dd968a126c5b04081898e05d499b81a1007a02043df87b1066603740b8861504ed0376219822904662d141668b6c810306440ba81a1007a037411e80810036017c0bc40818a6214b424b808101fa02b4010417980ae061c0bc40dd8342526424a849109a6131c06e85c52691037699b8057034200f424880dd2a1207d40ee8a2304e209b20eec2590662084c61f40dd8a5e14843c1817504ae015c26381a1293200f40c8849709a60774083818708f21cd406e94fd0579037624880dd069e23cc62641dd82ea05e20d0c1a10526015c0ee4293898e134421b85bb266e05d424a8491037621040328dff0c32186c61386f91cfa0dc49208a2306f6284a0eec1a1098e134421b85bb03221254248852103ba58e437c860307f5077699b81dd03424904138c2770427084c5dd82c51899084e16382d3175507760d081dd0482084a11bc285118108d6ad48a22842714c42978495092e0aac1ba41dd898e134421b81a102ea095c24a85bb03ee0f4c30183468343131c2688437266e05d40b88235003608dc94a9605034207742218212846f05c4190862916ad08d62dd81bb108237fc30c861b00f608d454d8432846b39f411c422988662ed41668c9084272d145b682c116a907765da8c91058230d20d0cc7b17620b04618417f8d4e17fc3204179968e2f5c2218bd482eb496426884c702ea015c46587df0b7610dc04496fa82eb1094021819109a2131c0ba84372cd616ec0f6861b0fbe09240bc80f9016e01aa0bcd3e50922125437c852f0a421e0c0bc849119222e4c4be8b3082f3124464e81f918c21d7c5274175884a064429785212932495c081957b184e5bec1248175035207d40f5817902f71e04b1c41798a5e124426884d309aa148426387830e76042c4b7825906622e1c1388c0a82eb526408196fb2af6309c0c89257084a09247a4852f0a421e0c085817500c205e416987ee82f309845c441758086124426984c70d320372085c261173503764b7892d1599031664a823118c102c65a782671681019610c821716b100ae078827f0055005e0bf8bee800b0014062805709ce005c06e83cd018a001403280b10216015c0ee817527921e5c00e85c103761ebc404856502f21acc06f8219061105e600585272e35042e02b838f04a214f42e081bb021600f4174805882eb02c4002805702ea0e3c3c64175802e02c400280c500ae199c3d683d109ce1e3c0af929681630314002838b07c5019600b80c501ba0f446b7806500ae02c406e838b0376002c1c781dd10fe05c406282ab0525037606e805682c3356410b8d7282170f3c19e85cd0016405c1b640dd800a0eca058c5c100cb0014062804f89ce))))) (q (q (q (ReplayFast.packedGroup 6 0xde40b8805f02425704042cce11491016e0b8838b00be060402d812d0416373a02dc0f300be06040b880bd073e021471680df1b9e0b54073805a810b006c1c588810f8a0212079c05f030205c409880f3096e373c1cf8033047a3a1416682c11cc2396c0f487d08263017c0c08171026212dc13885668263017c0c084fd02e20e2c14f8e7328220e7c00d80331cfe110422190131a5903ce02f818107161e2402381131cb603cc3df803281e705c474282b51cc207a472082652b55037e02f81710716037cb39834503e5037e02f818102e20e2c1a282ec817b13f40b8838b0dc21534a0893bd11021102040c08104ad02a602b80a9116a03ca054c0bd00ae017c09681310ef602f402b81bb00121f7c40480df00be00140a980a9017a015c0dd800912ce1ad20a9c0570fb20dc205ec057059622d409680bd00be0b2c2e285c100ae054cb7d8244859700142c1805700be0b2c32284528597015c02f8d36857b1d641c0429f896212b49de844085273e2434f8f8481d703ac0b842918a4e14da139c7791fc509c61cf803284db07d445f424595a64aac122424b8db61bac1c042458982015a0b0caad02c108ce5a3822f17a108ae17195ce8453009c14f422784ba392a109c4f121a1067e0cf837902e2017c1228868836719a40d9420b8f520c4c09089d683f305c45a68357044d07ce0c0824e83db010c2dd81ba82230444131825d1df507764c083131311076618e8323145106fe02f831313ba276418889de829f017c512814f1455062e25d82330316254a0dbc1bf04e506ce4008da4835b018450b418f977200ac2628d87031e08c46c48d790f220d4c684826b1af900ae119822f04323db4791817102be3e54015804706ae03aa015c233045e3db41c588091f12057c7ca817104323c8c0dd81b30b760d5c7c68f41056a3d6419981e919f600ac77c418f977213146c3869b0c5608c46bc838b02e2057c4048d8b1b0216a41ee81b7039606b40dd85bb06ae360c6b385cb031e0ad43578d6f10c615fc0fa86cb10460fbc65641ad82e2011c0d641b782e2210c0d6c357017506863568998826b04d413b407f892608ac1168d6b056201fa0c5c18b1aca0acc6b6418b859a0b046b0417f897607a40c5817f1dee09947bd418b9c1209946f0417f85823b841328f3682f707dc420417980f60e7a0bac41d0b4a17dc1f740ad815a2662093c75106a60d5c125406f8a96140402f812700de1b541fd400180022fa20aac5b10b663e0a0a6d5730a7104fe2a2911a827715cc3ca40ef83b23862075cf410582384a065cf051bd20b0479440bd817a015c098813f029a211c9558601000a017c06584c081bb028406140bd80be52ea035c0bd00d6414c05f406585e20192062c05f2891005e00b822f17dd01ae06e8501017a01ac69c80c500be15742a486e908f603ac23a8757109a18bc12b92b1072618f43b440ddad3e0372075c1051f8d037623a80dc81c70a2451a40dd80d6140405e870f08f6455c06e8fc70a4a4ac433680eb1ce603bc93184f681bb140405e806b1a720314387805f0ad6041412d82570b8a18fc06e86d905e21cf41aa963681bb01ac06287132c2d01ae28080c50d7a038c05e870f00be15743a5854b209e184c310838523564acc37186d5167e062c9ee83a10cda3f54083810501fe11d41fd904d0bc210242ef83450402069c120806b09c246bc1ba814701ba09dc09d8155149628f4aa389d682ab226409096dd13a904ee4e98899146103764e8813314410316387963700be038c7a69155018a140405e87cd1a72037409d825308f62eb209dcf4d017a031431e85d508ea1a3a06ec70f03ee181430887572db6094c35c872a818b45547a680e300be03740fb86050c221cac062811f8c7a18c412940c581c63d3406e86110cee45540fb87cd017a140402f861d215e0d8406240dd81ba3d3405e870f0a02017c3ab903d2562227c39f8bad20a6160c2c2825b04a60f9405083611f320c1206ec70f017a3d34307860301c6189c33b872b0d72186c8aa85010f9a34e402f825304ae04ec06e82d90c723f1a06ecf4d01c6455430780dd0ced038e05e850100be06440ca801d018a1b8c3e640c59a72094a05ed053018a038cb4f847f017a018402f915b02fa04b4240898e81df4fd406984f681c7038c05e80ee81c71c3cb4e86810cfa16ac27a80e2818b02f428080c501de1d3423f899681df11fc46640c58e1e140402f969f0eae414cb4e86810cfa03141be806109ea45742938c710b56038e2c38f4c818b02f423f8988817b0a1cb4f80ef0eba03a4062969d0d0219f407186a70a02017c7a680bd256d038e33e86810e1e140402f86a3281a197c7a681550db21a32062d69d0d4a03a423990531342038c38784790a0203148ab811f02ea55ec6d88d09088636da0bac11f01d20184b6d805f04b602841b08f992cf1047e82980e902fa047a09dcf49158e3d3208fd69d0d0211e407484730e1e140402f855d1f8e148412b8ea50826101427040ef88e61c3c280969f01de00743ab874d20a6277c0998adc81df11e406280e90a021b5c515833f0e9e174a06ec3cf023d02f617885ab003200340ca80bc818b1c3c2a487e723762c3c00e86088163152c002894a815b02c41bc838f015a265c02b874309e23dfc43790650c9e57c2058c989093a) (q (ReplayFast.packedGroup 6 0x16e00d8e64809f006c230403b80361df2015c02b0e6d00ce00d82208057006c0c786170f3e0e3400d80f304a5006e039805700560e2c019801b01be2a6c2cd401b806601cc00d805700560e2c01d8a9b1e1609846d081651cc100ee039801b00ae00ea019c0730036015c1c58033069200ee1de8084806701cc02b838b009d006e03980570076006c1c5805f0122016c38781810aba1d5c3ca8be10066373c0968801102613f48f5936d1c8213840db8131049210f2019c07300ae017c048818101be0d4472d817105820acc7428e61006605b2048c073072a01cc02b842302e202444e889df0d8e06fa048c07300ae0c4c1ca814e80f74a9c7d140738122063c039805f00f602ac0c0809100560e2c3d79704815701ec0488073073e0e2c00e8171025a02ac0ec834900560e2c7848d6f1e161ebc10f407b80e601ec1ac8091073e00ec01580cb0472300427382730ee202ec2e080091d4e11dc9d740cb8122063a03dc09100e60e7c0c7877500f502461c580ed01e2037443580cb01ea024410d80ea81eb0e2c06e87df0b0a162a065c0f10716037443587df0b0a223c01581710556032a06ec0ed01b903c61c5878481db01cc02f80ed162e215a076c073073e1dd41c58425007600ac0b8881d06a21c8c07880f701d903c6039839f071610943ba8710815b19748fb407b805601ec0b84073807600140c7810500e500ee01d80ad00ae0336002818e815b0afc01d801b1a5a332c06680f1015a25ec0ee40cd80565c0402b40b39f9a123c7f5403b895600ea039c05700560e2c17b842501f500ee015838b00be061c01d80730492109417b407382e20e2ca0d830306a2013e06f834880770e2c4008f98803705c41c5801b0076013c03980b3019a404c12740b382e201cc00d88110166006c0158f0b06a2097c7a740b382e201cc00d8811005602cc7518351185902ce0b882c9005637a4039801b10220d4412f8e0a80e7013c00d802b071609242128183009e09241c59499005602cc039821b1e3d02ce0b8804f04920e2c212886b01220b3415a803b1c263d041cf835b031101ce0b8804f04920e2c212886b01220b3415a87df0b06160401d802b003a086c34f8de91e0a0e7c1ad822b2c7e01cc00f404f8076006c059802b0716357c6b7804f007a526412e8d4d03d6536439b88f2809f02cc00d8d6f02e20e2c6a282c90562346c6b38113181d00ee015803b009e00ec02b803d017500ee02b96fb0076015c1c584250056040417b409180563ca410d8f948077001406e80568037006c048803b00ae0f4407d40dd8056316c6198c5c807705c400d80dd0076024407a8101060503ee015831e81eb0d4400d80dd020203d41c580df1b260d3c0f795c281bb00ac1c580dd06a2037c1a781ef0ba1037600d82bf012200ec28640918716568200dc01b00560e2c02b833309cd00ee01d838b01220d22066c101057d02461c5802b00ae0f44199831e807700ac1c5803b00ae0d0c44880dc807703ec097803b0716033400d9011102604b4042810f09fa1c3c39a84e10856024200dc38b068a00ac0fa801a81f73ad407d83430241006e273801a82430e2c096808501be0ef409840fb9d6a00ac1c5816d00ae03763c284e6819b157404240b3816602bc01584e7016602bc015801b80360952059c0af071600f405d801b01662204066810705290336057803d0176015c15f838b015e00f405d801b0166220414a40b3815e00f405d802b03d602cc76e82671b3e394407d8057057d02ee1c587b1031d02ce12e821903d600ac13085d11b36390402b805f02ca061203dc0cb043202ea015c07b072a00aa04ac6ab00fe007a015c07b00ae0d4c06f838b02e208f41ab8095071601ec02b835301be0d2403d835300ae037c1c5802b0dee12c400d824315363c8203fcf931f1e1a6c7c6402f805e219203dc0b300f62084059815f00fe2ee2059c07b005501fe03d802b00fe01ec1c5835301be43f41da407f892201fc3bb80dd26a61324093407f873e01ee00280b300f6057c226807b02be02cc090838b003a05c41c7835706a60d740fc807f025a05e42488837095e13f4372972d0e3502ce09080b302be08540a9815f06ae0284066415382be02841e8876706ae1432090c07b06de2ee403d838b071e53e41da40cd82e222ec408407b80f60d5c0b880cd089a105a066c07b06ae05c406680f381421d9a048c1fb012103366ea83d10e3d01ee0158057071603cc0bd807b0f22033203dc6ab00f5033601580f307a2015c066874702410336066802b01e60f441ab835302e223dc0d5817e819b0334015412180ae55ec25240f3871600ac02b838f06ae0d4c0b883d902f203cc0c588750d56015c400866a81e70414abd40b3805603cc059805706ae05c4090873710ea062a090c02b01e60e2c02b8343036902ce02b838b0f8a07b405940f380560d5c02b8171061e2e445dc402b86a6037c1c580f3047a06cc079823d071617d401580f306ae05c447b80ba81e70d5c0b8850507160d22073c63d0ec5037eb6d8084817b135c2ef8596810b02f402d8085033e0e2c00e80aa817b016c1c5801d010a02ac515805f0909021602f8379017a037c073808514a1039e1bc805f09d6039c52c83a70f9d039e1bc81712742116414640df82e2017c5119453144902f60b887a90716) (ReplayFast.packedGroup 6 0x8741288a3a843b28cc4ae93a4841728bc10589d314620ce410e8a3b0dea08943388a34843b0ce436284e90e06558445288031db2087a105c9d309f215242b7817703470a1c4c54143800a061a055c0050346050c4fb83ab015627bc10589f3064a13bc90d8fb9051227d43d581c71181082e0d1814313ee1c2c1d580ab13de082cb5a89f48417050c4fb80ab13de082c4f891b1119242947d1420b8346050c4fb80ab13de239c86f89ed0a7e3e9cba2886d10de27ac84288150bf211bc83e89e90a2e356c1f586bd088a190c01d41c78d7a09ec4574143838e00140d180ab13de082c4fa93a510da200c10e89f30672050c4e58251a5ea087a10ed69f034602ac4f7820b13ea4e944368ce91396563c8c589ea8417068c473821d13da02ac4f7853f09e242b44388861219a059c12c827b05be1e944b689f2834700144f3412189f21524065822a8157001405589e7024227dc3e6806b0d7a27cc0d189f1041609444c1847b13d233b419c91cd1eaa27b4377834e84a3001409089f700d627cc0d18250824300144f386f5000a0484128c9e7053a27c2090c12108ea260a090c0050f0e279c2b089eb042604844c1841f08f645044f44213800a03a43dc41a3815611e44f488e70f9a031410e875504f21af41a589ec815702ac0e3800513ee1bd44f340ab800a279c03580ab13960ef41a6832b1a8d02ae00289e700d627cc4fa8339038e068c1a683a508e602ac4f5875b0fb6563a0e3c9f10347001414489e682ff0014515415f800a289a06ecce3038d023600280e9030e2aca02bc01d00ae1d34387806b0aba01848c5969d2db61a0433e808d256e1ce430b86a301ba068c304812d10220984121854f192d0236b6d969d00ae1c3c00e815f0e6a193430b86a306c206cc046824282bf0014035815f2d3e0b220b4c00506890596002818702d9057e0028061003a015c3a686090e625b6cb4e918b00d604d40af8345025a059418181a90aea1c140b2855d0a9e325c0b4415f86c245e42c781b280af057c00e805704f60b7a02bd18b00ae057c28184fd00d60184b4e866d04260df402b815f0a0613f4387806b00c2499419383a102fe0f24399881702f621143678aee84272bc457f8e4915f1015e8c5969f0eae057c27e8061003a40f41d080570a7e116c1be837b05be2a1c09c8af480af001481e83a102be140c27e806b00c2007402b922304260b7c096818106f6094202bc2e306fa015c576813915050b8e18e909082bf13f4271870f00d60184b4f87572302057c17482e505c50ba600285f085cb00143ab938715b23c6453f42e3800a2b9c9928ae482bf001438796370cfa1a04932969f00d6007491188af045a060433c815f06c2203216fc1db244600ea16bc65501010b5638b80810da10b360d28924826b001409a42cb8a9a1a4a0d0c51f0341039e7f583bd01ce054a0b2c005077a0602066c4391de5015e42982d32409001602b80cd059623dc00281648597015c118c0b102f308c40bc80f6846308c4a8b423398420bda00dc01b0465020600d80808593006c2bd406580360192160c01b2ab90afe00d895682c3006c0b042b580362aaa00bc01b002d0ace00d958c829b006c0a642b180360dda08fc01b023d0aa600d8590853f006c348429580361792139c01b0c7109c600d83b8822f006c08b426580361e2a03cc01b00f1098600d830c811b006c046425f80360c2a12dc01b07d9003e00d800e84af006c1544255803610ea129c01b0c3d094600d8e62849f006c86a424980361c92122c01b0d81090e00d88a8847b006c45142398036354a116c01b0e0d08ae00d864a8447006c9ee42218036095a10fc01b15f9087600d86648437006c3fb4219803659e210bc01b04b5085600d93d68427006ca97420b803637d20fdc01b0f3107e600d8b1e83e7006c12841ef803641e20f6c01b223d07ae00d8ab483bb006c6b941d980363afa0dfc01b0efd06ee00d8782836f006c3c041b580363d9a0d9c01b04a506ae00d8bce8343006c630419f803638d20c5c01b1985062600d8da2830b006c6bc418380363da20bfc01b1e9505ee00d8f7082f308b406d417180361e320b6c01b1cd5059600d846100ad057e00d833482a7006cb5e414f866e0cec51441318dda0e22097c41109c2019c2f3412780361cc43be41218d5a27da06bc01b227502c600d8dd0815336041118f1a80ef085c78d402b80ee0484239802b08f203144c5801b0c8623344c686650eaa035c4c74077816200ae03b812700ae02a40028995132e11e419f802b0dd21b9c32783f7275a3e22093c12100d62652090c1a1131101de03b8697006901de03b898880b3006c02c40fb8236084a07bc01b1d8903d62b990aa81e7497cac740f1803617848878199043903b620a8c9281d70b6467240df8f3e08fa06ec5b7032d036e00d8f6c819704142b740bb8782061c4bd8991130202ecac8899481771d5c144899323020b5c4c04035932602ec01a89968177006c356899900d60c9c46683c10c6a11e4332952f06924eb47a840358036264c356899900d6265419383c1015615e44c09097069a02ec01a8e6a81771ab44cc837f0c1902ae00d83c1035a0d2406d403580360f040be80ab13320ef401a40ab8ac21e1c3568289083d024600d940a810b006c2874073803636a202fc01b2bd1))) (q (ReplayFast.packedGroup 6 0x3a409089db006a087c20a82a1067242b4436887110062184866870322c63f3cab0921d00a20c5a090c02714a6005400f811d2356296cac8815e823b057c0138a530a7e007c00a874b123e0ef44ed81392b22290406782152566292c34486871f4e1394116886f029e190c40a847121d60322028c5a30451009e0af801f002a152c23d80c90f9a1af40358a5b004e22943e588512752403481b8d5b0156046c0368a4b2b9213e425a82c31fb20562013c01f1576276c674972108ea290200ac01513b6082c00f401594ba151c0af801514b6009cac981ac804f057c52e8547002a296c1748557004e292c86b841908f60322013ca5d0a8e057c00a8a5b05d2055c09040159242247452e801f00d6294c7d0886d19d20c3415683a902b605740a4814b0d060c9c00a802700a204743d1430d803e01ac52981ad089e0ea422d412188f604820a7c5190a124152002c005029d0a9600282a484ef001413b430b800a21a2184c00506550a560028294860300143da40c1800a030217dc00506010be6002840285db001449842e9800a0d7a172c00515350b8e00293d0817f001405f42df800a29b216ac0050f510b2e0029000859300143e141f9800a07e2163c00512c50b160028960830300140c042c3800a0d22157c00514f90a9e0028a8c84f300145124261800a262212cc005069d094600289d083f7001454041ed800a0d320d4c0430185061e43b8165840202aa054c3bb083a02a2077c005145902060e781e101dd01ce377803a80df0014235806103da01bc774818703520592037c1ed03b600ec370846b003a185c17c80810cfe085c116806f00e63ad40fd8ee9090507ee955967480df076c235801d00760be433f86170dbe0b540379089090507b60ed803b08d6085c0f68c5f03ea041c0ff41ed800a076c1108217007611ac00e84770dbe015c0fd82510c2e0be40d382d5010208b464385df00e6019427091af0faa08340f6865d077d09460ed822108d6007401d86df0daa02ac12882590bfa0f4a12cc0810d5625dc2f0822c84a3001423583448107020c064423b800a23f210ac54d0dc206fa0ffc0051cc205b40ff8e2d058609da0ffc00502da07fc162827683ff00140b6801d1b9e204c40080470042044c72d82af04ed06a60b48e6105860b1c1628e2d1d0a54a46e740f3868207fa067c215097e033c2548214819f033c23b8a42819f08540798a550272033a079c215019e0ea40798a5b08f211fc064937f132903ce0798995019e552442787e125fd03ce10a80cf08f603cc06440cf819e27742288fdd0cda3faa067c9dd047629542288215019e296c0d48258819f094452a847d019e26520d4c6970351033e067864684b35d14531425194aa0854064803509da298c1d5859908aa15a211dc21513ba08ec23c80350dea298a11dca5b051208560028a28836f1d440db40f381e61bf2049c0051065020e1f58a22806b03240498083077a085401a823b232e479c1cb88af0cda1a1477486bd147e4b64524423b806a1b340498083042a0ca40648a530e0643c44528803046f087c1508208806b08540498083006a032452b8abb132e087c15097090f96200c1044215843e0a8404980830192082489c940484130ca497741a99cd2054a049c00501261dac4c44093806a024c064418d800a2882049c00501d2024c820818d08e633447e6854b018e1444522418d800a5a7c5144093800a0ef40498a29235605fa049d23902bd00d63b580c9043e0a8411b809301060ca40c680350e0655bc45288031a9506363b58237050e024e936800500d628a400284d309be0ef4906855d099a0824035818d015626a41a6832b0126464a0c6c3bd042a039c1cb81a902a6083c26984df241a157426682090e2a1bfc10f818d077a3fac26f920d19e6054a0c6c00500d60324a79831b06920b6c0c69471144508de9368005077a137c0c38fac835f06bc10b420b877a08547dd8fcd01ce03641cc4197844207cc0bec5c10cc104f6002813c81e342dc0784083ad3e03240be8197010629542768f7f10f2207c1f84083800a29541bf837d04ee1d5c0a883bd2cb212a49d28871219a020c14480ab054e296a0cbcabb095105f60be8197124e298452a87cd018a16f4073419780d65ab452b417d81925a7c53083bd097e479c3368685128104f611b80aa81c70d0405540c9819209ec0be40c9800a065c071817d146a28ec09e80c908e601ac51c8a2f146e082c194870302ae456cac796c31461080e1be845a827b05f4774813c81c705f4071817d0dea03220cbc28902f9063627c818d0a922b4c37882dd032e03d42b985d50476080a0bec005143d048600284f90a92422c8ad817d190604820d1c6170682069410340c9800a04f451c80c9146e068c13b80572c2a28ea0d1c0c9146e24040d18075044b0a0405541a3827a28e451983ad147504f60648a33120228dc86f8a3103461b8c58382bf106202ac32986d1027a188c51d41a380ae28ecba28a2f050e11dc4c540c99466564400280c907461d5c4e98151077a59643818329043e0a8438c81a304f60a0418a80ab100e200c15387d3114a0d2439340c98e3228cc0648a36843b1c047dc955f04f61a52064ca3b0e0213bc1d590e51f7209ec51c955f01921af41658a308417082c5178a3313a60ce49d2886d1006) (q (ReplayFast.packedGroup 6 0xaa0bbc1770055036606c802a81ab035401540b7816e00aa05cc0b9005508be2a3927e845306541864127802e049a07ac19501e9020603680808447005c35d4033876200ca0a7c14f2e01087629f919e8407065424f41fb802e1c220aac5a702a9039629f80e483b7005c1324135802e04d20bfc17f007506fe2dd973e836f005c33341a1802e096a0c7c0170cad05fe00b81da82e3005c32d416b882a0fda0b0c41507f9055e20a83f881930fcc064414588de03220a0c42f019104c621880c8822f11c4064410b88520322044c0890191040621680c8819713ec06440c388160322058c503019102a638186b6813f0e9c13c409da74a13c41b94085864e021204ac37f00b102168bb907e8107005c384822280f332b45528cb480ef186c0644073819211ec015404f88f20322019c67b24a1007ead691cd004e1af43e6401ba556012c2e39419003e085401986e1096e0b8400b926f0482006c2af852b0529006e00b804b0b8e506495580330dc2007c10a819100f23f6427d84270036401a019c01f002e04c2007c017001d007e2d692ab1fb213ec02585c72832064401680170066003c027803b037e076c294874b00e6069400f80cf015617b40a08f5480e74aac7ec84fb0ffa2204102801b2065013e7ec85c72556064400b800f0096506427d8033005a308c37782050bc6178417291c3009e076ca75801e809f470c04a4033802e1b8403c873a805b00fc1598033005a50ac87d804f015601cc03b810100761b8412c964680ef50ac016821680e700b4a15803f002e0952027c02d285600fc00b82550a9a00b401f808923ea49ba019c03f056601cc016c4312091006e97c88fa802f01dc016804f0036005a016c02d0bea05c200dc01b2df500b600d96fb0592055a00dc077005a1aa400d8245006639f403b401b820a006a019c0b100ed00b600d8105005a013c00b8076805b00b403b824508fa39f2016c03308fe020c03b8e7d005a0582041c107003500ce03b801b0302157c0ab402d80b203247ec8e7d0151006e01682f7005a006c47b8032805b006c081801b1112042c016801b0186010c18f402d810a006c016887d013e0274051804f184210942e082c92be622e42eb8fe32462032c14d402d803600b42ee8145019100b6027801b18d61d4418f802d0105006e252804f022e5c0400d88c282af013c0d088c30489045e5a480588217028445640939f1a024667d841d1f11020e02184250592228203bc1b7009f013c1178058809f09ec048804f2df615342938105020603e40b580930ee631ac5e388b700b25bec03b808502e2020c6108b5f2552033c5118365065e51f2049c03311ee0bda027c0912df609ec0278105020608a404988f70461024e02c854d25865bec03b808502e20b7c6108093019e0d0445b8e612b62332a027c091009e153402282b2809f0244b7d827b0a961534118804311ee045c02784710c861dcc610810516be033c04981fb13ae4cf41574091831e055c2a5854d0ee60914048810b255639f42e08d831b0201bc23e80cf01921c7420e826d1959055e13e802a828b1aa4153407582f208740c740578a82080a013c02700ae277c03a897b14c901d6146817f00ea1bd452b40758f0e051202bc15700ae01d466a8a5680eb015c53282e902fd015e146802700ae295c035847308f2033c52280c90aa6024c0154057851a05fc4979591019e015c03a9556851b2974144817e804f05fc15f8a570302050c0a28289004d0516278817f07462994146870b04f60bacaab82ed019e185c0a288c510e21d4a0a2c327219a20140a29683062a0c6403682b9037a22cc13b42ed89e2579c02a42e9850e2f1215fd55b02fd0af623f802a856b0ba401590bb0aa60ce40c6423d9a06099c697412784621e6c0c7406f80de0af437180610dc200ac0a1812d1b9e0a1c176406f857e08f4093831100de0af4370847d020a040c06492c1054d08f6188806f057e0af4370831308fa0324960823d0c2e041408182a6847b01bc37182b504790c4e15e86e3028607fa188c2bf057a1b8c118886b031d0afe15e86e303b60afc11885f504890afe0ed82bf01610af601d81db04620afc12285f50076194c32c81910da2466415e42bf884a2c1c61042b5856a11dc15f80570076083c47b86fb0d56040c5518186857b2c1c32c865303b622ac45682bd110e22f40c341b18362085a186c637115a12cc02642bd8b6a17f42d586d105790a9e6808cca853b081c19680aa85371344016945e84c35d6c0644233996a36c420e8db48317062c0f3805a845b10dc06442298462087647b804e842b0bc41fa41c7835a0a6c0e3420b831632fc65e8cc51992331c316869f0069071e14e82a682b3085c2de81208283078c0a04109821220bc015414f84660c7a09cc47d0191005e0f9850b002e230a098c1ed034a0b0a090c2172a0a07ca08ec46d019102fe36482288177101c064402b817600ac09040bb817609844c88999017e0eb44cb40bf823a02ec13088cd017e005486f898f13322644ba2898d08de03240e38852817f1a5c05f411d823a048600a828904c1047605d82611322033c27789990756087429d876e817702ec130405189fe032201ac2bb0b521d7c0988650802b00544c94027806a11f400ac02714a6005400f811d2356296c277815f0a7e) (ReplayFast.packedGroup 6 0x72418581cb0b9200940a6816306ce128c9d94025809e016c01283c3030500962d391ef0fd21fac3f687c70f82219c2f9871905860ab403c8275004a000c0918d8c80b70f0c0c2404f878603da01fc03d005a045a01ec04f007a019c002805b0046011401f82a90182085c14e85bf02d6126416182ad1a5a373c7168e7b19963dd413a87e9000631b2060c05b008a00fc016808c80b7013c060803d019e019c0168005239e026c0cd85c30562473c0ca8259042e3bb41b085d901ae09e415a8250809f030401e80cf00ce001400a85eb009e473c0cd91dd0b3e170c0b98277060e0c141b081ed039638947368e791cea016c1e1875f029d013e0228005042e00b45a8855b007e01140608067000a16fc0b5804f021212443a8854d08ba48fc29c824f0dde0432060c0050182046201ec005007a03b408cd1cf036503b601e8005018301140f9403d80ce001401e85c3033605ac00586e9284e030201ec067000a03b401e800500ce0ac41b0802d0156062c1018391007e0732076c2cd01d900f601e804500ce001410b85bf009e12dc0b540c1843209dc3748304807b001403380c1023200f413b41198232086201ec06702c20b3401e4119855a509c2b340c18232055c1b096db0181055e181827702c20c1208cc20306c20462076c56704ed019e07680670092473c0028157016e085a0abd1cf013503b602484ad02ad019e02491cf013601240cd85850b02055c25391dd01da473c937802d000a06a412c82171dda040c14e80672a1a07e2033c005053a0c6c0c380490336162405681b3042e02bc14f858102ae129c24880ed24de009c1f4923f033e01a403384e12a3e1bfc0dc80cf09e60be47bf85510a82561c436886f22ca2054129841b08921d7c0d5885c83532d442ad80150922009c10b8103053a061ca8f81b9019e06a402c41b986820bf2060c0c11cdd04ae248812a835317ac758409b800a026a0cfc59d088209da0a6cec91afa36b47bb8cf50143026413a4083801e1a24041402d800a02840d48015005a053404d82170366095405c91dd020a067a0a6c0a1000a06a400a854b0ab216fc0cd816b00120114024849103e62b4cae4876d04ee08641b48361029a0a2c12a41af8ce603ba050c0a1002a06a615e8473000a026c259819b000e0024022803f01c2021a04dc2170366011404d41618dd20582050c697000a013c2df85b9042e06cc02280a1190209540258103033f061c0ced1ad127d013e0cd80450241012e08282170b7e0482002c5c70096066c002801b809e01cc1458014800b00140ce801b004e09dc02585c707d2066c09c802b002a01641be8279031a13c47bf8649287a08720cec881022e07fc0fa808d1dda4f9a0bad34704f1001600d8005004e05d40ce81a50156062c65d969f01dd06760ba81a5015605540d285c70096066c09c8015053202aa0c9ccbb004d05d600292ab0a92085440d4005a556171c025819b0ffa05d4002418b830200d2002c1a5019602ac00282c90dba02aa0bac1a503d904fe067802714460c0409f4155822e00d20a7c2d1203d04d60278014822718fc9d7822080bf009c09a805e821b086413b40eb86c207ba06fc0b9035d00662398014801b00640068c8104bd03762c08a7a811f12640ba407f80fe1aac00a407182aa067202ec1e1015500f60558035806a01740e5807103aa00f471d86a9027900f6038803500ba565c34581bf1b7a00f40cf81cb029e190c1218221055a0bc416c92331c7e38c471b85a90ebe126c35786d3113a2fc202ec05d039600f401a86a90442023c665403d807a332c03881d51c81026e0508c80807b00f403895d0807b1a2c01e803519be37b401d802702da39fc3af8e8480e300d404d80350bb6072c7f38035021201c40e580df2ea1026e2ed81cb16fd01c60e5846480bb0a1400a4035806a0e1a021c11305b6303a01ac0710396037404d803518421704021814f10aa09b4084404383960904921805c806b026c0e58035173224fa01ac0350aee026a01ac0eb0136037403881cb031600d45c18108806b072c021823f2c9a082c0f38e751cf2395c01a8e4a81d7072c0a784a5014206a204dc07101ba026c0e98eb50372064c08681d701d638ea01ac62d0069043673a80eb8ebe00ec013409b83a63ad40dc803d0326072c61085c12a1254ac13682ad07c2090404d81d7044d026e7188d1f1c5e1abc086809b05461ffc3fc87c11016593c14b838281bb01c40e582d901d6074c75a803d0372542406e41b99c7e075c73c40dd80e20b640e580dd19ca072c16c8881037239d469384431ce106e60eb8d1f1c6e110c71d40dd839601c416c8043037216040e380dd03a7074c0f3882481bb16142c080dc83a738e40ea8cc4838f072c8098b7f07c2064c16981c70205064e0cf81d700b5022e12c801480e3072c03881e503fa075c71940719cba078c0e98cc516d638e202ec193049a042402e8b7f007a09c43a8808b00e204e4a80428dab9609bca30427d828a0052132c139002905862e1816084b7045c4bd415f98c6022a00ac15f050e0052074c0e90915022e074808a828703a424340e181d2038208bc0e9028500ae08b802a827304e40154089811200aa12cc4770055095623a802a81f303e401540ff81fe00aa082c105005503f607e802a820f041c01541038206)))) (q (q (ReplayFast.packedGroup 6 0x114a39400d801a002a008c0110066002c1288035abc209e2008c06b019e0044019c28700150046005801904a206342a98134801700cc0b6809d00660b0401a802706fe0df40d680110eae002c081825f008a00f402a82f105b20304026403d84be040408f82170ae6028201ac00b01ee3ad408180f48017099404e800b007a00d40198e72807b00cc01e403587d200cc01a82a700b63a0a01ac033006a02ac1f482a70066027416081f104d23902008c01100da04bc52c406d80220274086808b147e027c03680270e86457c132406d813a043403780cf0e0209948f0808b147d0046045806d00222754523809d1f46434c436406d81160994008806d148e03e404e83ab120e157c01991f700f6135429185330a6a18fc05180ad137a3f8c17b80b880db004403680d9148e02741d580d50226099403dc70b120a24242af853f0ac213b47d18b3526b643e443788710a2e1d043a48151004e20544308c79002e01bc51e80cf07d64b2c7f7844480db14fc04e8033021201b4193856280230274019807b018e02fc084826500da3e8c43890cd206e004406740bf8a7e02bc04e82651f4621bc40a844710e243340088327019e40dc20e966c80f701ec13240a990da33a4b90407b80f6518204ec08b04ca04bc04ac18d04f213b42b4886d108a518413792be80af031c7d1886d19d22114a30818d01b20944025c3af02b900ce01980570096022c13280ff280a21b4422818d28c2572c069866d1f6a0942019c2650096501443690850116015c0778033031902161d0839a80af012c1328fa310da2114146804b0ac23e8c4368803010a060402b80cf011608dc52340858096015c17680ce80af012c13280118ac201bc01385410746025404e905f00ae01b400880aa809704bc0254061824e0912022c0450361015610780610441012e0c080c300aa5a7c0378a59004e1d0c19383a72c2a41fc83681ad118a0dfc40281932c8202ac0de81a5009603ca02ac1510186033c17a8055077a1d5c10f82a12cb2082440388030fa6205c452900d243a0fc414092cb16f201b413d80ab0bd222cc0d640558186033c19c82f514b215543808085075601540d6946b149212342fd8861219a201442f8fab2596403490e9641083602fa02ac3ab0672394c02a83f1118a02a44308d94810b296404280c281cb079c055408585ea033c072802720ba06b43a18339074e021483682e70fae45a4036837f037a07b42f488b2818704bc13c4023818608b200ac69700450046008801481d31a5c074413d8d2e2d4209cc697028504c634b9414825f0af400a406f80de0052095c69702b1048634b8120824b1a5c0cb411f85ae005208cc69702f903c634b80f0822b1a5c09e410d8d5a0052080c2a9002903de0bf801481eb076c00a40ed8d2e4a22075c697036d037e34b823481bb1a5c0cc40d78d2e4542064c697045503063798014816f1a5c7f240a58d2e5ae2050d5310029026e34b9500811b1a5ca7240878d2e53d2040c69729e101e634b8fca80cf1a5c73e40638d2e46b2030c6550029016e3538014809f1a1400a404b8c2e0052024c6970d1d01162598014807f3ac40c1402d883a32b2012c28904f1008e2ea92888017005c04a8026801319d40c640078016006c004809b000d00460d18060801300245e3800b026202340034009801603240048007028204c40028023030e3bb46408011087e1032011c00b0192124400481450ab616fc00381410262040400281f304be021c090845d08c61d4463c800f030e182c2f1812e8013002c098800702820014004802303e602940708063030d008e003800b02623bb4004c11727cd001e004800b026205040118005000e02ac0e78081174900260058009000e070c06e81c48013001c0a081310202001424880ab1636547a003c00b005604e40a08131000a080400381b3235a01fa003c0070b86002c0028131027200ac0118141040200241ff8fc1004a507c31885e1049500960058023028204e4a76801480430b748d7942700264eca004c5c30012011414f81f3042e04240ac91ad286a18dca1b876d0ee603d40a8872f193214e2003c00b026200140a08201004604e40158025005a0c140108007008a037c0f98109216e0dac1b08bbd0e5e3a0a010c005004a00b4182800b02620504103834104023f040118139002a00ac01f8109016e00840028025005a0c14005813102820b2410081010026125c08a93b2807f3bb403181f3054a0842016c025001604c40a08005040201240168eed00c607cc10b8211024a2d0a016c00b0262008c024802d000a050401282c904023f0401581390202042405b803f0026043c9d9403f80920054010c021038253b408f868e805b125c0954025801604c40028141040e08040118139002a00ac13b80250ace00b40ce81b2805b09dc2208bc72a1a08e4a72402583e6085c084863f0b7e50dca1a806302421d440a881c918f216349af80eb061d008e0028105001604e402580ff00560504098821704be07cc0c391ad03f61cbc7c78cfd1dae36e40508d888017001401e803f020a085c8e780490b7e05ac011804b001608e4a35827705560862011c005007a00fc0828217239e00240f985bf02d6124424c80490046001c07f8107005a1a5c154825903b61a9414e8187053e08a40c0855f0386) (q (ReplayFast.packedGroup 6 0x72c06b804300e21f8c3fc86bf004600b40008f3d04c63c7c1238d83005e000c151404380720094768403d868209dc0f582d105765434754402d8b6216bc76540238426009c1438021003a00a4a2d80e9004500a61718a2306821b3c13b40238396009401c802101ae009c00e80290682008c13b4029804e033c36281831f0a541c768402580b60002011c6cf0049000600e80270136008401c803d01ae091c079859f0b7e00a413b864300020a1c011828301560d0406782e30032516c02281171ce5008e2a382870066226c852802d004601ac077870b017d000601482770c86000401988931136211485288390022010c2a38fa7005a09e41a0807304aa02ac063818c8053035c12386430d9e1b1c0678025000200cc449889b108a4294021837d03ba07640da805501a600a40c440439446516c13c94091efe00ac25e91c1031900961438a2328b613f425c8043004900f6013803d00a601661be805880a700f401380210d8e033c367808d003a288c27e80510972429ca8682728087010c08b844080a3035c003403d84ee004401e4045804e033c17186c528b6055408b8592807b00340f980af0042035c3218027003a02e401e91cf008a20546298a2328b609e49d2887301c2225c1a080a1019d01162a3886f005a010600980e2807b009c2a3802b01ae0c6c0c68439043620f44018845013a470413584c3275500e604d86430bd2028c2da85950c6e18c40068039019e03dc0158011001200cc44a916280731cac00881131e4e038412e81f11df900b606782e3012e516c13c40218042004c055802d0b6a07dc079402d801a004c0558021003a00b400080f103e618c40f48110805b00747c84023850e00e2010c02110de008c01680ab00aa00e67d18278805b00b4011802110de229c013803904ee0df49d2827880730d047d580ce805b00740bd4023803a008c057864325c6035c003945b0022288a011c02d00a2035c123809b003a008c08e80dc80470444a5a81c9000e008a016c021114e0c6c2f48721019e01dc0704021815e190c1178026803b00b401081f701ea02bc35e831b0bd200740678721114e009c024822e805b003400e802d0072021c02f8103000e010401e807e8083009c029802a807b0074a7c8f2b007900e6016801d001a0bc411880410b7a020404d804500de040c07c8007030e00e40e480692ce204340658022808300b4006810500c500b6020801d0042021c07a81e929f203c47958027009201fc77c80d30059010617880f48073001c179402183da007600e82f106821cc41648733004200e4055951f10ed00e6010801d05e20d0439682c90e6603d401c815f0205008600e82f106821cc460180210156322460181d116d6307a010cc8900ba2cf200ec731003a035c2de808d00de58e4b06800701be09dc03e8425004212bc020806480431cb4398873304323b1c8d784e10042061c08180e9021501f6396801d01ae16f40038277004e0234b06809b00f2190c35e807d26623b1c293805906fa0924077808504f101f607a801d0e6216f403780df011a5834b1c84af008e0196b1d80b6803b007410b802704ee012406d8ed5059e0adc70990131e81018e73f804d1cf500763988eb5003a009c02f8277000a01247c480db1c2633ec7c6837d01ca1c640e581e91df20b542e7808e80a70124049401d80ca3ad4398807f003a1cb4399863b008e58ec094812d021e12bc05e870d045a3f24086402581d20092016c2671b6d000606b824700b603ac2d381df000200a46c480071b02099c6a680630bc200aca5a802c8053026401740018002041c07e8d928003035c00385e901fe08cc06b824700b603ac0ef800701fe00040158063196a169c55080290fd61edc08f807d00a63412000c5e9196636bc6d98d07000209d207fc0eb03be016c03385e9024203fc74140eb81d6041c0338e2c81d7035c03380eb000e336c20e8ece824342dc0b240eb80b6035c12380670bd2001c01580eb0242018c28381251962099c6664125994e366493887b30f76402c11e412180b63b3466c8d971a8200c40f3872881d7019c07f818701d638a208fd01b005d0466003945a804b040400380bb04c1002e012800a802b0054005411584fe002a004c0090015044e0d7800a81d303a4005410d827a002a00fc01f0015040609c800a80bf017c00540cd819a002a053c0a7001503de098800a81eb04ac00540f38242002a078c125001503b608c800a81d703c400540e78526002a070c1150015037e3b2800a81bb03b400540d781d6002a06ac0df0015034e06e800a8193035c00540c78bde002a061c0c9001503068eb800a817f2cbc00540b7816e002a056d5ad00150296ab7800a8147029400540a1abde002a04fd17f0015026e04d800a811b02340054087810e002a040c08100150276a52800a80f301e4005408ba362002a03dd111001501be553800a80cf019c005406da472002a031c0630015016e34e800a80ab0a64005404f851e002a026c69f00150126324800a808b4024005403d8092002a019c6a1001500662f5800a80270a1400540118512002a006c28b001700cc00680ef001600441b1818c80230064005803304fa09e400693e3019e01bc185400d801a00440058fcd043e054c1de8feb01ce0e5c932820d009e03842b680131902) (ReplayFast.packedGroup 5 0x146c003802700921d84222844b0d7a0fa41f580af144622343e4927d0211001e00280ef002e0b8400393891445008613c8fa310da33a4128803500565c840c6401d84f214fc12880cf0006025c381802710da21c400b880310c243341978fcf1f56046c35e80071882288c00e816704ed007617d82a1075e0c5200cc2790a7e033c04b887110c20292009c0070459002e0068254800b001413c84f10ad221b4842808a800b003412a818d076201ec03940038016001400185470092004c00c809709de21c443082cb1cc239fc0b680d7000e39cc0ba830904ee0e0c04f81a5101e4e2c716401980260b1c16280050a8e012484a83af1f4621b44378ce9102a056c0258519029605240688445089600c405787a10f7a018405a4013819e5644002c0cf0006151c024809710e6225c00680050026004412840138cda3fac0088112800b004c0558033210e02842f4801101de022412880b30409000e3ae8001800a000402082768003000c0008027003a012406d8f9505a20b4c76a81bf1c25001600185e9004e0c6c0678005002209e42a3966c800b00440678019000617a40008027003a0c6c024854701b6008413b86c70e42229c40a85f920ca1d8428b8005144613a425082cf1da607dc0704005a8b613e42a483e9000a0bfc06140218032007408c82ad0002009c02480db0a8e033c00c80030bd2007418d8a2305c604fc2748721114e17e483284a10ec20e0c3a2880f1c021fec01b94cf1da60b6479f40198006000400c804f015500660fb81788007000c000801902f2001a00cc0750009000e0008027003a00440248003002602ac0fa801914460084067803f1f2a024436380cb0a8609da010c01d28b609e418d80fb0f91006600980190155000e07080270022151c00e831b0032288ca2d827900061f2408d8b7c8007007400c81cb0002000a00cc001004e0044024801d093200a47ca4003804e033c01f8019009a039c06d95071da90006013801d0c86035c01080010b8203b4037863300060094011802d05de016413b40238006000406b8021004e033c3638022805b00143e4854701aa069413b837d20b62944035879d14920e8484640258d9e008e13b81a50449000e010802700060004076863301ae001403385c1032200e4046801d0046011c17788132a1a09c2011c06f09721f2426680cb019e01e400c81131f1d000e01480e08003014401280390306008c06b80e10396008401c8025005a00040468027003a00f406786c70d8a09dc02180710fd21f1c01782db01ae383cb4281230006098c6038f1f048e360a017c039004e0084046802501c200f406786c7003a))) (q (ReplayFast.packedGroup 4 0x21c44308023001e0074003829102de045c00c802a80471af4331917b04ed003e13c853f0002033c04b887110c221b4401800501de000c013874b0e060084344868704760e843c9800f1446346413b8663007643dc111400f8342003a000c00501de1c3c01086890d0e19b400e800704f208ec278856910e6225c01191ab004e000406085e901c204543f981a7241a000426781370e6e16ac6eb8256804700141de80ee8043007400380051f6a03ba00ec00501de001c12d80d88017100413c8fa310da2114005818d00124702005c00b000e001407780d908be3ed2005c2791f4621b442284db09ba001c00280ef019a06341de90ab08d24832003c251001600d40058279000e134426e84cb000a03bc2ae801d031a02ec20793b300ae060422f8d8e803b09e412880a91f45002e00e800d0016008a003c021000e00740068023804e063400280ef00d6033c053807280430944003801d004e0124000800501de01ac067855d004213e42a4832f22e21f6c880814701923d62010c007003a009c00280ef00d6033c51180ad0239007611d800501de03140b8818f0ae61d2c09d87cd0a9601ac06782510266063434480830cc6288c9c78276800f060401082791f4621bc832881510da33a400280ef003a1c3c29f82510aba03a402b91010a32) (q (ReplayFast.packedGroup 3 0xc0588009045a040407e81070d6100262f480090181003613c8007001a003c06784ef0a7e025c4388861013e02ac866886f102a0014077874b002e00040c68fab21321af40dd854d14460b5424d8277088e06940578216801f0014b5680ee801b005c000818d001609e400280ef047605c40c78573001e033c9598009002a0034ae580b10e6a004c39e86e3011205a2007c001031a09e429f809710da200c422800f0742122404e400f84760014077818f02e215cc885400184f214fc010866d0002033c04b8873112e003c32180a1001a00aa007c23b000a03bc01086870d120004067827909de000c013853f012e) (ReplayFast.packedGroup 2 0x220014077800100d6033c0038003003e288c24885490cde000c00280ef000201ac067800700da05da001c01b0003001c13c800b00020034013800900064e92004c0010129000e024818d04f221bc40a821d07d221cc44b800501de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38739 : (runProg 6 (evenMask 217) (s38739,get4 s38739 0) p38739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h93 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s38739 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1038 u88 88),(R (R Z5096 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1784,Z6340,Z1784,Z1784⟩,⟨Z2661,Z7260,Z2661,Z2661⟩⟩,⟨⟨Z174,Z3774,Z174,Z174⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5272,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u104 (R Z2096 u102 102) 104),Z6676,(R u104 (R Z2096 u102 102) 104),(R u104 (R Z2096 u102 102) 104)⟩,⟨Z2818,(R Z7395 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z390,(R (R Z4154 u14 14) u78 78),Z390,Z390⟩,⟨Z1356,Z5857,Z1356,Z1356⟩,⟨(R u107 Z2274 107),(R Z6885 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),Z7583,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4751 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1537,Z6126,Z1537,Z1537⟩,⟨(R u113 Z2506 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,(R (R Z5150 u14 14) u78 78),Z1102,Z1102⟩,⟨(R Z1859 u40 40),(R (R Z6400 u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2677,(R Z7298 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5405,Z1254,Z1254⟩,⟨Z2178,Z6716,Z2178,Z2178⟩,⟨(R (R Z2861 u40 40) u64 64),Z7421,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4175 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u27 (R u12 Z1416 12) 27),Z5980,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u109 Z2314 109),(R Z6919 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),Z7628,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z907,Z4774,Z907,Z907⟩,⟨Z1572,(R Z6170 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2523 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5174 u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1939 u102 102),Z6538,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3881,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1317,Z5507,Z1317,Z1317⟩,⟨(R u43 Z2216 43),(R Z6769 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2949,Z7457,Z2949,Z2949⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),Z4252,(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨Z1454,Z6030,Z1454,Z1454⟩,⟨(R u45 Z2332 45),Z6943,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R (R Z7729 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z972,Z4859,Z972,Z972⟩,⟨Z1625,(R Z6234 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2555 113),(R Z7177 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R Z5190 u14 14) u78 78),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u104 Z2029 104),(R (R Z6598 u64 64) u128 128),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2781 u102 102),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4121 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1340,Z5775,Z1340,Z1340⟩,⟨(R u107 Z2241 107),Z6796,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2984,Z7518,Z2984,Z2984⟩⟩,⟨⟨Z755,Z4577,Z755,Z755⟩,⟨(R u93 Z1503 93),Z6074,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2435,Z6982,Z2435,Z2435⟩,⟨(R Z3179 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1005,(R (R Z5072 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2614 113),Z7211,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R (R Z5100 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u107 Z1818 107),Z6358,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2665,Z7268,Z2665,Z2665⟩⟩,⟨⟨Z186,Z3799,Z186,Z186⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5307,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u104 Z2100 104),(R (R Z6686 u64 64) u128 128),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2830,Z7401,Z2830,Z2830⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4163 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1361 27),Z5954,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2299 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3016 43),Z7593,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4758 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1544 u14 14) u29 29),Z6134,(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u113 Z2510 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1106 24),(R (R Z5154 u14 14) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1870 104),(R (R Z6448 u64 64) u128 128),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2681,(R Z7304 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1299 93),Z5411,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z6727,Z2197,Z2197⟩,⟨(R u104 Z2878 104),Z7439,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4179 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1420 27),Z5998,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2320 109),(R Z6928 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3078 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z922,Z4789,Z922,Z922⟩,⟨(R u23 Z1580 23),Z6190,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2527 49),Z7149,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z5178 u14 14) u78 78),Z1138,Z1138⟩,⟨(R (R u38 Z1966 38) u40 40),Z6556,(R (R u38 Z1966 38) u40 40),(R (R u38 Z1966 38) u40 40)⟩,⟨(R u38 Z2748 38),(R Z7325 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z305,Z3885,Z305,Z305⟩,⟨Z1321,Z5615,Z1321,Z1321⟩,⟨(R u107 Z2227 107),(R Z6777 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2960,(R (R Z7467 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z631 45),Z4300,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z6040 u16 16),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2356 109),Z6952,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3117 45),Z7739,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4901,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6250 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2575,(R Z7183 u16 16),Z2575,Z2575⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5202,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2041,Z6618,Z2041,Z2041⟩,⟨(R Z2785 u102 102),(R Z7368 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z353,(R (R Z4128 u14 14) u78 78),Z353,Z353⟩,⟨Z1344,Z5785,Z1344,Z1344⟩,⟨(R u43 Z2245 43),Z6810,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2988,Z7534,Z2988,Z2988⟩⟩,⟨⟨Z767,Z4608,Z767,Z767⟩,⟨(R u93 Z1509 93),Z6090,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6992,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3183,(R (R Z7790 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1017,(R (R Z5079 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1731,Z6296,Z1731,Z1731⟩,⟨Z2628,(R (R Z7226 u64 64) u128 128),Z2628,Z2628⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),(R (R Z5120 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1830 107),Z6374,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2669,Z7288,Z2669,Z2669⟩⟩,⟨⟨(R Z191 u76 76),Z3823,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1215 24),Z5376,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2837 u87 87),(R (R Z7410 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4167 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1375 27),Z5960,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u45 Z2306 45),Z6906,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),Z7601,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4763 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1550 93),Z6152,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2515 113),(R Z7065 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3237,(R (R Z7848 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1110 24),(R (R Z5159 u14 14) u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 Z1876 104),Z6506,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2708 113),(R Z7309 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3866,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1309,Z5441,Z1309,Z1309⟩,⟨Z2201,Z6733,Z2201,Z2201⟩,⟨(R u113 Z2921 113),Z7444,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4183 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u12 Z1425 12),Z6014,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),Z6933,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R (R Z7696 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z927,Z4798,Z927,Z927⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6206,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2531 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z5182 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R (R Z6568 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2756,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R u23 Z317 23),Z3988,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1325,Z5647,Z1325,Z1325⟩,⟨(R u107 Z2232 107),Z6784,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2970,(R (R Z7482 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4448,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z6048,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6961,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7753 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z993,(R (R Z5063 u14 14) u78 78),Z993,Z993⟩,⟨Z1663,(R Z6258 u16 16),Z1663,Z1663⟩,⟨(R u49 Z2587 49),Z7189,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3760,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1160 23),Z5213,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z2082 104),(R (R Z6628 u64 64) u128 128),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2795,(R Z7378 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4132 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1348,Z5809,Z1348,Z1348⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6847 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2992,(R (R Z7545 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z775,Z4688,Z775,Z775⟩,⟨(R u93 Z1515 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2490 49),Z7002,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3193,(R (R Z7796 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1024,(R (R Z5084 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1771,Z6316,Z1771,Z1771⟩,⟨Z2648,Z7246,Z2648,Z2648⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1098 24),(R (R Z5124 u14 14) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1841,Z6390,Z1841,Z1841⟩,⟨Z2673,(R Z7293 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1219 24),Z5385,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2155,(R (R Z6706 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2841,Z7415,Z2841,Z2841⟩⟩,⟨⟨Z455,(R (R Z4171 u14 14) u78 78),Z455,Z455⟩,⟨(R u27 (R Z1385 u11 11) 27),Z5970,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u45 Z2310 45),Z6915,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,(R (R Z7611 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z883,(R (R Z4767 u14 14) u78 78),Z883,Z883⟩,⟨Z1558,Z6160,Z1558,Z1558⟩,⟨(R u113 Z2519 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3658,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5163 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6526,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2718 113),(R Z7315 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1313,Z5491,Z1313,Z1313⟩,⟨Z2205,(R Z6764 u16 16),Z2205,Z2205⟩,⟨(R u113 Z2937 113),Z7451,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4187 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u12 Z1432 12),Z6022,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2328 109),Z6938,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),(R (R Z7711 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z933,Z4812,Z933,Z933⟩,⟨(R u93 Z1602 93),Z6222,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2551 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R Z5186 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z2020 u40 40),Z6586,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2771,(R Z7351 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,⟨Z1335,Z5768,Z1335,Z1335⟩,⟨(R u107 Z2236 107),Z6790,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2976,(R (R Z7488 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4556,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u93 Z1498 93),Z6066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6966,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7765 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z999,(R (R Z5068 u14 14) u78 78),Z999,Z999⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z6280 u16 16),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2604 113),Z7197,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3764,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 (R u23 Z1202 23) 24),Z5221,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u104 Z2092 104),Z6642,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u23 Z2805 23),(R Z7390 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4140 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1352,Z5845,Z1352,Z1352⟩,⟨(R u107 Z2269 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2996,(R (R Z7563 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z813,Z4712,Z813,Z813⟩,⟨Z1519,Z6110,Z1519,Z1519⟩,⟨(R u49 Z2499 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3204,Z7812,Z3204,Z3204⟩⟩,⟨⟨Z1031,(R (R Z5089 u14 14) u78 78),Z1031,Z1031⟩,⟨(R Z1779 u102 102),Z6332,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2653,Z7253,Z2653,Z2653⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1039,(R (R Z5097 u14 14) u78 78),Z1039,Z1039⟩,⟨(R u43 Z1789 43),(R (R Z6346 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2662,Z7261,Z2662,Z2662⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨(R u24 (R u23 Z1207 23) 24),Z5283,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u104 (R Z2097 u102 102) 104),Z6678,(R u104 (R Z2097 u102 102) 104),(R u104 (R Z2097 u102 102) 104)⟩,⟨Z2819,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4156 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1357,Z5858,Z1357,Z1357⟩,⟨(R u107 Z2276 107),Z6886,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7584,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4752 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1540 u14 14) u29 29),Z6128,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u113 Z2507 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,Z7825,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z1103,(R (R Z5151 u14 14) u78 78),Z1103,Z1103⟩,⟨(R Z1862 u40 40),Z6436,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2678,(R Z7300 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1279 u29 29),Z5406,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2192,Z6718,Z2192,Z2192⟩,⟨Z2867,(R (R Z7422 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4176 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1417 27),Z5986,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2315 109),(R Z6923 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z908,Z4780,Z908,Z908⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6172 u16 16),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2524 49),Z7140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5175 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u38 Z1962 38),Z6542,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2734,(R Z7321 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3882,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1318,Z5611,Z1318,Z1318⟩,⟨(R u43 Z2222 43),(R Z6770 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2953,Z7459,Z2953,Z2953⟩⟩,⟨⟨(R u12 (R Z589 u11 11) 12),Z4262,(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨Z1457,Z6032,Z1457,Z1457⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6944,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u45 Z3108 45),(R (R Z7731 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4866,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u24 Z1627 24),(R Z6236 u16 16),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2556 113),(R Z7178 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R (R Z5191 u14 14) u78 78),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u104 Z2032 104),(R (R Z6600 u64 64) u128 128),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2782,(R Z7363 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4122 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1341,Z5776,Z1341,Z1341⟩,⟨Z2242,Z6798,Z2242,Z2242⟩,⟨Z2985,(R (R Z7521 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z756,Z4579,Z756,Z756⟩,⟨(R u93 Z1504 93),Z6082,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6988,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3180 u64 64),Z7778,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z5073 u14 14) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1067 u29 29),(R (R Z5101 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u107 Z1819 107),Z6362,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,(R (R Z7271 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z188 u76 76),Z3800,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z5324,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u104 (R Z2101 u102 102) 104),(R (R Z6688 u64 64) u128 128),(R u104 (R Z2101 u102 102) 104),(R u104 (R Z2101 u102 102) 104)⟩,⟨Z2834,Z7402,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4164 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1362 27),Z5956,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2300 45),(R Z6901 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7596 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4759 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1546 93),Z6138,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2511 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1107 24),(R (R Z5155 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1873,Z6494,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z7305 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u91 91),Z5413,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2198,Z6729,Z2198,Z2198⟩,⟨(R (R Z2888 u88 88) u128 128),Z7440,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4180 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 (R u12 Z1421 12) 27),Z6002,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u109 Z2321 109),(R Z6930 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,Z7688,Z3080,Z3080⟩⟩,⟨⟨Z923,Z4795,Z923,Z923⟩,⟨(R u23 Z1581 23),Z6194,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2528 49),Z7150,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R (R Z5179 u14 14) u78 78),Z1139,Z1139⟩,⟨(R (R u38 Z1967 38) u40 40),Z6558,(R (R u38 Z1967 38) u40 40),(R (R u38 Z1967 38) u40 40)⟩,⟨Z2749,(R Z7327 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u23 Z308 23),Z3886,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1322,Z5622,Z1322,Z1322⟩,⟨(R u107 Z2228 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2962,Z7469,Z2962,Z2962⟩⟩,⟨⟨(R u45 Z633 45),Z4318,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1463 u76 76) u91 91),Z6042,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2358 109),Z6956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3134 109),(R (R Z7740 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z989,(R (R Z5057 u14 14) u78 78),Z989,Z989⟩,⟨Z1652,(R Z6252 u16 16),Z1652,Z1652⟩,⟨(R u49 Z2576 49),(R Z7184 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3432⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5203,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2048,Z6620,Z2048,Z2048⟩,⟨(R Z2786 u102 102),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z354,(R (R Z4129 u14 14) u78 78),Z354,Z354⟩,⟨Z1345,Z5786,Z1345,Z1345⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6817 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2989,(R (R Z7538 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z772,Z4616,Z772,Z772⟩,⟨(R u93 Z1510 93),Z6092,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u104 Z2476 104),Z6997,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3184 u64 64),Z7792,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1018,(R (R Z5081 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u38 Z1742 38),Z6300,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2645,Z7238,Z2645,Z2645⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R Z5121 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1833,Z6382,Z1833,Z1833⟩,⟨Z2670,(R (R Z7289 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z192 u76 76),Z3826,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1216 24),Z5379,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6696,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2838 u87 87),Z7412,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4168 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z5962,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u45 Z2307 45),Z6907,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),Z7602,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4764 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1552 93),Z6154,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,(R (R Z7850 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),(R (R Z5160 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1879,Z6514,Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z7310 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u38 Z266 38),Z3868,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1310,Z5477,Z1310,Z1310⟩,⟨Z2202,Z6745,Z2202,Z2202⟩,⟨(R u113 Z2924 113),Z7445,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4184 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1426,Z6016,Z1426,Z1426⟩,⟨(R u109 Z2325 109),Z6935,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3094,Z7703,Z3094,Z3094⟩⟩,⟨⟨Z930,Z4806,Z930,Z930⟩,⟨(R u27 Z1591 27),Z6214,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2532 49),Z7164,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R (R Z5183 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2015,Z6570,Z2015,Z2015⟩,⟨Z2762,(R Z7343 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u23 Z320 23),Z4000,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1326,Z5648,Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z6786,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,Z7484,Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z6052,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6962,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),Z7760,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5064 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1672 u88 88),(R Z6260 u16 16),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2588 49),Z7191,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3761,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u23 Z1161 23),Z5215,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z2083 104),Z6634,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u23 Z2796 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4137 u14 14) u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1349,Z5838,Z1349,Z1349⟩,⟨(R u43 Z2250 43),(R (R Z6855 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2993,Z7547,Z2993,Z2993⟩⟩,⟨⟨Z776,Z4692,Z776,Z776⟩,⟨(R u93 Z1516 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2491 49),Z7004,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3201,Z7798,Z3201,Z3201⟩⟩,⟨⟨Z1025,(R (R Z5085 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1772,Z6318,Z1772,Z1772⟩,⟨Z2650,(R (R Z7247 u64 64) u128 128),Z2650,Z2650⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1099 24),(R (R Z5125 u14 14) u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1847,Z6392,Z1847,Z1847⟩,⟨Z2674,(R Z7294 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1220 24),Z5389,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2175,(R (R Z6708 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u24 Z2844 24),Z7416,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z459,(R (R Z4172 u14 14) u78 78),Z459,Z459⟩,⟨Z1413,Z5972,Z1413,Z1413⟩,⟨(R u45 Z2311 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3061,(R (R Z7617 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z904,Z4768,Z904,Z904⟩,⟨Z1560,Z6162,Z1560,Z1560⟩,⟨(R u113 Z2520 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3660,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5164 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z6530 u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u113 Z2719 113),(R Z7316 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1314,Z5494,Z1314,Z1314⟩,⟨Z2206,(R Z6765 u16 16),Z2206,Z2206⟩,⟨Z2942,(R (R Z7452 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4188 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1433 12),(R (R Z6025 u64 64) u128 128),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2329,Z6939,Z2329,Z2329⟩,⟨Z3102,Z7724,Z3102,Z3102⟩⟩,⟨⟨Z934,Z4835,Z934,Z934⟩,⟨Z1608,Z6226,Z1608,Z1608⟩,⟨(R u113 Z2552 113),(R Z7173 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R Z5187 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2021 u40 40),Z6588,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2773,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z341,Z4036,Z341,Z341⟩,⟨Z1336,Z5770,Z1336,Z1336⟩,⟨(R u107 Z2238 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,Z7499,Z2978,Z2978⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4568,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u93 Z1499 93),Z6068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6967,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7767 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5069 u14 14) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z6282 u16 16),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),Z7198,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3765,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5268,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u104 Z2093 104),Z6646,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u23 Z2807 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z384,(R (R Z4149 u14 14) u78 78),Z384,Z384⟩,⟨Z1353,Z5846,Z1353,Z1353⟩,⟨(R u107 Z2270 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,Z7564,Z2997,Z2997⟩⟩,⟨⟨Z823,Z4720,Z823,Z823⟩,⟨Z1530,Z6114,Z1530,Z1530⟩,⟨(R u49 Z2500 49),Z7012,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3205 u128 128),Z7813,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1035,(R (R Z5092 u14 14) u78 78),Z1035,Z1035⟩,⟨(R Z1780 u102 102),Z6334,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2654,Z7255,Z2654,Z2654⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u88 88),(R (R Z5098 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1807,(R (R Z6348 u64 64) u128 128),Z1807,Z1807⟩,⟨Z2663,Z7263,Z2663,Z2663⟩⟩,⟨⟨Z179,Z3794,Z179,Z179⟩,⟨(R u24 (R u23 Z1208 23) 24),Z5294,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u104 (R Z2098 u102 102) 104),Z6680,(R u104 (R Z2098 u102 102) 104),(R u104 (R Z2098 u102 102) 104)⟩,⟨Z2821,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4161 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1358,Z5865,Z1358,Z1358⟩,⟨(R Z2294 u76 76),Z6887,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u43 Z3011 43),(R (R Z7587 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4753 u14 14) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R Z1541 u29 29),Z6130,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u113 Z2508 113),Z7032,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,(R (R Z5152 u14 14) u78 78),Z1104,Z1104⟩,⟨(R Z1863 u40 40),Z6440,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2679,(R Z7302 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5407,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2195,Z6720,Z2195,Z2195⟩,⟨(R u104 Z2869 104),Z7434,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z495,(R (R Z4177 u14 14) u78 78),Z495,Z495⟩,⟨(R u27 Z1418 27),Z5990,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2316 109),(R Z6925 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,Z7630,Z3076,Z3076⟩⟩,⟨⟨Z920,Z4781,Z920,Z920⟩,⟨(R u27 Z1578 27),Z6174,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2525 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,(R (R Z5176 u14 14) u78 78),Z1130,Z1130⟩,⟨(R (R u38 Z1964 38) u40 40),Z6550,(R (R u38 Z1964 38) u40 40),(R (R u38 Z1964 38) u40 40)⟩,⟨(R u38 Z2742 38),(R Z7322 u16 16),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3883,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1319,Z5612,Z1319,Z1319⟩,⟨(R u43 (R Z2225 u11 11) 43),(R Z6774 u16 16),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2958,(R (R Z7460 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),Z4280,(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u91 91),Z6034,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2335 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3111 45),(R (R Z7732 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4891,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u24 Z1630 24),(R Z6240 u16 16),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2557 113),(R Z7179 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z5192 u14 14) u78 78),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2035,Z6602,Z2035,Z2035⟩,⟨(R Z2783 u102 102),(R Z7365 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4124 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1342,Z5777,Z1342,Z1342⟩,⟨(R u43 Z2243 43),Z6801,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2986,Z7526,Z2986,Z2986⟩⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R u93 Z1506 93),Z6086,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6990,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3181 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5075 u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7218,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z1827 107),Z6366,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,(R (R Z7277 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z189 u76 76),Z3810,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1213 24),Z5342,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6690,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),Z7406,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4165 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1365 27),Z5957,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2301 45),Z6902,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),Z7598,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4761 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1547 93),Z6140,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2512 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1108 24),(R (R Z5156 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1874 104),Z6498,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u49 Z2688 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨Z2199,(R (R Z6730 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2893,Z7442,Z2893,Z2893⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4181 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 Z1422 27),Z6010,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2322 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3082,Z7693,Z3082,Z3082⟩⟩,⟨⟨Z924,Z4796,Z924,Z924⟩,⟨Z1582,Z6198,Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩,⟨⟨⟨Z87,Z3686,Z87,Z87⟩,⟨Z1140,(R (R Z5180 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u38 Z1968 38),Z6562,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u38 Z2750 38),(R Z7328 u16 16),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z309,(R (R Z3978 u14 14) u78 78),Z309,Z309⟩,⟨Z1323,Z5639,Z1323,Z1323⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2964,Z7471,Z2964,Z2964⟩⟩,⟨⟨(R u109 Z657 109),Z4359,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1464 u76 76) u91 91),Z6044,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2361 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3137 109),Z7745,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5058 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1654,(R Z6254 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2578 49),(R Z7186 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3433⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5206,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u104 Z2080 104),(R (R Z6625 u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2787,(R Z7372 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4130 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1346,Z5800,Z1346,Z1346⟩,⟨(R u43 Z2247 43),Z6834,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2990,Z7543,Z2990,Z2990⟩⟩,⟨⟨Z773,Z4620,Z773,Z773⟩,⟨(R u93 Z1513 93),Z6094,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u104 Z2479 104),Z6999,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3189,(R (R Z7793 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1019,(R (R Z5082 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u38 Z1743 38),Z6310,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨Z2646,Z7239,Z2646,Z2646⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1096 24),(R (R Z5122 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1837,Z6384,Z1837,Z1837⟩,⟨Z2671,(R (R Z7291 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z193 u76 76),Z3828,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1217 24),Z5380,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6698 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2839 u87 87),Z7413,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4169 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 (R Z1383 u11 11) 27),(R Z5966 u16 16),(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u45 Z2308 45),Z6908,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),Z7603,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4765 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1554 93),Z6156,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2517 113),Z7069,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5161 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u104 Z1882 104),Z6518,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2713 113),(R Z7311 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3873,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1311,Z5478,Z1311,Z1311⟩,⟨Z2203,(R (R Z6747 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7448,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4185 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u12 Z1429 12),Z6018,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2326 109),Z6936,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z931,Z4809,Z931,Z931⟩,⟨(R u23 Z1592 23),Z6218,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2549 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),(R (R Z5184 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2017 u40 40),Z6574,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2764,(R Z7344 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z328,Z4012,Z328,Z328⟩,⟨Z1327,Z5649,Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z6788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2973,(R (R Z7485 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4460,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z6058,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6963,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7762 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5066 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z6266 u16 16),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2602 113),Z7192,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3762,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u23 Z1164 23),Z5218,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u104 Z2084 104),Z6638,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u23 Z2797 23),(R Z7388 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z380,(R (R Z4138 u14 14) u78 78),Z380,Z380⟩,⟨Z1350,Z5841,Z1350,Z1350⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6862 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2994,(R (R Z7560 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z811,Z4696,Z811,Z811⟩,⟨(R u93 Z1517 93),Z6102,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2492 49),Z7005,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3202,Z7800,Z3202,Z3202⟩⟩,⟨⟨Z1029,(R (R Z5086 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1777,Z6322,Z1777,Z1777⟩,⟨Z2651,Z7248,Z2651,Z2651⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R (R Z5126 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1853,Z6394,Z1853,Z1853⟩,⟨Z2675,(R Z7296 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1221 24),Z5402,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2176,(R (R Z6710 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u24 Z2847 24),Z7418,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4173 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u27 Z1414 27),Z5974,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2312 45),(R Z6917 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,Z7624,Z3067,Z3067⟩⟩,⟨⟨Z905,Z4769,Z905,Z905⟩,⟨Z1563,(R (R Z6166 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u113 Z2521 113),Z7098,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R (R Z5172 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u109 Z1930 109),(R (R Z6532 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7317 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3878,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1315,Z5503,Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R Z6766 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z7454,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),Z4220,(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨Z1450,(R (R Z6026 u64 64) u128 128),Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z6941,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3103 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z936,Z4836,Z936,Z936⟩,⟨(R u93 Z1614 93),(R (R Z6229 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2553 113),(R Z7174 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R (R Z5188 u14 14) u78 78),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u104 Z2026 104),Z6590,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2775,(R Z7357 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R Z347 u87 87),Z4040,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1337,Z5772,Z1337,Z1337⟩,⟨(R u107 Z2239 107),Z6793,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,(R (R Z7500 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4572,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u93 Z1500 93),Z6070,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6969,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3158,(R (R Z7768 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5070 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6286 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z7200,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩,⟨⟨⟨Z164,Z3767,Z164,Z164⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5270,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u104 Z2094 104),(R (R Z6650 u64 64) u128 128),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2815,(R Z7392 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4150 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1354,Z5854,Z1354,Z1354⟩,⟨(R u107 Z2271 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2998,(R (R Z7565 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4724,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1532,Z6116,Z1532,Z1532⟩,⟨(R u49 Z2502 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3206 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5093 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1781,Z6336,Z1781,Z1781⟩,⟨Z2659,(R (R Z7256 u64 64) u128 128),Z2659,Z2659⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u88 88),(R (R Z5099 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 Z1815 107),Z6352,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,(R (R Z7264 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z183,Z3795,Z183,Z183⟩,⟨(R u24 (R u23 Z1209 23) 24),Z5301,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u104 (R Z2099 u102 102) 104),Z6682,(R u104 (R Z2099 u102 102) 104),(R u104 (R Z2099 u102 102) 104)⟩,⟨Z2827,Z7398,Z2827,Z2827⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4162 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1359,Z5869,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6898,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7592,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4755 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R Z1543 u14 14) u29 29),Z6132,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u113 Z2509 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,Z7827,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5153 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u104 Z1864 104),(R (R Z6446 u64 64) u128 128),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2680,(R Z7303 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5410,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2196,Z6724,Z2196,Z2196⟩,⟨(R u104 Z2872 104),Z7435,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z505,(R (R Z4178 u14 14) u78 78),Z505,Z505⟩,⟨(R u27 (R u12 Z1419 12) 27),Z5994,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u109 Z2317 109),(R Z6927 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3077 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z921,Z4783,Z921,Z921⟩,⟨(R u27 Z1579 27),Z6178,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2526 49),Z7148,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,(R (R Z5177 u14 14) u78 78),Z1131,Z1131⟩,⟨(R (R u38 Z1965 38) u40 40),Z6554,(R (R u38 Z1965 38) u40 40),(R (R u38 Z1965 38) u40 40)⟩,⟨(R u38 Z2746 38),(R Z7323 u16 16),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1320,Z5614,Z1320,Z1320⟩,⟨(R u107 Z2226 107),(R Z6775 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2959,Z7463,Z2959,Z2959⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R Z1461 u91 91),(R Z6038 u16 16),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6950,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u45 Z3113 45),Z7737,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z985 u87 87),Z4899,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u24 Z1636 24),(R Z6244 u16 16),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2558 113),(R Z7181 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5201,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2038,Z6614,Z2038,Z2038⟩,⟨(R Z2784 u102 102),(R Z7366 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4126 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,Z5781,Z1343,Z1343⟩,⟨(R u43 Z2244 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2987,(R (R Z7530 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z762,Z4588,Z762,Z762⟩,⟨(R u93 Z1507 93),Z6088,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7788,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z5078 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6294,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7223,Z2626,Z2626⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z1828 107),Z6370,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,(R (R Z7286 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z190,Z3814,Z190,Z190⟩,⟨(R u24 Z1214 24),Z5373,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6692,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2836 u87 87),Z7409,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4166 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1371 27),Z5958,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2303 45),Z6904,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3031 107),Z7600,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4762 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1549 93),Z6142,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2513 113),(R Z7054 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1109 24),(R (R Z5158 u14 14) u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u104 Z1875 104),Z6502,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2694 49),(R Z7307 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1308,Z5440,Z1308,Z1308⟩,⟨Z2200,(R Z6732 u16 16),Z2200,Z2200⟩,⟨(R u49 Z2902 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4182 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 (R u12 Z1423 12) 27),Z6012,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u109 Z2323 109),Z6932,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3092,Z7695,Z3092,Z3092⟩⟩,⟨⟨Z926,Z4797,Z926,Z926⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6202,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2530 49),Z7155,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨Z1141,(R (R Z5181 u14 14) u78 78),Z1141,Z1141⟩,⟨(R (R u38 Z1969 38) u40 40),(R (R Z6566 u64 64) u128 128),(R (R u38 Z1969 38) u40 40),(R (R u38 Z1969 38) u40 40)⟩,⟨(R u38 Z2754 38),(R Z7330 u16 16),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z3980 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1324,Z5642,Z1324,Z1324⟩,⟨(R u107 Z2230 107),Z6780,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,(R (R Z7473 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z659 109),Z4366,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1465 u76 76),Z6046,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6960,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3139 109),(R (R Z7747 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z992,(R (R Z5060 u14 14) u78 78),Z992,Z992⟩,⟨Z1657,(R Z6257 u16 16),Z1657,Z1657⟩,⟨(R u49 Z2579 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3759,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5207,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u104 Z2081 104),(R (R Z6626 u64 64) u128 128),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2789,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4131 u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1347,Z5802,Z1347,Z1347⟩,⟨(R u43 Z2248 43),Z6843,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2991,Z7544,Z2991,Z2991⟩⟩,⟨⟨Z774,Z4684,Z774,Z774⟩,⟨(R u93 Z1514 93),(R (R Z6097 u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2484 u128 128),(R (R Z7000 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3191,(R (R Z7795 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z1023,(R (R Z5083 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1755,Z6314,Z1755,Z1755⟩,⟨Z2647,Z7244,Z2647,Z2647⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1097 24),(R (R Z5123 u14 14) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1840,Z6386,Z1840,Z1840⟩,⟨Z2672,(R (R Z7292 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨(R u24 Z1218 24),Z5383,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6702,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,Z7414,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4170 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 (R Z1384 u11 11) 27),(R Z5968 u16 16),(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u45 Z2309 45),Z6913,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u91 91),(R (R Z7604 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4766 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1556,Z6158,Z1556,Z1556⟩,⟨(R u113 Z2518 113),Z7079,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R Z5162 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1887,Z6520,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R Z7313 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z3874,Z276,Z276⟩,⟨Z1312,Z5490,Z1312,Z1312⟩,⟨Z2204,(R (R Z6763 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2934 113),Z7449,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4186 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u12 Z1430 12),Z6020,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2327 109),Z6937,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3100 u128 128),Z7708,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z932,Z4810,Z932,Z932⟩,⟨(R u93 Z1601 93),Z6220,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2550 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2018 u40 40),Z6582,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2769,(R Z7348 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,⟨Z1334,Z5757,Z1334,Z1334⟩,⟨(R u107 Z2235 107),Z6789,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2975,(R (R Z7487 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z724,Z4464,Z724,Z724⟩,⟨(R u93 Z1497 93),Z6062,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6964,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7764,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5067 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z6278 u16 16),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2603 113),Z7193,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3763,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1167 23),Z5219,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u104 Z2085 104),Z6640,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R u23 Z2802 23),(R Z7389 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z381,(R (R Z4139 u14 14) u78 78),Z381,Z381⟩,⟨Z1351,Z5843,Z1351,Z1351⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6868 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2995,Z7562,Z2995,Z2995⟩⟩,⟨⟨Z812,Z4708,Z812,Z812⟩,⟨(R u93 Z1518 93),(R Z6106 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2495 49),Z7007,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3203,(R (R Z7811 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z1030,(R (R Z5087 u14 14) u78 78),Z1030,Z1030⟩,⟨(R Z1778 u102 102),Z6330,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2652,Z7252,Z2652,Z2652⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R (R Z5148 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1858 u40 40),(R (R Z6398 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2676,(R Z7297 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1227 24),Z5404,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2177,(R Z6715 u16 16),Z2177,Z2177⟩,⟨(R u24 Z2853 24),Z7419,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4174 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u27 Z1415 27),Z5976,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2313 109),(R Z6918 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z906,Z4771,Z906,Z906⟩,⟨(R Z1571 u78 78),(R (R Z6168 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2522,(R (R Z7106 u64 64) u128 128),Z2522,Z2522⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5173 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u109 Z1931 109),Z6534,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7318 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3880,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1316,Z5505,Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R Z6768 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,Z7456,Z2947,Z2947⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4248,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1452,(R (R Z6028 u64 64) u128 128),Z1452,Z1452⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6942,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3104 u128 128),Z7728,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4837,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z6230 u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2554 113),(R Z7175 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z5189 u14 14) u78 78),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u104 Z2028 104),Z6594,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2778,(R Z7358 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z348,Z4044,Z348,Z348⟩,⟨Z1338,Z5774,Z1338,Z1338⟩,⟨(R u107 Z2240 107),Z6795,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,Z7517,Z2983,Z2983⟩⟩,⟨⟨(R Z750 u11 11),Z4576,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u93 Z1501 93),Z6072,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6970 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3176,Z7771,Z3176,Z3176⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5071 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨Z173,Z3773,Z173,Z173⟩,⟨(R u24 (R u23 Z1205 23) 24),Z5271,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u104 Z2095 104),Z6674,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2816,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4152 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1355,Z5855,Z1355,Z1355⟩,⟨(R u107 Z2273 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R (R Z7566 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4732,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1534,Z6120,Z1534,Z1534⟩,⟨(R u49 Z2505 49),Z7018,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),(R (R Z7816 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5095 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1782 u102 102),Z6338,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2660,Z7257,Z2660,Z2660⟩,Z3560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38739 ok38739)
